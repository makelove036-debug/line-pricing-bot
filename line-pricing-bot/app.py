import io
import json
import os
import re
import threading
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path

from flask import Flask, abort, request, send_from_directory
from google import genai
from google.auth.transport.requests import AuthorizedSession
from google.genai import types
from google.oauth2.service_account import Credentials
import gspread
from linebot.v3 import WebhookHandler
from linebot.v3.exceptions import InvalidSignatureError
from linebot.v3.messaging import (
    ApiClient,
    ConfirmTemplate,
    Configuration,
    FlexContainer,
    FlexMessage,
    ImageMessage,
    MessagingApi,
    MessagingApiBlob,
    PostbackAction,
    PushMessageRequest,
    ReplyMessageRequest,
    TemplateMessage,
    TextMessage,
)
from linebot.v3.webhooks import (
    ImageMessageContent,
    MessageEvent,
    PostbackEvent,
    TextMessageContent,
)
from PIL import Image, ImageDraw, ImageFont

app = Flask(__name__)

# ===== 基本設定 =====
CHANNEL_ACCESS_TOKEN = os.environ.get("LINE_CHANNEL_ACCESS_TOKEN", "")
CHANNEL_SECRET = os.environ.get("LINE_CHANNEL_SECRET", "")
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "")
SPREADSHEET_ID = os.environ.get(
    "SPREADSHEET_ID", "1l4OrzwQSG9w1wnVk3AG4kUgpK0JHd5FGhah4PQRbXlM"
)
SHEET_NAME = os.environ.get("SHEET_NAME", "商品估價清單")
DRIVE_FOLDER_ID = os.environ.get(
    "DRIVE_FOLDER_ID", "1644Hj5JszhbjqiKhFYSkTcLsJtlcndhe"
)
BASE_URL = os.environ.get("BASE_URL", "").rstrip("/")
PRICING_STRATEGY = os.environ.get("PRICING_STRATEGY", "一般台灣二手市場行情價")

TZ_TW = timezone(timedelta(hours=8))

UPLOAD_DIR = Path("storage/originals")
LABELED_DIR = Path("storage/labeled")
REPRESENTATIVE_DIR = Path("storage/representatives")
UPLOAD_DIR.mkdir(parents=True, exist_ok=True)
LABELED_DIR.mkdir(parents=True, exist_ok=True)
REPRESENTATIVE_DIR.mkdir(parents=True, exist_ok=True)

# 照片查價：範例列與已知重複列不納入比對/報價（P9292 與 B160 同車，價格以 B160 為準）
PHOTO_LOOKUP_EXCLUDED_CODES = {"A01", "A02", "A03", "P9292"}
GROUP_PHOTO_LOOKUP_LIMIT = 3          # 同一群組每分鐘最多回覆次數
GROUP_PHOTO_LOOKUP_WINDOW_SECONDS = 60
_GROUP_PHOTO_LOOKUP_LOG: dict[str, list[float]] = {}
_SHEET_ROWS_CACHE: dict = {"rows": None, "ts": 0.0}
SHEET_ROWS_CACHE_TTL_SECONDS = 300
REPRESENTATIVE_CACHE_TTL_SECONDS = 24 * 3600

# 群組售出確認：事件與投票存試算表「售出確認」分頁（Render 重啟不遺失）
SOLD_CONFIRM_SHEET_NAME = "售出確認"
SOLD_CONFIRM_HEADERS = [
    "事件編號", "商品編號", "品名", "原本金額", "售出金額", "售出日期時間",
    "群組ID", "正確票數", "不正確票數", "投票明細", "確認狀態", "確認時間", "備註",
]
# 設定區放在同一分頁 O/P 欄，避免跟事件列（A-M）混在一起
SOLD_CONFIRM_SETTING_LABEL_CELL = (2, 15)   # O2
SOLD_CONFIRM_GROUP_CELL = (2, 16)           # P2
_SOLD_CONFIRM_LOCK = threading.Lock()

configuration = Configuration(access_token=CHANNEL_ACCESS_TOKEN)
handler = WebhookHandler(CHANNEL_SECRET)
gemini_client = genai.Client(api_key=GEMINI_API_KEY) if GEMINI_API_KEY else None

# 暫存每位使用者目前的車輛工作階段（TTL 10 分鐘，支援一車傳多張照片）
PENDING_STATE: dict[str, dict] = {}
STATE_TTL_SECONDS = 600

# 確保同一位使用者一次傳多張照片時依序處理，不會重複建立資料夾
_GLOBAL_LOCK = threading.Lock()
USER_LOCKS: dict[str, threading.Lock] = {}


def get_user_lock(user_id: str) -> threading.Lock:
    with _GLOBAL_LOCK:
        if user_id not in USER_LOCKS:
            USER_LOCKS[user_id] = threading.Lock()
        return USER_LOCKS[user_id]

ADMIN_USER_ID_CACHE = os.environ.get("ADMIN_USER_ID", "").strip()
ADMIN_FILE = Path("storage/admin_id.txt")


def get_admin_user_id() -> str:
    """取得管理員 LINE user_id（依序檢查記憶體、本機檔案、Google Drive）。"""
    global ADMIN_USER_ID_CACHE
    if ADMIN_USER_ID_CACHE:
        return ADMIN_USER_ID_CACHE
    if ADMIN_FILE.exists():
        uid = ADMIN_FILE.read_text(encoding="utf-8").strip()
        if uid:
            ADMIN_USER_ID_CACHE = uid
            return uid
    if DRIVE_FOLDER_ID:
        try:
            creds = get_google_credentials()
            authed = AuthorizedSession(creds)
            q = f"name='_bot_admin.json' and '{DRIVE_FOLDER_ID}' in parents and trashed=false"
            resp = authed.get(
                "https://www.googleapis.com/drive/v3/files",
                params={"q": q, "fields": "files(id)", "pageSize": 1, "supportsAllDrives": True, "includeItemsFromAllDrives": True, "corpora": "allDrives"},
                timeout=10,
            )
            if resp.status_code < 400:
                files = resp.json().get("files", [])
                if files:
                    dl = authed.get(
                        f"https://www.googleapis.com/drive/v3/files/{files[0]['id']}?alt=media&supportsAllDrives=true",
                        timeout=10,
                    )
                    if dl.status_code < 400:
                        uid = dl.json().get("admin_user_id", "").strip()
                        if uid:
                            ADMIN_USER_ID_CACHE = uid
                            ADMIN_FILE.parent.mkdir(parents=True, exist_ok=True)
                            ADMIN_FILE.write_text(uid, encoding="utf-8")
                            return uid
        except Exception:
            pass
    return ""


def save_admin_user_id(user_id: str) -> None:
    """儲存管理員 LINE user_id（本機 + Google Drive，重啟不遺失）。"""
    global ADMIN_USER_ID_CACHE
    if not user_id or user_id == ADMIN_USER_ID_CACHE:
        return
    ADMIN_USER_ID_CACHE = user_id
    ADMIN_FILE.parent.mkdir(parents=True, exist_ok=True)
    ADMIN_FILE.write_text(user_id, encoding="utf-8")
    if DRIVE_FOLDER_ID:
        try:
            tmp_json = ADMIN_FILE.parent / "_bot_admin.json"
            tmp_json.write_text(json.dumps({"admin_user_id": user_id}), encoding="utf-8")
            creds = get_google_credentials()
            authed = AuthorizedSession(creds)
            q = f"name='_bot_admin.json' and '{DRIVE_FOLDER_ID}' in parents and trashed=false"
            resp = authed.get(
                "https://www.googleapis.com/drive/v3/files",
                params={"q": q, "fields": "files(id)", "pageSize": 1, "supportsAllDrives": True, "includeItemsFromAllDrives": True, "corpora": "allDrives"},
                timeout=10,
            )
            if resp.status_code < 400 and resp.json().get("files"):
                fid = resp.json()["files"][0]["id"]
                authed.patch(
                    f"https://www.googleapis.com/upload/drive/v3/files/{fid}?uploadType=media",
                    headers={"Content-Type": "application/json"},
                    data=tmp_json.read_bytes(),
                    timeout=10,
                )
            else:
                upload_to_drive(tmp_json, "_bot_admin.json", DRIVE_FOLDER_ID)
        except Exception:
            pass


def is_admin(user_id: str | None) -> bool:
    """是否為已綁定管理員（ADMIN_USER_ID 環境變數或綁定紀錄）。"""
    admin_id = get_admin_user_id()
    return bool(admin_id and user_id and user_id == admin_id)


def can_bind_admin(user_id: str | None) -> bool:
    """綁定/改綁管理員只允許：尚未綁定時，或由現任管理員本人操作。"""
    admin_id = get_admin_user_id()
    return (not admin_id) or bool(user_id and user_id == admin_id)


def allow_group_photo_lookup(group_key: str, now: float | None = None) -> bool:
    """群組照片查價限流：同一群組每分鐘最多回覆 GROUP_PHOTO_LOOKUP_LIMIT 次。"""
    ts = time.time() if now is None else now
    with _GLOBAL_LOCK:
        log = [t for t in _GROUP_PHOTO_LOOKUP_LOG.get(group_key, [])
               if ts - t < GROUP_PHOTO_LOOKUP_WINDOW_SECONDS]
        if len(log) >= GROUP_PHOTO_LOOKUP_LIMIT:
            _GROUP_PHOTO_LOOKUP_LOG[group_key] = log
            return False
        log.append(ts)
        _GROUP_PHOTO_LOOKUP_LOG[group_key] = log
        return True


def get_google_credentials() -> Credentials:
    creds_raw = os.environ.get("GOOGLE_CREDENTIALS_JSON", "").strip()
    if not creds_raw:
        raise RuntimeError("尚未設定環境變數 GOOGLE_CREDENTIALS_JSON")
    creds_info = json.loads(creds_raw)
    scopes = [
        "https://www.googleapis.com/auth/spreadsheets",
        "https://www.googleapis.com/auth/drive",
    ]
    return Credentials.from_service_account_info(creds_info, scopes=scopes)


def get_spreadsheet():
    """取得 Google 試算表（整本）。"""
    creds = get_google_credentials()
    gc = gspread.authorize(creds)
    return gc.open_by_key(SPREADSHEET_ID)


def get_gspread_worksheet():
    """取得 Google 試算表工作表。"""
    return get_spreadsheet().worksheet(SHEET_NAME)


def get_or_create_vehicle_folder(code: str, create_if_missing: bool = True) -> tuple[str, str]:
    """在相簿底檔資料夾內，取得或建立該車輛編號專屬子資料夾，回傳 (folder_id, folder_url)。"""
    if not DRIVE_FOLDER_ID:
        return "", ""
    creds = get_google_credentials()
    authed = AuthorizedSession(creds)
    code_upper = code.strip().upper()

    q = (
        f"name='{code_upper}' and '{DRIVE_FOLDER_ID}' in parents "
        f"and mimeType='application/vnd.google-apps.folder' and trashed=false"
    )
    resp = authed.get(
        "https://www.googleapis.com/drive/v3/files",
        params={"q": q, "fields": "files(id,webViewLink)", "pageSize": 1, "supportsAllDrives": True, "includeItemsFromAllDrives": True, "corpora": "allDrives"},
        timeout=15,
    )
    if resp.status_code < 400:
        files = resp.json().get("files", [])
        if files:
            fid = files[0]["id"]
            furl = files[0].get("webViewLink") or f"https://drive.google.com/drive/folders/{fid}"
            return fid, furl

    if not create_if_missing:
        return "", ""

    create_resp = authed.post(
        "https://www.googleapis.com/drive/v3/files?fields=id,webViewLink&supportsAllDrives=true",
        json={
            "name": code_upper,
            "mimeType": "application/vnd.google-apps.folder",
            "parents": [DRIVE_FOLDER_ID],
        },
        timeout=15,
    )
    if create_resp.status_code >= 400:
        return DRIVE_FOLDER_ID, f"https://drive.google.com/drive/folders/{DRIVE_FOLDER_ID}"
    data = create_resp.json()
    fid = data.get("id", DRIVE_FOLDER_ID)
    furl = data.get("webViewLink") or f"https://drive.google.com/drive/folders/{fid}"
    return fid, furl


def trash_vehicle_folder(code: str) -> bool:
    """將指定編號的雲端相簿子資料夾移至垃圾桶（安全刪除）。"""
    folder_id, _ = get_or_create_vehicle_folder(code, create_if_missing=False)
    if not folder_id or folder_id == DRIVE_FOLDER_ID:
        return False
    creds = get_google_credentials()
    authed = AuthorizedSession(creds)
    resp = authed.patch(
        f"https://www.googleapis.com/drive/v3/files/{folder_id}",
        json={"trashed": True},
        timeout=15,
    )
    return resp.status_code < 400


def upload_to_drive(file_path: Path, drive_filename: str, parent_folder_id: str | None = None) -> str | None:
    """上傳圖片至 Google Drive 指定資料夾，回傳可檢視連結。"""
    target_parent = parent_folder_id or DRIVE_FOLDER_ID
    if not target_parent:
        return None
    creds = get_google_credentials()
    authed = AuthorizedSession(creds)

    metadata = {
        "name": drive_filename,
        "parents": [target_parent],
    }
    boundary = "----LineBotBoundary7MA4YWxkTrZu0gW"
    meta_bytes = json.dumps(metadata, ensure_ascii=False).encode("utf-8")
    img_bytes = file_path.read_bytes()

    body = (
        f"--{boundary}\r\n"
        f"Content-Type: application/json; charset=UTF-8\r\n\r\n"
    ).encode("utf-8") + meta_bytes + (
        f"\r\n--{boundary}\r\n"
        f"Content-Type: image/jpeg\r\n\r\n"
    ).encode("utf-8") + img_bytes + f"\r\n--{boundary}--\r\n".encode("utf-8")

    resp = authed.post(
        "https://www.googleapis.com/upload/drive/v3/files?uploadType=multipart&fields=id,webViewLink&supportsAllDrives=true",
        headers={"Content-Type": f"multipart/related; boundary={boundary}"},
        data=body,
        timeout=30,
    )
    if resp.status_code >= 400:
        return None
    data = resp.json()
    file_id = data.get("id")
    if not file_id:
        return None
    return data.get("webViewLink") or f"https://drive.google.com/file/d/{file_id}/view"


def download_original_from_drive(code: str, dest_path: Path) -> bool:
    """若雲端休眠清除本機暫存，從 Google Drive 該車專屬資料夾抓回第 1 張原圖。"""
    if not DRIVE_FOLDER_ID:
        return False
    creds = get_google_credentials()
    authed = AuthorizedSession(creds)
    code_upper = code.strip().upper()
    folder_id, _ = get_or_create_vehicle_folder(code_upper, create_if_missing=False)
    if not folder_id:
        return False

    for fname in (f"{code_upper}_原圖_1.jpg", f"{code_upper}_原圖.jpg"):
        q = f"name='{fname}' and '{folder_id}' in parents and trashed=false"
        resp = authed.get(
            "https://www.googleapis.com/drive/v3/files",
            params={"q": q, "fields": "files(id,name)", "orderBy": "createdTime desc", "pageSize": 1, "supportsAllDrives": True, "includeItemsFromAllDrives": True, "corpora": "allDrives"},
            timeout=15,
        )
        if resp.status_code < 400:
            files = resp.json().get("files", [])
            if files:
                file_id = files[0]["id"]
                dl = authed.get(
                    f"https://www.googleapis.com/drive/v3/files/{file_id}?alt=media&supportsAllDrives=true",
                    timeout=30,
                )
                if dl.status_code < 400:
                    dest_path.write_bytes(dl.content)
                    return True
    return False


def get_labeled_image_filename(code: str) -> str | None:
    """取得該編號最新『已標價』的圖片檔名（本機找不到時自動從 Google Drive 抓回）。"""
    code_upper = code.strip().upper()
    local_matches = sorted(
        LABELED_DIR.glob(f"{code_upper}_*.jpg"),
        key=lambda p: p.stat().st_mtime,
        reverse=True,
    )
    if local_matches:
        return local_matches[0].name

    # 從 Google Drive 該車資料夾找最新的標價圖
    folder_id, _ = get_or_create_vehicle_folder(code_upper, create_if_missing=False)
    print(f"[查圖] {code_upper} folder_id={folder_id!r}", flush=True)
    creds = get_google_credentials()
    authed = AuthorizedSession(creds)
    if folder_id:
        q = f"name contains '{code_upper}_標價_' and '{folder_id}' in parents and trashed=false"
    else:
        # 資料夾搜尋不到時，直接全域搜尋標價圖檔名
        q = f"name contains '{code_upper}_標價_' and trashed=false"
        print(f"[查圖] {code_upper} 改用全域搜尋標價圖", flush=True)
    resp = authed.get(
        "https://www.googleapis.com/drive/v3/files",
        params={"q": q, "fields": "files(id,name)", "orderBy": "createdTime desc", "pageSize": 1, "supportsAllDrives": True, "includeItemsFromAllDrives": True, "corpora": "allDrives"},
        timeout=15,
    )
    print(f"[查圖] {code_upper} search_status={resp.status_code} body={resp.text[:300]!r}", flush=True)
    if resp.status_code < 400:
        files = resp.json().get("files", [])
        if files:
            file_id = files[0]["id"]
            dl = authed.get(
                f"https://www.googleapis.com/drive/v3/files/{file_id}?alt=media&supportsAllDrives=true",
                timeout=30,
            )
            print(f"[查圖] {code_upper} download_status={dl.status_code}", flush=True)
            if dl.status_code < 400:
                fname = f"{code_upper}_{int(time.time())}.jpg"
                (LABELED_DIR / fname).write_bytes(dl.content)
                return fname
    return None



def invalidate_sheet_cache(code: str | None = None) -> None:
    """改價/售出/新增後清試算表快取，並讓該編號代表照快取過期。"""
    _SHEET_ROWS_CACHE["rows"] = None
    _SHEET_ROWS_CACHE["ts"] = 0.0
    if code:
        meta = REPRESENTATIVE_DIR / f"{code.strip().upper()}.json"
        try:
            meta.unlink(missing_ok=True)
        except Exception:
            pass


def get_sheet_rows_cached() -> list:
    now = time.time()
    if _SHEET_ROWS_CACHE["rows"] is not None and now - _SHEET_ROWS_CACHE["ts"] < SHEET_ROWS_CACHE_TTL_SECONDS:
        return _SHEET_ROWS_CACHE["rows"]
    rows = get_gspread_worksheet().get_all_values()
    _SHEET_ROWS_CACHE["rows"] = rows
    _SHEET_ROWS_CACHE["ts"] = now
    return rows


def _price_to_int(raw) -> int:
    digits = re.sub(r"[^\d]", "", str(raw or ""))
    return int(digits) if digits else 0


def parse_sheet_items(rows: list) -> list[dict]:
    """把試算表列轉成商品 dict；排除範例/重複/無編號/殘留列，編號重複只留第一列。"""
    items, seen = [], set()
    for r in (rows[1:] if rows else []):
        if not r or not str(r[0]).strip():
            continue
        code = str(r[0]).strip().upper()
        if code in PHOTO_LOOKUP_EXCLUDED_CODES or code in seen or code.isdigit():
            continue
        seen.add(code)
        final_price = _price_to_int(r[4] if len(r) > 4 else "")
        suggested_price = _price_to_int(r[3] if len(r) > 3 else "")
        status = r[6].strip() if len(r) > 6 else ""
        items.append({
            "code": code,
            "name": r[1].strip() if len(r) > 1 else "",
            "condition": r[2].strip() if len(r) > 2 else "",
            "suggested_price": suggested_price,
            "final_price": final_price,
            "price": final_price or suggested_price,
            "status": status,
            "sold": status == "已售出",
        })
    return items


def find_sheet_item(code: str, rows: list | None = None) -> dict | None:
    code_upper = (code or "").strip().upper()
    if not code_upper or code_upper in PHOTO_LOOKUP_EXCLUDED_CODES:
        return None
    for item in parse_sheet_items(rows if rows is not None else get_sheet_rows_cached()):
        if item["code"] == code_upper:
            return item
    return None


def format_item_price(item: dict) -> str:
    return f"NT${item['price']:,}" if item.get("price") else "尚未定價"


def resize_image_bytes(image_bytes: bytes, max_side: int = 1024) -> bytes:
    """縮圖降低 Gemini token/延遲；失敗就回原圖。"""
    try:
        img = Image.open(io.BytesIO(image_bytes)).convert("RGB")
        if max(img.size) > max_side:
            img.thumbnail((max_side, max_side))
        buf = io.BytesIO()
        img.save(buf, format="JPEG", quality=82)
        return buf.getvalue()
    except Exception:
        return image_bytes


def analyze_photo_for_lookup(image_bytes: bytes) -> dict:
    """階段一：Gemini 讀編號牌 + 抽外觀特徵。只認車，不報價。"""
    if not gemini_client:
        raise RuntimeError("尚未設定 GEMINI_API_KEY")
    prompt = """你是二手腳踏車查價助手。看這張照片，只回傳嚴格 JSON（不要 markdown）：
{
  "is_bike": true/false（照片主體是不是腳踏車/兒童車/折疊車等車輛商品）,
  "code_on_photo": "照片上清楚讀到的商品編號（例如 A445、B160、C154；吊牌、貼紙或壓在照片上的文字都算；讀不到或不確定就 null，不要猜）",
  "code_confidence": 0到1的數字,
  "features": {
    "type": "車型，例如 兒童車/折疊車/淑女車/公路車/登山車/電動代步車/其他",
    "color": "主要顏色（中文）",
    "brand": "看得到的品牌文字，沒有就空字串",
    "wheel": "推測輪徑，例如 16吋/20吋/26吋/700C，不確定就空字串",
    "accessories": ["籃子","貨架","輔助輪","碟煞","變速"]等看得到的配件，沒有就空陣列,
    "keywords": ["其他有助比對的特徵詞"]
  }
}
不要輸出價格，不要編造編號。"""
    response = gemini_client.models.generate_content(
        model="gemini-3.5-flash-lite",
        contents=[types.Part.from_bytes(data=resize_image_bytes(image_bytes, 1024), mime_type="image/jpeg"), prompt],
        config=types.GenerateContentConfig(response_mime_type="application/json", temperature=0.1),
    )
    data = json.loads(response.text)
    if not isinstance(data, dict):
        raise ValueError("Gemini 回傳格式錯誤")
    code = data.get("code_on_photo")
    data["code_on_photo"] = str(code).strip().upper() if code else None
    data.setdefault("features", {})
    return data


_TYPE_SYNONYMS = {
    "兒童車": ["兒童", "童車"], "折疊車": ["折疊"], "淑女車": ["淑女"],
    "公路車": ["公路", "彎把", "平把"], "登山車": ["登山"],
    "電動代步車": ["電動", "代步"], "三輪車": ["三輪"],
}


def filter_candidates(features: dict, items: list[dict], limit: int = 10) -> list[dict]:
    """階段一後程式端篩選：用特徵比對品名文字，輸出最可能的候選（附 _score）。"""
    features = features or {}
    tokens: list[tuple[str, int]] = []
    color = str(features.get("color") or "").strip()
    if color:
        tokens.append((color, 3))
        for c in ("紅", "藍", "黑", "白", "黃", "綠", "紫", "粉", "銀", "灰", "橘", "米", "湖水藍", "薰衣草紫"):
            if c in color and c != color:
                tokens.append((c, 2))
    brand = str(features.get("brand") or "").strip()
    if brand:
        tokens.append((brand, 4))
    wheel = str(features.get("wheel") or "").strip()
    if wheel:
        tokens.append((wheel.replace("吋", ""), 2))
    bike_type = str(features.get("type") or "").strip()
    for key, syns in _TYPE_SYNONYMS.items():
        if bike_type and (key in bike_type or bike_type in key):
            tokens.extend((s, 2) for s in syns)
    for acc in features.get("accessories") or []:
        if str(acc).strip():
            tokens.append((str(acc).strip(), 1))
    for kw in features.get("keywords") or []:
        if str(kw).strip():
            tokens.append((str(kw).strip(), 1))

    scored = []
    for item in items:
        if item["code"] in PHOTO_LOOKUP_EXCLUDED_CODES:
            continue
        name = item.get("name", "")
        score = sum(w for tok, w in tokens if tok and tok.lower() in name.lower())
        if score > 0:
            scored.append({**item, "_score": score})
    scored.sort(key=lambda x: (-x["_score"], x["code"]))
    return scored[:limit]


def get_representative_image_bytes(code: str) -> bytes | None:
    """代表照快取：storage/representatives/{編號}.jpg（縮圖）+ .json 記錄時間。
    快取新鮮就直接用；過期/沒有就走現有 get_labeled_image_filename（本機→Drive）抓標價圖再存快取。"""
    code_upper = code.strip().upper()
    cache_path = REPRESENTATIVE_DIR / f"{code_upper}.jpg"
    meta_path = REPRESENTATIVE_DIR / f"{code_upper}.json"
    try:
        if cache_path.exists() and meta_path.exists():
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
            if time.time() - float(meta.get("ts", 0)) < REPRESENTATIVE_CACHE_TTL_SECONDS:
                return cache_path.read_bytes()
    except Exception:
        pass
    try:
        labeled_fname = get_labeled_image_filename(code_upper)
    except Exception:
        labeled_fname = None
    if not labeled_fname:
        # Drive 也抓不到時，有舊快取就先用舊的
        return cache_path.read_bytes() if cache_path.exists() else None
    labeled_path = LABELED_DIR / labeled_fname
    if not labeled_path.exists():
        return cache_path.read_bytes() if cache_path.exists() else None
    thumb = resize_image_bytes(labeled_path.read_bytes(), 768)
    try:
        cache_path.write_bytes(thumb)
        meta_path.write_text(json.dumps({"ts": time.time(), "source": labeled_fname}), encoding="utf-8")
    except Exception:
        pass
    return thumb


def refresh_representatives(codes: list[str] | None = None) -> tuple[int, int]:
    """管理員指令「更新代表照」：強制重抓代表照快取。回傳 (成功, 失敗)。"""
    targets = codes or [i["code"] for i in parse_sheet_items(get_sheet_rows_cached())]
    ok = fail = 0
    for code in targets:
        meta = REPRESENTATIVE_DIR / f"{code.strip().upper()}.json"
        try:
            meta.unlink(missing_ok=True)
        except Exception:
            pass
        if get_representative_image_bytes(code):
            ok += 1
        else:
            fail += 1
    return ok, fail


def match_photo_to_candidates(image_bytes: bytes, candidates: list[dict]) -> list[dict]:
    """階段二：查詢照 + 候選代表照送 Gemini 比對，回傳 [{code, confidence, reason}]（已排序）。"""
    if not gemini_client:
        raise RuntimeError("尚未設定 GEMINI_API_KEY")
    usable = []
    for cand in candidates:
        rep = get_representative_image_bytes(cand["code"])
        if rep:
            usable.append((cand, rep))
    if not usable:
        return []
    parts = [
        "第一張是客人傳的查詢照片，後面依序是候選商品的標價圖（每張前有編號品名）。"
        "請判斷查詢照片最可能是哪一台，只能從候選清單選；分不出來或都不是就給低信心，不要硬猜、不要編造編號、不要輸出價格。"
        '只回傳嚴格 JSON：{"rankings": [{"code": "編號", "confidence": 0到1, "reason": "簡短理由"}]}，依相似度由高到低，最多3台。',
        types.Part.from_bytes(data=resize_image_bytes(image_bytes, 768), mime_type="image/jpeg"),
    ]
    for cand, rep in usable:
        parts.append(f"候選 {cand['code']}：{cand.get('name','')}")
        parts.append(types.Part.from_bytes(data=rep, mime_type="image/jpeg"))
    response = gemini_client.models.generate_content(
        model="gemini-3.5-flash-lite",
        contents=parts,
        config=types.GenerateContentConfig(response_mime_type="application/json", temperature=0.1),
    )
    data = json.loads(response.text)
    valid = {c["code"]: c for c, _ in usable}
    rankings = []
    for entry in (data.get("rankings") or []):
        code = str(entry.get("code") or "").strip().upper()
        if code not in valid:
            continue
        try:
            conf = float(entry.get("confidence", 0))
        except (TypeError, ValueError):
            conf = 0.0
        rankings.append({**valid[code], "confidence": max(0.0, min(1.0, conf)),
                         "reason": str(entry.get("reason") or "")})
    rankings.sort(key=lambda x: -x["confidence"])
    return rankings[:3]


def classify_photo_match(rankings: list[dict]) -> str:
    """信心分級：high（≥0.85 且與第二名拉開）/ medium（≥0.6 或前兩名接近）/ low。"""
    if not rankings:
        return "low"
    top = rankings[0]["confidence"]
    second = rankings[1]["confidence"] if len(rankings) > 1 else 0.0
    if top >= 0.85 and top - second >= 0.07:
        return "high"
    if top >= 0.6:
        return "medium"
    return "low"


def photo_lookup(image_bytes: bytes) -> dict:
    """照片查價主流程（純查詢、零副作用）。價格永遠查試算表。
    回傳 {kind: code|high|medium|low|error, item?, candidates?, analysis?}"""
    try:
        analysis = analyze_photo_for_lookup(image_bytes)
    except Exception as exc:
        print(f"[照片查價] 階段一失敗: {exc!r}", flush=True)
        return {"kind": "error"}
    try:
        rows = get_sheet_rows_cached()
    except Exception as exc:
        print(f"[照片查價] 讀試算表失敗: {exc!r}", flush=True)
        return {"kind": "error", "analysis": analysis}
    code = analysis.get("code_on_photo")
    try:
        code_conf = float(analysis.get("code_confidence") or 0)
    except (TypeError, ValueError):
        code_conf = 0.0
    if code and code_conf >= 0.6:
        item = find_sheet_item(code, rows)
        if item:
            return {"kind": "code", "item": item, "analysis": analysis}
    if analysis.get("is_bike") is False:
        return {"kind": "low", "analysis": analysis}
    candidates = filter_candidates(analysis.get("features") or {}, parse_sheet_items(rows))
    if not candidates:
        return {"kind": "low", "analysis": analysis}
    try:
        rankings = match_photo_to_candidates(image_bytes, candidates)
    except Exception as exc:
        print(f"[照片查價] 階段二失敗: {exc!r}", flush=True)
        return {"kind": "error", "analysis": analysis}
    level = classify_photo_match(rankings)
    if level == "high":
        return {"kind": "high", "item": rankings[0], "candidates": rankings, "analysis": analysis}
    if level == "medium":
        return {"kind": "medium", "candidates": rankings, "analysis": analysis}
    return {"kind": "low", "candidates": rankings, "analysis": analysis}


def build_photo_lookup_reply(result: dict, is_group: bool) -> tuple[str | None, str | None]:
    """組回覆文字與要附的標價圖編號。
    2026-12-15 潘潘改定：群組照片認不出也要回「無法辨認」，不要靜默，
    不然她不知道機器人是不是壞了。一對一維持原本的回覆。"""
    kind = result.get("kind")
    if kind in ("code", "high"):
        # 認出是哪台（編號牌讀到，或相簿比對高信心）：回覆跟編號查價一樣，
        # 編號＋品名＋售價，已售出加註；標價照片由 reply_photo_lookup 另附。
        item = result["item"]
        return format_price_reply(item), item["code"]
    if kind == "medium":
        if is_group:
            # 群組：不夠確定也回無法辨認（2026-12-15 潘潘改定），不要靜默
            return "無法辨認 🙏 這張看不太確定是哪一台，麻煩拍編號牌那一面，或直接打編號（例如 A445）我幫你查價。", None
        cands = result.get("candidates") or []
        listing = "、".join(
            f"{c['code']} {format_item_price(c)}" + ("（已售出）" if c.get("sold") else "")
            for c in cands[:3]
        )
        text = f"看起來可能是這幾台：{listing}。麻煩對一下編號牌，或打編號我幫你查價喔"
        return text, (cands[0]["code"] if cands else None)
    if is_group:
        # 群組認不出 / 忙線都回無法辨認（2026-12-15 潘潘改定），不要靜默
        if kind == "error":
            return "無法辨認 🙏 查價忙線中，請稍後再傳一次，或直接打編號（例如 A445）查價。", None
        return "無法辨認 🙏 這張我認不出來，麻煩拍編號牌那一面，或直接打編號（例如 A445）我幫你查價。", None
    if kind == "error":
        return "查價忙線中 🙏 請稍後再傳一次，或直接打編號（例如 A445）查價。", None
    return "這張我認不出來 🙏 麻煩拍編號牌那一面，或直接打編號（例如 A445）我幫你查價。", None


def reply_photo_lookup(reply_token: str, result: dict, is_group: bool) -> bool:
    """依查價結果回覆 LINE（文字+標價圖）。群組認不出也回「無法辨認」。"""
    text, image_code = build_photo_lookup_reply(result, is_group)
    if text is None:
        return False
    messages = []
    if image_code and BASE_URL:
        try:
            labeled_fname = get_labeled_image_filename(image_code)
        except Exception:
            labeled_fname = None
        if labeled_fname:
            img_url = f"{BASE_URL}/images/{labeled_fname}"
            messages.append(ImageMessage(original_content_url=img_url, preview_image_url=img_url))
    messages.append(TextMessage(text=text))
    with ApiClient(configuration) as api_client:
        MessagingApi(api_client).reply_message(
            ReplyMessageRequest(reply_token=reply_token, messages=messages)
        )
    return True


def estimate_secondhand_price(image_bytes: bytes, code: str, item_name: str) -> dict:
    """呼叫 Gemini 視覺模型辨識商品成色並估算台灣二手建議售價。"""
    if not gemini_client:
        return {
            "item_name": item_name,
            "condition": "八成新",
            "suggested_price": 500,
            "price_range": "400 - 600",
            "note": "尚未設定 GEMINI_API_KEY，使用預設估價",
        }

    prompt = f"""你是台灣二手商品估價小助手。請根據這張照片與使用者提供的資訊，估算合理的台灣二手市場售價（新台幣）。
使用者提供的編號：{code}
使用者提供的品名／補充：{item_name}
定價策略：{PRICING_STRATEGY}

請只回傳嚴格的 JSON 格式（不要加 markdown 標記），欄位如下：
{{
  "item_name": "精簡清楚的中文品名與規格（若使用者有提供請保留並微調）",
  "condition": "請從以下擇一：全新未使用、九成新、八成新、七成新、六成新及以下",
  "suggested_price": 整數新台幣建議售價（例如 1200，不要有逗號或符號）,
  "price_range": "合理行情區間字串（例如 1000 - 1500）",
  "note": "30字以內的簡短外觀與賣點/瑕疵備註"
}}"""

    response = gemini_client.models.generate_content(
        model="gemini-3.5-flash-lite",
        contents=[
            types.Part.from_bytes(data=image_bytes, mime_type="image/jpeg"),
            prompt,
        ],
        config=types.GenerateContentConfig(
            response_mime_type="application/json",
            temperature=0.2,
        ),
    )
    data = json.loads(response.text)
    data["suggested_price"] = int(data.get("suggested_price", 0))
    return data


def load_font(size: int):
    """載入字型，優先尋找系統中文字型，若無則退回內建字型。"""
    candidates = [
        "/usr/share/fonts/opentype/noto/NotoSansCJK-Bold.ttc",
        "/usr/share/fonts/truetype/noto/NotoSansCJK-Bold.ttc",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    ]
    for path in candidates:
        if os.path.exists(path):
            try:
                return ImageFont.truetype(path, size)
            except OSError:
                continue
    return ImageFont.load_default()


def draw_price_tag(image_path: Path, code: str, price: int, output_path: Path) -> Path:
    """在照片右上角繪製高對比圓角價格標籤。"""
    img = Image.open(image_path).convert("RGBA")
    width, _ = img.size

    font_size_price = max(28, int(width * 0.048))
    font_size_code = max(20, int(width * 0.032))
    font_price = load_font(font_size_price)
    font_code = load_font(font_size_code)

    code_text = f"#{code.upper()}"
    price_text = f"NT$ {price:,}"

    overlay = Image.new("RGBA", img.size, (0, 0, 0, 0))
    draw = ImageDraw.Draw(overlay)

    bbox_code = draw.textbbox((0, 0), code_text, font=font_code)
    bbox_price = draw.textbbox((0, 0), price_text, font=font_price)

    code_w = bbox_code[2] - bbox_code[0]
    code_h = bbox_code[3] - bbox_code[1]
    price_w = bbox_price[2] - bbox_price[0]
    price_h = bbox_price[3] - bbox_price[1]

    pad_x = max(18, int(width * 0.025))
    pad_y = max(14, int(width * 0.018))
    line_gap = max(6, int(width * 0.008))
    margin = max(20, int(width * 0.03))

    box_w = max(code_w, price_w) + pad_x * 2
    box_h = code_h + price_h + line_gap + pad_y * 2

    x1 = width - margin - box_w
    y1 = margin
    x2 = width - margin
    y2 = y1 + box_h

    radius = max(12, int(box_h * 0.18))
    draw.rounded_rectangle(
        [(x1, y1), (x2, y2)],
        radius=radius,
        fill=(24, 34, 28, 220),
        outline=(255, 255, 255, 210),
        width=max(2, int(width * 0.003)),
    )

    draw.text(
        (x1 + pad_x, y1 + pad_y - bbox_code[1]),
        code_text,
        font=font_code,
        fill=(180, 235, 195, 255),
    )
    draw.text(
        (x1 + pad_x, y1 + pad_y + code_h + line_gap - bbox_price[1]),
        price_text,
        font=font_price,
        fill=(255, 232, 120, 255),
    )

    combined = Image.alpha_composite(img, overlay).convert("RGB")
    combined.save(output_path, format="JPEG", quality=92)
    return output_path


def upsert_sheet_item(
    code: str,
    item_name: str,
    condition: str,
    suggested_price: int,
    final_price: int | None,
    status: str,
    note: str,
    photo_link: str = "",
) -> str:
    """新增或更新 Google 試算表中的商品資料（含售出日期與相簿連結欄位）。"""
    ws = get_gspread_worksheet()
    code_upper = code.strip().upper()
    col_a = ws.col_values(1)

    target_row = None
    for idx, val in enumerate(col_a, start=1):
        if idx == 1:
            continue
        if str(val).strip().upper() == code_upper:
            target_row = idx
            break

    if target_row is not None:
        ws.update_cell(target_row, 2, item_name)
        ws.update_cell(target_row, 3, condition)
        ws.update_cell(target_row, 4, suggested_price)
        if final_price is not None:
            ws.update_cell(target_row, 5, final_price)
        ws.update_cell(target_row, 7, status)
        ws.update_cell(target_row, 8, note)
        if photo_link:
            ws.update_cell(target_row, 10, photo_link)
        return f"已更新第 {target_row} 列"

    total_rows = len(col_a)
    has_summary_row = total_rows >= 2 and str(col_a[-1]).strip().isdigit()
    insert_at = total_rows if has_summary_row else total_rows + 1

    formula_diff = f'=IF(ISBLANK(E{insert_at}), "", E{insert_at}-D{insert_at})'
    row_values = [
        code_upper,
        item_name,
        condition,
        suggested_price,
        final_price if final_price is not None else "",
        formula_diff,
        status,
        note,
        "",
        photo_link,
        "",
    ]
    ws.insert_row(row_values, index=insert_at, value_input_option="USER_ENTERED")
    return f"已新增至第 {insert_at} 列"


def update_sheet_price(code: str, new_price: int, photo_link: str = "") -> tuple[bool, str]:
    """依商品編號更新最終定價、狀態與相簿連結。"""
    ws = get_gspread_worksheet()
    code_upper = code.strip().upper()
    col_a = ws.col_values(1)

    for idx, val in enumerate(col_a, start=1):
        if idx == 1:
            continue
        if str(val).strip().upper() == code_upper:
            item_name = ws.cell(idx, 2).value or code_upper
            ws.update_cell(idx, 5, new_price)
            ws.update_cell(idx, 7, "已定價")
            if photo_link:
                ws.update_cell(idx, 10, photo_link)
            invalidate_sheet_cache(code_upper)
            return True, item_name
    return False, ""


def mark_sheet_sold(code: str, actual_price: int | None = None) -> tuple[bool, str, str, int | None]:
    """將商品標記為已售出，填入台灣今日日期與實際售出價格（K欄）。"""
    ws = get_gspread_worksheet()
    code_upper = code.strip().upper()
    col_a = ws.col_values(1)
    today_str = datetime.now(TZ_TW).strftime("%Y-%m-%d")

    for idx, val in enumerate(col_a, start=1):
        if idx == 1:
            continue
        if str(val).strip().upper() == code_upper:
            item_name = ws.cell(idx, 2).value or code_upper
            ws.update_cell(idx, 7, "已售出")
            ws.update_cell(idx, 9, today_str)
            if actual_price is not None:
                if not (ws.cell(1, 11).value or "").strip():
                    ws.update_cell(1, 11, "實際售出價")
                ws.update_cell(idx, 11, actual_price)
                recorded_price = actual_price
            else:
                f_raw = re.sub(r"[^\d]", "", ws.cell(idx, 5).value or "")
                s_raw = re.sub(r"[^\d]", "", ws.cell(idx, 4).value or "")
                recorded_price = int(f_raw) if f_raw else (int(s_raw) if s_raw else None)
            invalidate_sheet_cache(code_upper)
            return True, item_name, today_str, recorded_price
    return False, "", today_str, None



# ===== 群組售出確認 =====

def get_sold_confirm_worksheet():
    """取得「售出確認」分頁；不存在就建立（含表頭與設定區標籤）。"""
    sh = get_spreadsheet()
    try:
        ws = sh.worksheet(SOLD_CONFIRM_SHEET_NAME)
    except Exception:
        ws = sh.add_worksheet(title=SOLD_CONFIRM_SHEET_NAME, rows=1000, cols=16)
    rows = ws.get_all_values()
    if not rows or not (rows[0] and str(rows[0][0]).strip()):
        for col, header in enumerate(SOLD_CONFIRM_HEADERS, start=1):
            ws.update_cell(1, col, header)
        ws.update_cell(1, 15, "設定")
        ws.update_cell(SOLD_CONFIRM_SETTING_LABEL_CELL[0],
                       SOLD_CONFIRM_SETTING_LABEL_CELL[1], "售出群組ID")
    return ws


def get_bound_sold_group_id(ws=None) -> str:
    """售出確認要發的群組：環境變數優先，否則讀試算表設定區。"""
    env_group = os.environ.get("SOLD_CONFIRM_GROUP_ID", "").strip()
    if env_group:
        return env_group
    try:
        ws = ws or get_sold_confirm_worksheet()
        rows = ws.get_all_values()
        r, c = SOLD_CONFIRM_GROUP_CELL
        if len(rows) >= r and len(rows[r - 1]) >= c:
            return str(rows[r - 1][c - 1]).strip()
    except Exception:
        pass
    return ""


def bind_sold_group(group_id: str) -> None:
    """把售出群組 ID 存進試算表設定區（覆蓋舊綁定）。"""
    with _SOLD_CONFIRM_LOCK:
        ws = get_sold_confirm_worksheet()
        ws.update_cell(1, 15, "設定")
        ws.update_cell(SOLD_CONFIRM_SETTING_LABEL_CELL[0],
                       SOLD_CONFIRM_SETTING_LABEL_CELL[1], "售出群組ID")
        ws.update_cell(SOLD_CONFIRM_GROUP_CELL[0],
                       SOLD_CONFIRM_GROUP_CELL[1], group_id)


def _parse_sold_event_row(row_idx: int, r: list) -> dict | None:
    if not r or not str(r[0]).strip():
        return None
    def cell(i):
        return str(r[i]).strip() if len(r) > i else ""
    try:
        votes = json.loads(cell(9)) if cell(9) else {}
        if not isinstance(votes, dict):
            votes = {}
    except Exception:
        votes = {}
    return {
        "row": row_idx,
        "event_id": cell(0),
        "code": cell(1).upper(),
        "name": cell(2),
        "original_price": _price_to_int(cell(3)),
        "sold_price": _price_to_int(cell(4)),
        "sold_at": cell(5),
        "group_id": cell(6),
        "votes": votes,
        "yes": sum(1 for v in votes.values() if v == "yes"),
        "no": sum(1 for v in votes.values() if v == "no"),
        "status": cell(10) or "待確認",
        "confirmed_at": cell(11),
        "note": cell(12),
    }


def list_sold_events(ws=None) -> list[dict]:
    ws = ws or get_sold_confirm_worksheet()
    rows = ws.get_all_values()
    events = []
    for idx, r in enumerate(rows[1:], start=2):
        ev = _parse_sold_event_row(idx, r)
        if ev:
            events.append(ev)
    return events


def create_sold_event(code, name, original_price, sold_price, group_id, note="",
                      status="待確認") -> dict:
    """新增一筆售出事件（金額快照），回傳事件 dict。
    status="待群組確認"：群組售出先建事件、等群組點 ✅ 才標售出（此時試算表還沒改）。"""
    with _SOLD_CONFIRM_LOCK:
        ws = get_sold_confirm_worksheet()
        now_tw = datetime.now(TZ_TW)
        date_prefix = now_tw.strftime("%Y%m%d")
        existing = list_sold_events(ws)
        seq = sum(1 for e in existing if e["event_id"].startswith(date_prefix + "-")) + 1
        event_id = f"{date_prefix}-{seq:02d}"
        while any(e["event_id"] == event_id for e in existing):
            seq += 1
            event_id = f"{date_prefix}-{seq:02d}"
        sold_at = now_tw.strftime("%Y-%m-%d %H:%M:%S")
        ws.append_row([
            event_id, code.strip().upper(), name or "",
            int(original_price or 0), int(sold_price or 0), sold_at,
            group_id or "", 0, 0, "{}", status, "", note or "",
        ], value_input_option="USER_ENTERED")
        return {
            "event_id": event_id, "code": code.strip().upper(), "name": name or "",
            "original_price": int(original_price or 0),
            "sold_price": int(sold_price or 0), "sold_at": sold_at,
            "group_id": group_id or "", "votes": {}, "yes": 0, "no": 0,
            "status": status, "confirmed_at": "", "note": note or "",
        }


def latest_sold_event_for_code(code: str, include_cancelled: bool = False) -> dict | None:
    code_upper = (code or "").strip().upper()
    candidates = [e for e in list_sold_events()
                  if e["code"] == code_upper
                  and (include_cancelled or e["status"] != "已取消")]
    return candidates[-1] if candidates else None


def _handle_pending_sold_vote(event: dict, user_id, choice,
                              source_group_id=None) -> tuple[str, str]:
    """群組售出待確認事件（狀態=待群組確認）的投票處理。
    ✅ 金額正確：第一次點就真的標售出（試算表改已售出＋售出日期＋實際售出價），
    之後 Facebook 由系統排程下架；❌ 金額錯誤：取消這次登記，不標售出、不下架，
    請管理員重新輸入正確金額再觸發一次確認。"""
    with _SOLD_CONFIRM_LOCK:
        ws = get_sold_confirm_worksheet()
        event = next((e for e in list_sold_events(ws)
                      if e["event_id"] == event["event_id"]), None)
        if not event:
            return "notfound", "找不到這筆售出紀錄喔！"
        if event["status"] != "待群組確認":
            if event["status"] == "已確認":
                return "confirmed", "這筆已經確認標售出了 ✅"
            if event["status"] == "已取消":
                return "cancelled", "這筆已經取消了喔！"
            return "confirmed", "這筆已經處理過了喔！"
        if source_group_id and event["group_id"] and source_group_id != event["group_id"]:
            return "group_mismatch", ""
        code = event["code"]
        votes = dict(event["votes"])
        votes[user_id] = choice
        yes = sum(1 for v in votes.values() if v == "yes")
        no = sum(1 for v in votes.values() if v == "no")
        ws.update_cell(event["row"], 8, yes)
        ws.update_cell(event["row"], 9, no)
        ws.update_cell(event["row"], 10, json.dumps(votes, ensure_ascii=False))
        if choice == "no":
            _update_sold_event_status(event, "已取消",
                                      note="群組 ❌ 金額錯誤，已取消")
            return "cancelled", (
                f"❌ 金額不正確，已取消這次售出登記。{code} 還沒標售出、沒有下架喔！\n"
                f"請管理員重新輸入正確金額，例如「{code} 售出 1400」。")
        # choice == "yes"：真的標售出（防重複：試算表已是已售出就不再標）
        snapshot = get_item_snapshot(code)
        if snapshot and snapshot["status"] == "已售出":
            _update_sold_event_status(event, "已確認",
                                      note="群組 ✅ 確認時試算表已是已售出")
            return "confirmed", f"✅ {code} 試算表上已經是已售出了，沒有重複標。"
        found, item_name, today_str, recorded = mark_sheet_sold(
            code, event["sold_price"])
        if not found:
            _update_sold_event_status(event, "有問題", note="群組 ✅ 後找不到編號")
            return "error", f"⚠️ 找不到編號 {code}，無法標售出，請管理員檢查試算表。"
        _update_sold_event_status(event, "已確認", note="群組 ✅ 確認後標售出")
        return "ok", (
            f"✅ 金額正確！{code}（{item_name}）已標售出"
            f"（{today_str}，實際售出價 NT${recorded:,}）！\n"
            f"Facebook 將由系統下架，謝謝大家幫忙確認 🙏")


def record_sold_vote(event_id, user_id, choice, source_group_id=None) -> tuple[str, str]:
    """記錄投票。回傳 (狀態, 給點票者的回覆)。每人一票、可改票、管理員不計票。
    例外：狀態=待群組確認的事件，✅/❌ 直接決定要不要標售出（見 _handle_pending_sold_vote）。"""
    if choice not in ("yes", "no"):
        return "invalid", ""
    _pending = next((e for e in list_sold_events()
                     if e["event_id"] == event_id), None)
    if _pending and _pending["status"] == "待群組確認":
        return _handle_pending_sold_vote(_pending, user_id, choice,
                                         source_group_id=source_group_id)
    if _pending and _pending["status"] == "已確認":
        return "confirmed", "這筆已經確認標售出了 ✅"
    if _pending and _pending["status"] == "已取消":
        return "cancelled", "這筆已經取消了喔！"
    if is_admin(user_id):
        return "admin", "你是管理員，晚上私訊確認就好喔 😊"
    with _SOLD_CONFIRM_LOCK:
        ws = get_sold_confirm_worksheet()
        event = next((e for e in list_sold_events(ws) if e["event_id"] == event_id), None)
        if not event:
            return "notfound", "找不到這筆售出紀錄喔！"
        if source_group_id and event["group_id"] and source_group_id != event["group_id"]:
            return "group_mismatch", ""
        if event["status"] == "已確認":
            return "confirmed", "這筆管理員已確認，謝謝你 🙏"
        if event["status"] == "已取消":
            return "cancelled", "這筆售出已取消，謝謝你 🙏"
        votes = dict(event["votes"])
        previous = votes.get(user_id)
        if previous == choice:
            return "same", "已收到你的確認 ✅"
        votes[user_id] = choice
        yes = sum(1 for v in votes.values() if v == "yes")
        no = sum(1 for v in votes.values() if v == "no")
        ws.update_cell(event["row"], 8, yes)
        ws.update_cell(event["row"], 9, no)
        ws.update_cell(event["row"], 10, json.dumps(votes, ensure_ascii=False))
        if previous:
            label = "正確" if choice == "yes" else "不正確"
            return "changed", f"已改為「{label}」，謝謝你 🙏"
        return "ok", "已收到你的確認 ✅"


def _update_sold_event_status(event: dict, status: str, note: str | None = None) -> None:
    ws = get_sold_confirm_worksheet()
    ws.update_cell(event["row"], 11, status)
    if status == "已確認":
        ws.update_cell(event["row"], 12,
                       datetime.now(TZ_TW).strftime("%Y-%m-%d %H:%M:%S"))
    if note is not None:
        ws.update_cell(event["row"], 13, note)


def build_sold_flex_message(event: dict, correction: bool = False):
    """售出確認 Flex 卡：標價照片、編號、品名、原價、售出價、原價與售出價差異、
    「✅ 金額正確／❌ 金額錯誤」按鈕。待群組確認的卡標題是「待確認・售出」，
    還沒標售出，等點 ✅ 才標售出。"""
    code = event["code"]
    original = event["original_price"]
    sold = event["sold_price"]
    pending = event.get("status") == "待群組確認"
    if correction:
        title = f"✏️ 金額更正・已售出 {code}"
    elif pending:
        title = f"⏳ 待確認・售出 {code}"
    else:
        title = f"🎉 已售出 {code}"
    sold_line = f"售出金額：NT${sold:,}"
    if original and sold == original:
        sold_line += "（照原價）"
    body_contents = [
        {"type": "text", "text": title, "weight": "bold", "size": "lg"},
        {"type": "text", "text": event["name"] or code, "size": "md", "wrap": True},
        {"type": "separator", "margin": "md"},
        {"type": "text", "text": f"原本金額：NT${original:,}" if original else "原本金額：未定價",
         "size": "md", "margin": "md"},
        {"type": "text", "text": sold_line, "size": "md", "weight": "bold"},
    ]
    if original and sold != original:
        diff = sold - original
        body_contents.append({
            "type": "text",
            "text": f"差異：比原價{'便宜' if diff < 0 else '貴'} NT${abs(diff):,}",
            "size": "md", "weight": "bold", "color": "#E03131"})
    body_contents.append({
        "type": "text",
        "text": ("請大家幫忙確認金額對不對 👇\n"
                 "點 ✅ 金額正確就會標售出、Facebook 排程下架；"
                 "點 ❌ 金額錯誤就取消這次登記。") if pending else
                "請大家幫忙確認金額對不對 👇\n投票僅供參考，管理員晚上會再核對確認。",
        "size": "sm", "color": "#888888", "wrap": True, "margin": "md"})
    if pending:
        body_contents.append({
            "type": "text",
            "text": "（目前還沒標售出，等確認才會下架）",
            "size": "sm", "color": "#888888", "wrap": True})
    bubble = {
        "type": "bubble",
        "body": {"type": "box", "layout": "vertical", "contents": body_contents},
        "footer": {
            "type": "box", "layout": "horizontal", "spacing": "sm",
            "contents": [
                {"type": "button", "style": "primary", "color": "#06C755",
                 "action": {"type": "postback", "label": "✅ 金額正確",
                            "data": f"sold_vote:{event['event_id']}:yes"}},
                {"type": "button", "style": "secondary",
                 "action": {"type": "postback", "label": "❌ 金額錯誤",
                            "data": f"sold_vote:{event['event_id']}:no"}},
            ],
        },
    }
    labeled_fname = None
    try:
        labeled_fname = get_labeled_image_filename(code)
    except Exception:
        labeled_fname = None
    if labeled_fname and BASE_URL:
        bubble["hero"] = {
            "type": "image",
            "url": f"{BASE_URL}/images/{labeled_fname}",
            "size": "full", "aspectRatio": "4:3", "aspectMode": "cover",
        }
    alt = (f"已售出 {code}｜原價 NT${original:,}｜售出 NT${sold:,}，"
           f"請幫忙確認正確或不正確")
    return FlexMessage(alt_text=alt, contents=FlexContainer.from_dict(bubble))


def push_to_group(group_id: str, messages: list) -> bool:
    if not group_id:
        return False
    try:
        with ApiClient(configuration) as api_client:
            MessagingApi(api_client).push_message(
                PushMessageRequest(to=group_id, messages=messages)
            )
        return True
    except Exception:
        return False


def notify_sold_to_group(code, name, original_price, sold_price,
                         source_group_id=None, correction=False) -> tuple[dict | None, str]:
    """登記售出後發群組確認卡。回傳 (事件或 None, 給管理員的說明)。"""
    group_id = get_bound_sold_group_id() or (source_group_id or "")
    if not group_id:
        return None, "⚠️ 尚未綁定售出群組，群組確認卡未發。請在群組打「綁定售出群組」。"
    event = create_sold_event(code, name, original_price, sold_price, group_id,
                              note="金額更正重新投票" if correction else "")
    if push_to_group(group_id, [build_sold_flex_message(event, correction=correction)]):
        return event, "📣 已在群組發出售出確認卡，大家可以點正確／不正確。"
    return event, "⚠️ 群組確認卡發送失敗（可能被移出群組），請確認綁定群組。"


def get_item_snapshot(code: str) -> dict | None:
    """讀商品列快照（品名、原價、狀態），不排除範例/重複編號。"""
    code_upper = (code or "").strip().upper()
    rows = get_gspread_worksheet().get_all_values()
    for r in rows[1:]:
        if r and str(r[0]).strip().upper() == code_upper:
            final_price = _price_to_int(r[4] if len(r) > 4 else "")
            suggested_price = _price_to_int(r[3] if len(r) > 3 else "")
            return {
                "code": code_upper,
                "name": r[1].strip() if len(r) > 1 else "",
                "original_price": final_price or suggested_price,
                "status": r[6].strip() if len(r) > 6 else "",
            }
    return None


def cancel_sheet_sold(code: str) -> tuple[bool, str]:
    """取消售出：狀態改回上架中，清售出日期與實際售出價。"""
    ws = get_gspread_worksheet()
    code_upper = code.strip().upper()
    for idx, val in enumerate(ws.col_values(1), start=1):
        if idx == 1:
            continue
        if str(val).strip().upper() == code_upper:
            item_name = ws.cell(idx, 2).value or code_upper
            ws.update_cell(idx, 7, "上架中")
            ws.update_cell(idx, 9, "")
            ws.update_cell(idx, 11, "")
            invalidate_sheet_cache(code_upper)
            return True, item_name
    return False, ""


def update_sold_actual_price(code: str, new_price: int) -> tuple[bool, str]:
    """更正實際售出價（K 欄）。"""
    ws = get_gspread_worksheet()
    code_upper = code.strip().upper()
    for idx, val in enumerate(ws.col_values(1), start=1):
        if idx == 1:
            continue
        if str(val).strip().upper() == code_upper:
            item_name = ws.cell(idx, 2).value or code_upper
            ws.update_cell(idx, 11, new_price)
            invalidate_sheet_cache(code_upper)
            return True, item_name
    return False, ""


def _format_sold_event_line(event: dict) -> str:
    warn = f"⚠️ 有 {event['no']} 人點不正確，請特別看這台\n" if event["no"] else ""
    price_str = f"實售 NT${event['sold_price']:,}"
    if event["original_price"] and event["sold_price"] != event["original_price"]:
        price_str += f"（原定價 NT${event['original_price']:,}）"
    status_tag = {"待確認": "⏳待確認", "待群組確認": "⏳待群組確認",
                  "已確認": "✅已確認",
                  "有問題": "⚠️有問題", "已取消": "已取消"}.get(event["status"], event["status"])
    return (f"{warn}• {event['code']}｜{event['name']}｜{price_str}"
            f"｜正確 {event['yes']}／不正確 {event['no']}｜{status_tag}")


def get_today_sold_confirm_summary() -> str:
    """晚上確認用：今日售出清單＋票數，⚠️ 不正確排最前。"""
    today_str = datetime.now(TZ_TW).strftime("%Y-%m-%d")
    events = [e for e in list_sold_events()
              if e["sold_at"].startswith(today_str) and e["status"] != "已取消"]
    # 試算表今天售出、但沒有確認事件的（例如未綁定群組時登記的）也列出
    event_codes = {e["code"] for e in events}
    extra_lines, extra_actual, extra_listed = [], 0, 0
    rows = get_gspread_worksheet().get_all_values()
    for r in rows[1:]:
        if not r or not str(r[0]).strip():
            continue
        code = str(r[0]).strip().upper()
        status = r[6].strip() if len(r) > 6 else ""
        sold_date = r[8].strip() if len(r) > 8 else ""
        if status == "已售出" and sold_date == today_str and code not in event_codes:
            listed = _price_to_int(r[4] if len(r) > 4 else "") or _price_to_int(r[3] if len(r) > 3 else "")
            actual = _price_to_int(r[10] if len(r) > 10 else "") or listed
            extra_actual += actual
            extra_listed += listed
            name = r[1].strip() if len(r) > 1 else ""
            extra_lines.append(f"• {code}｜{name}｜實售 NT${actual:,}｜（無群組確認紀錄）")

    if not events and not extra_lines:
        return f"📅 今日（{today_str}）售出確認：目前沒有已售出商品喔！"

    events.sort(key=lambda e: (-e["no"], e["sold_at"]))
    total_actual = sum(e["sold_price"] for e in events) + extra_actual
    total_listed = sum(e["original_price"] for e in events) + extra_listed
    pending = sum(1 for e in events if e["status"] in ("待確認", "有問題"))
    lines = [_format_sold_event_line(e) for e in events] + extra_lines
    listed_note = (f"（原定價總計：NT${total_listed:,}）"
                   if total_listed and total_listed != total_actual else "")
    footer = ("\n\n沒問題打「全部確認」；某台有問題打「編號 有問題」。"
              if pending else "\n\n✅ 今日售出都確認完了！")
    return (f"🧹 今日（{today_str}）售出確認\n"
            f"共售出 {len(events) + len(extra_lines)} 台｜實際售出總金額：NT${total_actual:,}"
            f"{listed_note}｜待確認 {pending} 筆\n\n"
            + "\n".join(lines) + footer)


def get_pending_sold_summary() -> str:
    """所有未確認（待確認＋有問題）售出事件，⚠️ 不正確排最前。"""
    events = [e for e in list_sold_events()
              if e["status"] in ("待確認", "待群組確認", "有問題")]
    if not events:
        return "✅ 目前沒有待確認的售出紀錄喔！"
    events.sort(key=lambda e: (-e["no"], e["sold_at"]))
    lines = [f"{_format_sold_event_line(e)}（{e['sold_at'][:10]}）" for e in events]
    return (f"⏳ 待確認售出共 {len(events)} 筆\n\n" + "\n".join(lines)
            + "\n\n沒問題打「全部確認」（只確認今日）或「確認 編號」逐筆確認。")


def confirm_today_sold_events() -> str:
    """「全部確認」：今日待確認事件標已確認（有問題的保留提醒）。"""
    today_str = datetime.now(TZ_TW).strftime("%Y-%m-%d")
    with _SOLD_CONFIRM_LOCK:
        events = list_sold_events()
        targets = [e for e in events
                   if e["sold_at"].startswith(today_str) and e["status"] == "待確認"]
        problems = [e for e in events
                    if e["sold_at"].startswith(today_str) and e["status"] == "有問題"]
        for e in targets:
            _update_sold_event_status(e, "已確認")
    if not targets and not problems:
        return "今日沒有待確認的售出紀錄喔！"
    msg = f"✅ 今日 {len(targets)} 筆售出已全部確認！"
    if problems:
        codes = "、".join(e["code"] for e in problems)
        msg += f"\n⚠️ 還有 {len(problems)} 筆標記有問題（{codes}），處理好打「確認 編號」。"
    return msg


def confirm_sold_event_for_code(code: str) -> str:
    event = latest_sold_event_for_code(code)
    if not event:
        return f"找不到 {code.strip().upper()} 的售出確認紀錄喔！"
    if event["status"] == "已確認":
        return f"{event['code']} 已經確認過了 ✅"
    with _SOLD_CONFIRM_LOCK:
        _update_sold_event_status(event, "已確認")
    return f"✅ {event['code']}（{event['name']}）已確認！正確 {event['yes']}／不正確 {event['no']}。"


def mark_sold_event_problem(code: str) -> str:
    event = latest_sold_event_for_code(code)
    if not event:
        return f"找不到 {code.strip().upper()} 的售出確認紀錄喔！"
    with _SOLD_CONFIRM_LOCK:
        _update_sold_event_status(event, "有問題")
    return (f"⚠️ 已把 {event['code']}（{event['name']}）標記有問題，"
            f"會繼續在待確認清單提醒。處理好打「確認 {event['code']}」。")


def lookup_sheet_item(code: str) -> str | None:
    """依商品編號查詢試算表內的品名、價格、狀態與相簿連結。"""
    ws = get_gspread_worksheet()
    code_upper = code.strip().upper()
    rows = ws.get_all_values()
    for idx, r in enumerate(rows[1:], start=2):
        if not r or not str(r[0]).strip():
            continue
        if str(r[0]).strip().upper() == code_upper:
            name = r[1].strip() if len(r) > 1 else ""
            condition = r[2].strip() if len(r) > 2 else ""
            s_price = r[3].strip() if len(r) > 3 else ""
            f_price = r[4].strip() if len(r) > 4 else ""
            status = r[6].strip() if len(r) > 6 else ""
            note = r[7].strip() if len(r) > 7 else ""
            sold_date = r[8].strip() if len(r) > 8 else ""
            photo_link = r[9].strip() if len(r) > 9 else ""
            actual_price = r[10].strip() if len(r) > 10 else ""
            lines = [
                f"🔍 {code_upper} 商品與價格",
                f"品名：{name}",
                f"最終定價：{f_price or '尚未定價'}",
                f"建議售價：{s_price or '未填'}",
                f"成色：{condition or '未填'}",
                f"上架狀態：{status or '未填'}",
            ]
            if actual_price:
                lines.append(f"實際售出價：{actual_price}")
            if sold_date:
                lines.append(f"售出日期：{sold_date}")
            if note:
                lines.append(f"備註：{note}")
            if photo_link:
                lines.append(f"完整相簿：{photo_link}")
            return "\n".join(lines)
    return None


def format_price_reply(item: dict) -> str:
    """查價統一格式：編號＋品名＋售價，已售出加註（標價照片由呼叫端另附）。
    群組編號查價、群組照片查價、一對一編號查價都用這個格式。"""
    sold_tag = "（已售出）" if item.get("sold") else ""
    return (f"編號：{item['code']}{sold_tag}\n"
            f"品名：{item.get('name') or item['code']}\n"
            f"定價：{format_item_price(item)}")


def lookup_sheet_item_group(code: str) -> str | None:
    """群組／客人查價：只回傳編號＋品名＋定價（若已售出則加註），
    不加地點、營業時間或其他資訊；標價照片由呼叫端另附。"""
    ws = get_gspread_worksheet()
    code_upper = code.strip().upper()
    rows = ws.get_all_values()
    for r in rows[1:]:
        if not r or not str(r[0]).strip():
            continue
        if str(r[0]).strip().upper() == code_upper:
            s_price = _price_to_int(r[3] if len(r) > 3 else "")
            f_price = _price_to_int(r[4] if len(r) > 4 else "")
            status = r[6].strip() if len(r) > 6 else ""
            return format_price_reply({
                "code": code_upper,
                "name": r[1].strip() if len(r) > 1 else "",
                "price": f_price or s_price,
                "sold": status == "已售出",
            })
    return None


def get_sold_summary_by_period(mode: str) -> str:
    """統整今日、本週（近7天）或本月已售出車輛清單。mode: 'today'|'week'|'month'|'all'"""
    ws = get_gspread_worksheet()
    rows = ws.get_all_values()
    now_tw = datetime.now(TZ_TW)
    today_str = now_tw.strftime("%Y-%m-%d")
    month_prefix = now_tw.strftime("%Y-%m")
    week_ago = (now_tw - timedelta(days=6)).date()

    sold_items = []
    total_actual = 0
    total_listed = 0

    for idx, r in enumerate(rows[1:], start=2):
        if not r or not str(r[0]).strip():
            continue
        if idx == len(rows) and str(r[0]).strip().isdigit():
            continue
        status = r[6].strip() if len(r) > 6 else ""
        if status != "已售出":
            continue
        sold_date = r[8].strip() if len(r) > 8 else ""

        match_period = False
        if mode == "today":
            match_period = sold_date == today_str
        elif mode == "month":
            match_period = sold_date.startswith(month_prefix)
        elif mode == "week":
            try:
                d = datetime.strptime(sold_date, "%Y-%m-%d").date()
                match_period = d >= week_ago
            except ValueError:
                match_period = False
        elif mode == "all":
            match_period = True

        if not match_period:
            continue

        code = r[0].strip()
        name = r[1].strip() if len(r) > 1 else ""
        s_price = re.sub(r"[^\d]", "", r[3]) if len(r) > 3 else ""
        f_price = re.sub(r"[^\d]", "", r[4]) if len(r) > 4 else ""
        a_price = re.sub(r"[^\d]", "", r[10]) if len(r) > 10 else ""

        listed_val = int(f_price) if f_price else (int(s_price) if s_price else 0)
        actual_val = int(a_price) if a_price else listed_val
        total_actual += actual_val
        total_listed += listed_val

        date_tag = f"（{sold_date}）" if sold_date and mode != "today" else ""
        if a_price and listed_val > 0 and actual_val != listed_val:
            price_str = f"實售 NT${actual_val:,}（原定價 NT${listed_val:,}）"
        else:
            price_str = f"NT${actual_val:,}"
        sold_items.append(f"• {code}｜{name}｜{price_str}{date_tag}")

    title_map = {
        "today": f"今日（{today_str}）臉書下架清單",
        "week": "近 7 天已售出統整",
        "month": f"本月（{month_prefix}）已售出統整",
        "all": "所有已售出車輛清單",
    }
    title = title_map[mode]

    if not sold_items:
        return f"📅 {title}：目前沒有符合的已售出商品喔！"

    listing = "\n".join(sold_items)
    listed_note = (
        f"\n（原定價總計：NT${total_listed:,}）"
        if total_listed > 0 and total_listed != total_actual
        else ""
    )
    footer = (
        "\n\n請記得至 Facebook Marketplace 與粉專將以上品項下架！"
        if mode == "today"
        else "\n\n💡 若要統一清掉這些已售出紀錄與雲端相簿，請傳「清理已售出」。"
    )
    return (
        f"🧹 {title}\n"
        f"共售出 {len(sold_items)} 台｜實際售出總金額：NT${total_actual:,}{listed_note}\n\n"
        f"{listing}{footer}"
    )


def delete_all_sold_items() -> str:
    """刪除試算表中所有「已售出」的列，並將對應雲端相簿資料夾移至垃圾桶。"""
    ws = get_gspread_worksheet()
    rows = ws.get_all_values()

    sold_rows = []  # (row_index, code, name)
    for idx, r in enumerate(rows[1:], start=2):
        if not r or not str(r[0]).strip():
            continue
        if idx == len(rows) and str(r[0]).strip().isdigit():
            continue
        status = r[6].strip() if len(r) > 6 else ""
        if status == "已售出":
            code = r[0].strip().upper()
            name = r[1].strip() if len(r) > 1 else ""
            sold_rows.append((idx, code, name))

    if not sold_rows:
        return "目前試算表裡沒有狀態為「已售出」的資料喔！"

    deleted_names = []
    # 由下往上刪除試算表列，避免列號位移
    for row_idx, code, name in reversed(sold_rows):
        ws.delete_rows(row_idx)
        trash_vehicle_folder(code)
        deleted_names.append(f"• {code}（{name}）")

    deleted_names.reverse()
    summary = "\n".join(deleted_names)
    return (
        f"🗑️ 已清理 {len(sold_rows)} 筆已售出商品！\n"
        f"（試算表紀錄已刪除，雲端相簿資料夾已安全移至垃圾桶）\n\n"
        f"{summary}"
    )


def get_inventory_audit_summary() -> str:
    """「對帳測試／測試庫存」：只讀不改。回覆上架中總數與總金額、
    今日已售出清單與總金額、有問題的列（已售出但實際售出價空白、
    上架中但最終定價空白、已售出但售出日期空白），拿去跟現場車數對。"""
    rows = get_gspread_worksheet().get_all_values()
    today_str = datetime.now(TZ_TW).strftime("%Y-%m-%d")
    listed, today_sold, problems = [], [], []
    other_status: dict[str, int] = {}
    for r in rows[1:]:
        if not r or not str(r[0]).strip():
            continue
        code = str(r[0]).strip().upper()
        if code in PHOTO_LOOKUP_EXCLUDED_CODES or code.isdigit():
            continue
        name = r[1].strip() if len(r) > 1 else ""
        final_price = _price_to_int(r[4] if len(r) > 4 else "")
        suggested_price = _price_to_int(r[3] if len(r) > 3 else "")
        status = r[6].strip() if len(r) > 6 else ""
        sold_date = r[8].strip() if len(r) > 8 else ""
        actual_price = _price_to_int(r[10] if len(r) > 10 else "")
        price = final_price or suggested_price
        if status == "上架中":
            listed.append((code, price))
            if not final_price:
                problems.append(f"• {code}｜{name}｜上架中但最終定價空白")
        elif status == "已售出":
            if sold_date == today_str:
                today_sold.append((code, name, actual_price or price))
            if not actual_price:
                problems.append(f"• {code}｜{name}｜已售出但實際售出價空白")
            if not sold_date:
                problems.append(f"• {code}｜{name}｜已售出但售出日期空白")
        else:
            other_status[status or "未填"] = other_status.get(status or "未填", 0) + 1
    listed_total = sum(p for _, p in listed)
    today_total = sum(p for _, _, p in today_sold)
    lines = [
        f"🧾 對帳測試（{today_str}，只看不改，沒有改任何資料）",
        f"上架中：{len(listed)} 台｜總金額 NT${listed_total:,}",
    ]
    if other_status:
        lines.append("其他狀態：" + "、".join(
            f"{k} {v} 台" for k, v in sorted(other_status.items())))
    lines.append(f"今日已售出：{len(today_sold)} 台｜總金額 NT${today_total:,}")
    for code, name, price in today_sold[:20]:
        lines.append(f"• {code}｜{name}｜NT${price:,}")
    if len(today_sold) > 20:
        lines.append(f"…還有 {len(today_sold) - 20} 台")
    if problems:
        lines.append(f"\n⚠️ 有問題的列（{len(problems)} 筆）：")
        lines.extend(problems[:20])
        if len(problems) > 20:
            lines.append(f"…還有 {len(problems) - 20} 筆")
    else:
        lines.append("\n✅ 沒有發現有問題的列。")
    lines.append("\n拿這個跟現場車數對一對，對不上再跟我說是哪一台喔！")
    return "\n".join(lines)


def get_sheet_summary() -> str:
    """讀取試算表目前統計資訊。"""
    ws = get_gspread_worksheet()
    rows = ws.get_all_values()
    if len(rows) <= 1:
        return "目前試算表還沒有任何商品資料喔！"

    items = []
    total_suggested = 0
    total_final = 0
    priced_count = 0

    for idx, r in enumerate(rows[1:], start=2):
        if not r or not str(r[0]).strip():
            continue
        if idx == len(rows) and str(r[0]).strip().isdigit():
            continue
        code = r[0].strip()
        name = r[1].strip() if len(r) > 1 else ""
        s_price = re.sub(r"[^\d]", "", r[3]) if len(r) > 3 else ""
        f_price = re.sub(r"[^\d]", "", r[4]) if len(r) > 4 else ""
        status = r[6].strip() if len(r) > 6 else ""

        s_val = int(s_price) if s_price else 0
        f_val = int(f_price) if f_price else 0
        total_suggested += s_val
        if f_val > 0:
            total_final += f_val
            priced_count += 1
        price_disp = f"NT${f_val:,}" if f_val else f"(建議 NT${s_val:,})"
        items.append(f"• {code}｜{name}｜{price_disp}｜{status}")

    preview = "\n".join(items[:15])
    more = f"\n…還有 {len(items) - 15} 筆" if len(items) > 15 else ""
    return (
        f"📊 試算表目前統整\n"
        f"總件數：{len(items)} 件（已定價 {priced_count} 件）\n"
        f"總建議售價：NT${total_suggested:,}\n"
        f"總最終定價：NT${total_final:,}\n\n"
        f"{preview}{more}"
    )


STORE_TEMPLATE_BODY = """專賣二手腳踏車
每台車都有 檢查、整理、清潔
買回去即可騎乘 👍
🚲 現場多台腳踏車可挑選🚲
📌 商品說明
▲ 二手商品多少有使用痕跡，高標者請略過
▲ 功能正常，好騎無待修
▲ 每台車都有整理清潔
━━━━━━━━━━━━
⚠️ 注意事項
🧡 限定自取，不寄送
🧡 先到先得，不保留
🧡 看過喜歡再購買
🧡 二手商品售出不退
━━━━━━━━━━━━
📍 面交地點
高雄鳳山區武漢里活動中心附近
（830高雄市鳳山區武漢里武營路239巷23號）
🕒 面交時間
星期一～六
9:30－12:00
14:30－17:30
星期日
9:30－11:30
🔎 想看更多腳踏車可以點我頭像往下滑
🚲 喜歡建議先來試騎看看😊"""


def parse_listing_command(text: str) -> tuple[bool, str | None]:
    """解析 '我要上架' 或 '我要上架 B160' 指令。"""
    cleaned = text.strip()
    if cleaned in {"我要上架", "上架模板", "上架清單", "上架文案", "上架"}:
        return True, None
    m = re.match(
        r"^(?:我要上架|上架模板|上架文案|上架)\s*([A-Za-z]+\d+[A-Za-z0-9_-]*)$",
        cleaned,
        flags=re.IGNORECASE,
    )
    if m:
        return True, m.group(1).upper()
    m2 = re.match(
        r"^([A-Za-z]+\d+[A-Za-z0-9_-]*)\s*(?:我要上架|上架模板|上架文案|上架)$",
        cleaned,
        flags=re.IGNORECASE,
    )
    if m2:
        return True, m2.group(1).upper()
    return False, None


def get_listing_templates_message(target_code: str | None = None) -> str:
    """從試算表挑出待上架／上架中車款，產生可直接複製貼到臉書的上架模板。"""
    ws = get_gspread_worksheet()
    rows = ws.get_all_values()
    if len(rows) <= 1:
        return "目前試算表還沒有任何商品資料喔！"

    matched_blocks = []
    for idx, r in enumerate(rows[1:], start=2):
        if not r or not str(r[0]).strip():
            continue
        if idx == len(rows) and str(r[0]).strip().isdigit():
            continue
        code = r[0].strip().upper()
        status = r[6].strip() if len(r) > 6 else ""

        if target_code:
            if code != target_code:
                continue
        else:
            if status == "已售出":
                continue

        name = r[1].strip() if len(r) > 1 else ""
        condition = r[2].strip() if len(r) > 2 else ""
        s_price = re.sub(r"[^\d]", "", r[3]) if len(r) > 3 else ""
        f_price = re.sub(r"[^\d]", "", r[4]) if len(r) > 4 else ""
        note = r[7].strip() if len(r) > 7 else ""
        photo_link = r[9].strip() if len(r) > 9 else ""

        val = int(f_price) if f_price else (int(s_price) if s_price else 0)
        price_str = f"NT${val:,}" if val > 0 else "尚未定價"

        if target_code:
            lines = [
                f"商品金額: {price_str}",
                f"編號：{code}｜{name}",
                STORE_TEMPLATE_BODY,
            ]
            if photo_link:
                lines.append(f"\n📁 照片相簿：{photo_link}")
            return "\n".join(lines)

        block = [
            f"【{code}】{name}",
            f"售價：{price_str}｜車況：{condition or '二手良好'}｜狀態：{status or '待上架'}",
        ]
        if note:
            block.append(f"說明：{note}")
        if photo_link:
            block.append(f"相簿：{photo_link}")
        matched_blocks.append("\n".join(block))

    if target_code:
        return f"找不到編號 {target_code} 的資料喔！"

    if not matched_blocks:
        return "目前試算表裡沒有待上架的車款喔（全部都已售出或尚未新增）！"

    total_count = len(matched_blocks)
    shown_blocks = matched_blocks[:10]
    more_hint = f"\n\n（僅顯示前 10 台，共 {total_count} 台）" if total_count > 10 else ""
    body = "\n\n".join(shown_blocks)
    return (
        f"📋 待上架／上架中清單（共 {total_count} 台）\n\n"
        f"{body}{more_hint}\n\n"
        f"━━━━━━━━━━━━\n"
        f"📝 專屬上架文案模板：\n\n"
        f"商品金額:\n{STORE_TEMPLATE_BODY}\n\n"
        f"💡 想直接拿某一台「已填好金額的完整文案＋標價照片」，請傳：我要上架 編號（例如：我要上架 B160）"
    )


def parse_lookup_command(text: str) -> str | None:
    """解析單純輸入編號的查詢指令，例如 'B160'、'查 B160' 或 'B160 多少錢'。"""
    m = re.match(
        r"^(?:查|查詢)?\s*([A-Za-z]+\d+[A-Za-z0-9_-]*)(?:\s*(?:多少錢?|價格|價錢|[?？]))?$",
        text.strip(),
    )
    return m.group(1).upper() if m else None


def parse_collect_command(text: str) -> tuple[str, int] | None:
    """解析群組收款回報指令，例如 'B160 收款 2500'、'B160 收款2500' 或 '收款 B160 2500'。"""
    cleaned = text.strip()
    patterns = [
        r"^([A-Za-z0-9_-]{1,12})\s*收款\s*(?:NT\$|\$)?\s*([\d,]{2,9})\s*元?$",
        r"^收款\s*([A-Za-z0-9_-]{1,12})\s+(?:NT\$|\$)?\s*([\d,]{2,9})\s*元?$",
    ]
    for pat in patterns:
        m = re.match(pat, cleaned, flags=re.IGNORECASE)
        if m:
            return m.group(1).upper(), int(m.group(2).replace(",", ""))
    return None


def parse_item_meta(text: str) -> tuple[str, str]:
    """解析 'A01 折疊腳踏車' 或 'B160二手...' 格式，回傳 (編號, 品名)。"""
    cleaned = text.strip()
    match = re.match(r"^([A-Za-z0-9_-]{1,12})[\s,，:：]+(.+)$", cleaned)
    if match:
        return match.group(1).upper(), match.group(2).strip()
    match_nospace = re.match(r"^([A-Za-z]+\d+[A-Za-z0-9_-]*)([\u4e00-\u9fff].+)$", cleaned)
    if match_nospace:
        return match_nospace.group(1).upper(), match_nospace.group(2).strip()
    auto_code = f"P{int(time.time()) % 10000:04d}"
    return auto_code, cleaned


def parse_price_update(text: str) -> tuple[str, int] | None:
    """解析改價指令，例如 'A01 改 2800'、'改價 A01 2800' 或 'A01 2800'（必須有空白或改價字眼，避免誤判 B160）。"""
    cleaned = text.strip()
    patterns = [
        r"^(?:改價\s*)?([A-Za-z0-9_-]{1,12})\s*(?:改|調為|定價|=|：|:)\s*(?:NT\$|\$)?\s*([\d,]{2,7})\s*元?$",
        r"^(?:改價\s+)?([A-Za-z0-9_-]{1,12})\s+(?:NT\$|\$)?\s*([\d,]{2,7})\s*元?$",
    ]
    for pat in patterns:
        m = re.match(pat, cleaned, flags=re.IGNORECASE)
        if m:
            return m.group(1).upper(), int(m.group(2).replace(",", ""))
    return None


def parse_sold_command(text: str) -> tuple[str, int | None] | None:
    """解析已售出指令，支援帶實際成交價，例如 'B160 已售出 2500'、'已售出 B160 2500' 或 'B160 已售出'。"""
    cleaned = text.strip()
    patterns_with_price = [
        r"^([A-Za-z0-9_-]{1,12})\s*(?:已售出|售出|賣出了|賣掉)\s*(?:NT\$|\$)?\s*([\d,]{2,9})\s*元?$",
        r"^(?:已售出|售出)\s*([A-Za-z0-9_-]{1,12})\s+(?:NT\$|\$)?\s*([\d,]{2,9})\s*元?$",
    ]
    for pat in patterns_with_price:
        m = re.match(pat, cleaned, flags=re.IGNORECASE)
        if m:
            price_num = int(m.group(2).replace(",", ""))
            return m.group(1).upper(), price_num

    patterns_no_price = [
        r"^([A-Za-z0-9_-]{1,12})\s*(?:已售出|售出|賣出了|賣掉)$",
        r"^(?:已售出|售出)\s*([A-Za-z0-9_-]{1,12})$",
    ]
    for pat in patterns_no_price:
        m = re.match(pat, cleaned)
        if m:
            return m.group(1).upper(), None
    return None


def parse_sold_correction_command(text: str) -> tuple[str, int] | None:
    """解析售出金額更正，例如 'B158 售出改 1200'。"""
    m = re.match(
        r"^([A-Za-z0-9_-]{1,12})\s*售出改\s*(?:NT\$|\$)?\s*([\d,]{2,9})\s*元?$",
        text.strip(), flags=re.IGNORECASE,
    )
    return (m.group(1).upper(), int(m.group(2).replace(",", ""))) if m else None


def parse_cancel_sold_command(text: str) -> str | None:
    """解析取消售出，例如 '取消售出 B158' 或 'B158 取消售出'。"""
    cleaned = text.strip()
    for pat in (r"^取消售出\s*([A-Za-z0-9_-]{1,12})$",
                r"^([A-Za-z0-9_-]{1,12})\s*取消售出$"):
        m = re.match(pat, cleaned, flags=re.IGNORECASE)
        if m:
            return m.group(1).upper()
    return None


def parse_confirm_sold_command(text: str) -> str | None:
    """解析逐筆確認，例如 '確認 B158'。"""
    m = re.match(r"^確認\s*([A-Za-z0-9_-]{1,12})$", text.strip(), flags=re.IGNORECASE)
    return m.group(1).upper() if m else None


def parse_problem_sold_command(text: str) -> str | None:
    """解析標記有問題，例如 'B158 有問題'。"""
    m = re.match(r"^([A-Za-z0-9_-]{1,12})\s*有問題$", text.strip(), flags=re.IGNORECASE)
    return m.group(1).upper() if m else None


def process_first_photo_and_reply(
    reply_token: str, image_path: Path, code: str, item_name: str
) -> tuple[str, str]:
    """第 1 張照片：估價、壓字標價、建立該車專屬相簿資料夾、寫入試算表並回覆 LINE 訊息。"""
    image_bytes = image_path.read_bytes()
    est = estimate_secondhand_price(image_bytes, code, item_name)

    final_name = est.get("item_name", item_name)
    condition = est.get("condition", "八成新")
    suggested_price = int(est.get("suggested_price", 500))
    price_range = est.get("price_range", "")
    note = est.get("note", "")

    code_upper = code.upper()
    saved_orig = UPLOAD_DIR / f"{code_upper}.jpg"
    if image_path != saved_orig:
        saved_orig.write_bytes(image_bytes)

    labeled_filename = f"{code_upper}_{int(time.time())}.jpg"
    labeled_path = LABELED_DIR / labeled_filename
    draw_price_tag(saved_orig, code_upper, suggested_price, labeled_path)

    folder_id, folder_url = "", ""
    try:
        folder_id, folder_url = get_or_create_vehicle_folder(code_upper)
        if folder_id:
            upload_to_drive(saved_orig, f"{code_upper}_原圖_1.jpg", folder_id)
            upload_to_drive(labeled_path, f"{code_upper}_標價_{suggested_price}.jpg", folder_id)
    except Exception:
        folder_id, folder_url = "", ""

    sheet_msg = upsert_sheet_item(
        code=code_upper,
        item_name=final_name,
        condition=condition,
        suggested_price=suggested_price,
        final_price=suggested_price,
        status="待確認",
        note=note,
        photo_link=folder_url,
    )

    album_hint = f"\n📁 已建立 {code_upper} 雲端相簿並存檔" if folder_url else ""
    summary_text = (
        f"✅ 已完成估價與第 1 張標價（{sheet_msg}）{album_hint}\n"
        f"編號：{code_upper}\n"
        f"品名：{final_name}\n"
        f"成色：{condition}\n"
        f"建議二手價：NT${suggested_price:,}\n"
        f"行情區間：NT${price_range}\n"
        f"備註：{note}\n\n"
        f"📸 還可繼續傳這台車的其他角度照片（10張以內），都會自動收進 {code_upper} 相簿！\n"
        f"💡 改價：{code_upper} 改 1800｜售出：{code_upper} 已售出"
    )

    messages = []
    if BASE_URL:
        img_url = f"{BASE_URL}/images/{labeled_filename}"
        messages.append(
            ImageMessage(original_content_url=img_url, preview_image_url=img_url)
        )
    else:
        summary_text += "\n⚠️ 尚未設定 BASE_URL，暫時僅回傳文字統整。"

    messages.append(TextMessage(text=summary_text))

    with ApiClient(configuration) as api_client:
        MessagingApi(api_client).reply_message(
            ReplyMessageRequest(reply_token=reply_token, messages=messages)
        )
    return folder_id, folder_url


@app.route("/", methods=["GET"])
def health_check():
    return "LINE 二手估價小助手（支援一車多圖相簿、編號查圖與定期清理）運行中！", 200


@app.route("/images/<filename>", methods=["GET"])
def serve_labeled_image(filename: str):
    return send_from_directory(LABELED_DIR, filename)


@app.route("/callback", methods=["POST"])
def callback():
    signature = request.headers.get("X-Line-Signature", "")
    body = request.get_data(as_text=True)
    try:
        handler.handle(body, signature)
    except InvalidSignatureError:
        abort(400)
    return "OK"


@handler.add(MessageEvent, message=TextMessageContent)
def handle_text(event: MessageEvent):
    source_type = getattr(event.source, "type", "user")
    is_group = source_type in ("group", "room")
    user_id = (
        getattr(event.source, "user_id", None)
        or getattr(event.source, "group_id", None)
        or getattr(event.source, "room_id", "unknown")
    )
    text = event.message.text.strip()
    now = time.time()

    # 測試指令（2026-12-14 潘潘要求）：群組／私訊都能測，不查試算表、不叫 Gemini，
    # 只回一句話，最能測出機器人有沒有活著／有沒有當機。
    if text.lower() in {"測試", "test", "ping", "機器人在嗎", "在嗎"}:
        from datetime import datetime, timezone, timedelta
        now_tpe = datetime.now(timezone(timedelta(hours=8))).strftime("%m/%d %H:%M")
        reply_txt = (
            f"機器人在喔 😊 現在是 {now_tpe}，我正常運作中。\n"
            "可以打編號查價（例如 A445），或傳腳踏車照片給我查價。"
        )
        with ApiClient(configuration) as api_client:
            MessagingApi(api_client).reply_message(
                ReplyMessageRequest(reply_token=event.reply_token,
                                    messages=[TextMessage(text=reply_txt)])
            )
        return

    if is_group:
        # 綁定售出群組：只有管理員本人在群組打才生效
        if text == "綁定售出群組":
            group_id = (getattr(event.source, "group_id", None)
                        or getattr(event.source, "room_id", None) or "")
            actual_user_id = getattr(event.source, "user_id", None)
            if group_id and is_admin(actual_user_id):
                bind_sold_group(group_id)
                reply_txt = "✅ 已綁定這個群組為售出確認群組！之後售出登記會在這裡發確認卡。"
            elif not get_admin_user_id():
                reply_txt = "⛔ 尚未綁定管理員，請管理員先私訊機器人傳「綁定管理員」，再回來打「綁定售出群組」。"
            else:
                reply_txt = "⛔ 只有管理員本人可以綁定售出群組喔！"
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token,
                                        messages=[TextMessage(text=reply_txt)])
                )
            return

        # 對帳測試：群組只有管理員潘潘本人能打（2026-12-15 潘潘確認），
        # 其他人打了只回拒絕、不給任何庫存數字；只讀不改，拿去跟現場車數對
        if text in {"對帳測試", "測試庫存", "對帳", "庫存對帳"}:
            actual_user_id = getattr(event.source, "user_id", None)
            if not is_admin(actual_user_id):
                if not get_admin_user_id():
                    reply_txt = "⛔ 尚未綁定管理員，請管理員先私訊機器人傳「綁定管理員」再來對帳喔！"
                else:
                    reply_txt = "⛔ 對帳測試只有管理員本人可以用喔！"
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(reply_token=event.reply_token,
                                            messages=[TextMessage(text=reply_txt)])
                    )
                return
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token,
                                        messages=[TextMessage(text=get_inventory_audit_summary())])
                )
            return

        # 群組售出：只有管理員潘潘本人打才生效，先跳確認卡、等群組點 ✅ 才標售出
        sold_cmd = parse_sold_command(text)
        if sold_cmd:
            sold_code, sold_price = sold_cmd
            actual_user_id = getattr(event.source, "user_id", None)
            group_id = (getattr(event.source, "group_id", None)
                        or getattr(event.source, "room_id", None) or "")
            if not is_admin(actual_user_id):
                if not get_admin_user_id():
                    reply_txt = "⛔ 尚未綁定管理員，請管理員先私訊機器人傳「綁定管理員」再來標售出喔！"
                else:
                    reply_txt = "⛔ 只有管理員可以標售出喔！"
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(reply_token=event.reply_token,
                                            messages=[TextMessage(text=reply_txt)])
                    )
                return
            snapshot = get_item_snapshot(sold_code)
            if not snapshot:
                reply_txt = f"找不到編號 {sold_code}，請確認試算表內是否有這個編號喔！"
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(reply_token=event.reply_token,
                                            messages=[TextMessage(text=reply_txt)])
                    )
                return
            if snapshot["status"] == "已售出":
                reply_txt = (f"⚠️ {sold_code}（{snapshot['name']}）已經登記售出了，"
                             f"沒有重複登記。金額要改打「{sold_code} 售出改 金額」，"
                             f"登記錯打「取消售出 {sold_code}」。")
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(reply_token=event.reply_token,
                                            messages=[TextMessage(text=reply_txt)])
                    )
                return
            pending = latest_sold_event_for_code(sold_code)
            if pending and pending["status"] == "待群組確認":
                reply_txt = (f"⏳ {sold_code} 已經有一張待確認的售出卡了，"
                             f"請大家先點 ✅ 金額正確 或 ❌ 金額錯誤，"
                             f"確認完再重新登記喔！")
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(reply_token=event.reply_token,
                                            messages=[TextMessage(text=reply_txt)])
                    )
                return
            actual_price = sold_price if sold_price is not None else snapshot["original_price"]
            sold_event = create_sold_event(
                sold_code, snapshot["name"], snapshot["original_price"],
                actual_price, group_id,
                note="群組售出・等 ✅ 才標售出", status="待群組確認")
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token,
                                        messages=[build_sold_flex_message(sold_event)])
                )
            return

        collect_cmd = parse_collect_command(text)
        if collect_cmd:
            code, amount = collect_cmd
            item_check = lookup_sheet_item_group(code)
            if not item_check:
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(
                            reply_token=event.reply_token,
                            messages=[TextMessage(text=f"找不到編號 {code} 的資料喔！")],
                        )
                    )
                return

            confirm_msg = TemplateMessage(
                alt_text=f"收到 {code} 收款 NT${amount:,} 回報，請管理員確認是否同意",
                template=ConfirmTemplate(
                    text=f"📩 收到收款回報\n編號：{code}\n金額：NT${amount:,}\n請管理員確認是否同意登記售出？",
                    actions=[
                        PostbackAction(label="同意", data=f"sale_approve:{code}:{amount}"),
                        PostbackAction(label="不同意", data=f"sale_reject:{code}:{amount}"),
                    ],
                ),
            )
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[confirm_msg])
                )
            return

        lookup_code = parse_lookup_command(text)
        if not lookup_code:
            return
        result_txt = lookup_sheet_item_group(lookup_code)
        if not result_txt:
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(
                        reply_token=event.reply_token,
                        messages=[TextMessage(text=f"找不到編號 {lookup_code} 的資料喔！")],
                    )
                )
            return
        messages = []
        labeled_fname = get_labeled_image_filename(lookup_code)
        if labeled_fname and BASE_URL:
            img_url = f"{BASE_URL}/images/{labeled_fname}"
            messages.append(
                ImageMessage(original_content_url=img_url, preview_image_url=img_url)
            )
        messages.append(TextMessage(text=result_txt))
        with ApiClient(configuration) as api_client:
            MessagingApi(api_client).reply_message(
                ReplyMessageRequest(reply_token=event.reply_token, messages=messages)
            )
        return

    # 管理員綁定：只允許尚未綁定時綁定，或由現任管理員本人改綁，避免被搶綁
    if text == "綁定管理員":
        if can_bind_admin(user_id):
            save_admin_user_id(user_id)
            reply_txt = "✅ 已將你綁定為管理員！"
        else:
            reply_txt = "⛔ 管理員已綁定，只有管理員本人可以變更喔！"
        with ApiClient(configuration) as api_client:
            MessagingApi(api_client).reply_message(
                ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
            )
        return
    if not get_admin_user_id():
        # 尚未綁定：第一位私訊者自動綁定（維持原行為，部署後請潘潘先私訊一次確認）
        save_admin_user_id(user_id)

    # 非管理員私訊：只能查價（打編號/傳照片），管理指令一律不執行
    if not is_admin(user_id):
        lookup_code = parse_lookup_command(text)
        if lookup_code and lookup_code not in PHOTO_LOOKUP_EXCLUDED_CODES:
            result_txt = lookup_sheet_item_group(lookup_code)
            if not result_txt:
                reply_txt = f"找不到編號 {lookup_code} 的資料喔！"
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                    )
                return
            messages = []
            labeled_fname = get_labeled_image_filename(lookup_code)
            if labeled_fname and BASE_URL:
                img_url = f"{BASE_URL}/images/{labeled_fname}"
                messages.append(ImageMessage(original_content_url=img_url, preview_image_url=img_url))
            messages.append(TextMessage(text=result_txt))
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=messages)
                )
            return
        with ApiClient(configuration) as api_client:
            MessagingApi(api_client).reply_message(
                ReplyMessageRequest(
                    reply_token=event.reply_token,
                    messages=[TextMessage(text="我可以幫你查價喔！打商品編號（例如 A445）或傳腳踏車照片給我就可以 😊")],
                )
            )
        return

    with get_user_lock(user_id):
        if text in {"更新代表照", "刷新代表照"}:
            ok, fail = refresh_representatives()
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(
                        reply_token=event.reply_token,
                        messages=[TextMessage(text=f"🖼️ 代表照快取更新完成：成功 {ok} 台、找不到標價圖 {fail} 台。")],
                    )
                )
            return

        # 1. 今日／本週／本月已售出統整（今日版含群組投票票數，晚上確認用）
        if text in {"今日已售出", "今天已售出", "下架清單", "今日售出", "今天賣出"}:
            summary = get_today_sold_confirm_summary()
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=summary)])
                )
            return

        if text in {"本週已售出", "這週已售出", "本周已售出", "這周已售出", "週統整"}:
            summary = get_sold_summary_by_period("week")
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=summary)])
                )
            return

        if text in {"本月已售出", "這個月已售出", "月統整"}:
            summary = get_sold_summary_by_period("month")
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=summary)])
                )
            return

        # 1.5 晚上售出確認：全部確認／待確認清單／逐筆確認／標記有問題
        if text in {"全部確認", "今日全部確認"}:
            reply_txt = confirm_today_sold_events()
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                )
            return

        if text in {"待確認售出", "未確認售出", "待確認清單"}:
            reply_txt = get_pending_sold_summary()
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                )
            return

        confirm_code = parse_confirm_sold_command(text)
        if confirm_code:
            reply_txt = confirm_sold_event_for_code(confirm_code)
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                )
            return

        problem_code = parse_problem_sold_command(text)
        if problem_code:
            reply_txt = mark_sold_event_problem(problem_code)
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                )
            return

        # 2. 清理／刪除已售出（兩段式防呆確認）
        if text in {"清理已售出", "刪除已售出", "清空已售出"}:
            preview = get_sold_summary_by_period("all")
            if "目前沒有符合" in preview:
                msg = preview
            else:
                msg = (
                    f"{preview}\n\n"
                    f"⚠️ 確認要把以上「已售出」車輛從試算表刪除、並將它們的雲端相簿移至垃圾桶嗎？\n"
                    f"確認請回覆：「確認刪除已售出」"
                )
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=msg)])
                )
            return

        if text == "確認刪除已售出":
            result = delete_all_sold_items()
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=result)])
                )
            return

        # 2.5 我要上架（輸出可直接複製的臉書上架模板）
        is_listing_cmd, listing_code = parse_listing_command(text)
        if is_listing_cmd:
            tpl_msg = get_listing_templates_message(listing_code)
            messages = []
            if listing_code and not tpl_msg.startswith("找不到編號"):
                labeled_fname = get_labeled_image_filename(listing_code)
                if labeled_fname and BASE_URL:
                    img_url = f"{BASE_URL}/images/{labeled_fname}"
                    messages.append(
                        ImageMessage(original_content_url=img_url, preview_image_url=img_url)
                    )
            messages.append(TextMessage(text=tpl_msg))
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=messages)
                )
            return

        # 對帳測試：一對一管理員也能打，只讀不改，拿去跟現場車數對
        if text in {"對帳測試", "測試庫存", "對帳", "庫存對帳"}:
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token,
                                        messages=[TextMessage(text=get_inventory_audit_summary())])
                )
            return

        # 3. 查詢全部清單
        if text in {"清單", "列表", "統計", "查詢"}:
            summary = get_sheet_summary()
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=summary)])
                )
            return

        # 4. 取消售出／售出金額更正（群組補發更正卡重新投票）
        cancel_code = parse_cancel_sold_command(text)
        if cancel_code:
            found, item_name = cancel_sheet_sold(cancel_code)
            if not found:
                reply_txt = f"找不到編號 {cancel_code}，請確認試算表內是否有這個編號喔！"
            else:
                old_event = latest_sold_event_for_code(cancel_code)
                group_note = ""
                if old_event:
                    with _SOLD_CONFIRM_LOCK:
                        _update_sold_event_status(old_event, "已取消", note="管理員取消售出")
                    if old_event["group_id"] and push_to_group(old_event["group_id"], [
                        TextMessage(text=f"↩️ {cancel_code}（{item_name}）售出取消，商品還在喔！")
                    ]):
                        group_note = "\n📣 已在群組通知售出取消。"
                reply_txt = f"↩️ 已取消 {cancel_code}（{item_name}）的售出登記，狀態改回上架中。{group_note}"
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                )
            return

        correction_cmd = parse_sold_correction_command(text)
        if correction_cmd:
            corr_code, new_sold_price = correction_cmd
            snapshot = get_item_snapshot(corr_code)
            found, item_name = update_sold_actual_price(corr_code, new_sold_price)
            if not found:
                reply_txt = f"找不到編號 {corr_code}，請確認試算表內是否有這個編號喔！"
            else:
                old_event = latest_sold_event_for_code(corr_code)
                if old_event:
                    with _SOLD_CONFIRM_LOCK:
                        _update_sold_event_status(
                            old_event, "已取消",
                            note=f"金額更正為 NT${new_sold_price:,}，舊票作廢")
                original_price = snapshot["original_price"] if snapshot else 0
                _, group_note = notify_sold_to_group(
                    corr_code, item_name, original_price, new_sold_price,
                    source_group_id=old_event["group_id"] if old_event else None,
                    correction=True,
                )
                reply_txt = (f"✏️ 已將 {corr_code}（{item_name}）售出金額更正為 "
                             f"NT${new_sold_price:,}。\n{group_note}")
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                )
            return

        # 4.5 標記已售出指令（支援帶實際售出價格；登記後發群組確認卡）
        sold_cmd = parse_sold_command(text)
        if sold_cmd:
            sold_code, actual_price = sold_cmd
            snapshot = get_item_snapshot(sold_code)
            if snapshot and snapshot["status"] == "已售出":
                reply_txt = (f"⚠️ {sold_code}（{snapshot['name']}）已經登記售出了，"
                             f"沒有重複登記。金額要改打「{sold_code} 售出改 金額」，"
                             f"登記錯打「取消售出 {sold_code}」。")
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                    )
                return
            found, item_name, today_str, recorded_price = mark_sheet_sold(sold_code, actual_price)
            if found:
                price_info = f"｜實際售出價：NT${recorded_price:,}" if recorded_price is not None else ""
                original_price = snapshot["original_price"] if snapshot else (recorded_price or 0)
                _, group_note = notify_sold_to_group(
                    sold_code, item_name, original_price, recorded_price or 0)
                reply_txt = (
                    f"🎉 已將 {sold_code}（{item_name}）標記為「已售出」（{today_str}{price_info}）！\n"
                    f"{group_note}\n"
                    f"晚上傳「今日已售出」看票數確認，週／月底可傳「本週已售出」或「本月已售出」看總金額。"
                )
            else:
                reply_txt = f"找不到編號 {sold_code}，請確認試算表內是否有這個編號喔！"
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                )
            return

        # 5. 改價錢指令
        price_cmd = parse_price_update(text)
        if price_cmd:
            code, new_price = price_cmd
            orig_path = UPLOAD_DIR / f"{code}.jpg"
            if not orig_path.exists():
                download_original_from_drive(code, orig_path)

            folder_url = ""
            messages = []
            new_filename = f"{code}_{int(now)}.jpg"
            labeled_path = LABELED_DIR / new_filename

            if orig_path.exists():
                draw_price_tag(orig_path, code, new_price, labeled_path)
                try:
                    folder_id, folder_url = get_or_create_vehicle_folder(code)
                    if folder_id:
                        upload_to_drive(labeled_path, f"{code}_標價_{new_price}.jpg", folder_id)
                except Exception:
                    folder_url = ""

            found, item_name = update_sheet_price(code, new_price, folder_url)
            if not found:
                reply_txt = f"找不到編號 {code}，請確認試算表內是否有這個編號喔！"
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                    )
                return

            if orig_path.exists() and BASE_URL:
                img_url = f"{BASE_URL}/images/{new_filename}"
                messages.append(
                    ImageMessage(original_content_url=img_url, preview_image_url=img_url)
                )
                reply_txt = f"💰 已更新 {code}（{item_name}）的最終定價為 NT${new_price:,}，並重新產生標價圖與存進 {code} 相簿！"
            else:
                reply_txt = f"💰 已更新試算表 {code}（{item_name}）為 NT${new_price:,}！"
            messages.append(TextMessage(text=reply_txt))

            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=messages)
                )
            return

        # 6. 單打編號查詢：回傳編號＋品名＋售價＋標價照片（已售出加註），
        # 跟群組查價同一格式；詳細版 lookup_sheet_item 保留在函式區，未在流程使用
        lookup_code = parse_lookup_command(text)
        if lookup_code:
            result_txt = lookup_sheet_item_group(lookup_code)
            if not result_txt:
                result_txt = (
                    f"試算表裡目前找不到編號 {lookup_code} 喔！\n"
                    f"如果要新增這台車，請傳「{lookup_code} 車名」或直接傳照片給我。"
                )
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=result_txt)])
                    )
                return

            messages = []
            labeled_fname = get_labeled_image_filename(lookup_code)
            if labeled_fname and BASE_URL:
                img_url = f"{BASE_URL}/images/{labeled_fname}"
                messages.append(
                    ImageMessage(original_content_url=img_url, preview_image_url=img_url)
                )
            messages.append(TextMessage(text=result_txt))

            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=messages)
                )
            return

        # 7. 待補充編號品名的照片
        state = PENDING_STATE.get(user_id)
        if state and state.get("mode") == "wait_meta" and (now - state["ts"] < STATE_TTL_SECONDS):
            code, item_name = parse_item_meta(text)
            img_path = Path(state["image_path"])
            if img_path.exists():
                folder_id, folder_url = process_first_photo_and_reply(
                    event.reply_token, img_path, code, item_name
                )
                PENDING_STATE[user_id] = {
                    "mode": "wait_image",
                    "code": code,
                    "name": item_name,
                    "photo_count": 1,
                    "folder_id": folder_id,
                    "folder_url": folder_url,
                    "ts": now,
                }
                return

        # 8. 收到「編號 品名」，進入等待照片模式（支援連續傳最多 10 張）
        code, item_name = parse_item_meta(text)
        PENDING_STATE[user_id] = {
            "mode": "wait_image",
            "code": code,
            "name": item_name,
            "photo_count": 0,
            "folder_id": "",
            "folder_url": "",
            "ts": now,
        }
        with ApiClient(configuration) as api_client:
            MessagingApi(api_client).reply_message(
                ReplyMessageRequest(
                    reply_token=event.reply_token,
                    messages=[
                        TextMessage(
                            text=f"收到！編號：{code}｜品名：{item_name}\n請接著傳送商品照片給我 📸（可連續傳 1～10 張，第 1 張會估價標價，其餘自動收進 {code} 相簿）"
                        )
                    ],
                )
            )


@handler.add(MessageEvent, message=ImageMessageContent)
def handle_image(event: MessageEvent):
    source_type = getattr(event.source, "type", "user")
    is_group = source_type in ("group", "room")
    now = time.time()

    if is_group:
        # 群組照片查價（潘潘已決定開放）：限流防洗版，認不出回「無法辨認」
        group_key = (
            getattr(event.source, "group_id", None)
            or getattr(event.source, "room_id", None)
            or "group"
        )
        if not allow_group_photo_lookup(str(group_key), now):
            return
        with ApiClient(configuration) as api_client:
            image_bytes = MessagingApiBlob(api_client).get_message_content(event.message.id)
        result = photo_lookup(image_bytes)
        reply_photo_lookup(event.reply_token, result, is_group=True)
        return

    user_id = getattr(event.source, "user_id", "unknown")
    with ApiClient(configuration) as api_client:
        blob_api = MessagingApiBlob(api_client)
        image_bytes = blob_api.get_message_content(event.message.id)

    with get_user_lock(user_id):
        state = PENDING_STATE.get(user_id)
        # 管理員在 wait_image 狀態（剛給編號品名）→ 照舊估價上架，不查價
        if is_admin(user_id) and state and state.get("mode") == "wait_image" and (now - state["ts"] < STATE_TTL_SECONDS):
            code = state["code"]
            item_name = state["name"]
            count = state.get("photo_count", 0) + 1
            state["photo_count"] = count
            state["ts"] = now

            if count == 1:
                temp_path = UPLOAD_DIR / f"tmp_{user_id}_{int(now)}.jpg"
                temp_path.write_bytes(image_bytes)
                folder_id, folder_url = process_first_photo_and_reply(
                    event.reply_token, temp_path, code, item_name
                )
                state["folder_id"] = folder_id
                state["folder_url"] = folder_url
                return

            extra_path = UPLOAD_DIR / f"{code}_{count}_{int(now)}.jpg"
            extra_path.write_bytes(image_bytes)
            folder_id = state.get("folder_id", "")
            if not folder_id:
                folder_id, _ = get_or_create_vehicle_folder(code)
                state["folder_id"] = folder_id
            if folder_id:
                upload_to_drive(extra_path, f"{code}_原圖_{count}.jpg", folder_id)

            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(
                        reply_token=event.reply_token,
                        messages=[
                            TextMessage(
                                text=f"📸 已收錄第 {count} 張照片到 {code} 雲端相簿！（換下一台車時直接輸入新「編號 車名」即可）"
                            )
                        ],
                    )
                )
            return

        # 直接傳照片 → 先查價（管理員與一般客人私訊都開放查價）
        result = photo_lookup(image_bytes)
        if result.get("kind") in ("code", "high", "medium"):
            reply_photo_lookup(event.reply_token, result, is_group=False)
            return

        # 查不到：管理員轉 wait_meta 問是否估價上架（照片暫存不用重傳）；客人請拍編號牌
        if is_admin(user_id):
            temp_path = UPLOAD_DIR / f"tmp_{user_id}_{int(now)}.jpg"
            temp_path.write_bytes(image_bytes)
            PENDING_STATE[user_id] = {
                "mode": "wait_meta",
                "image_path": str(temp_path),
                "ts": now,
            }
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(
                        reply_token=event.reply_token,
                        messages=[
                            TextMessage(
                                text="這台我查不到，可能是新車 🚲\n要估價上架的話請回「編號 品名」（例如：B165 紅色折疊腳踏車），我馬上幫你估價建相簿；若是舊車，麻煩拍編號牌那一面，或直接打編號查價。"
                            )
                        ],
                    )
                )
            return

        reply_photo_lookup(event.reply_token, result, is_group=False)


@handler.add(PostbackEvent)
def handle_postback(event: PostbackEvent):
    data = event.postback.data or ""

    # 群組售出確認投票：每人一票、可改票、管理員不計票、票數不公開
    if data.startswith("sold_vote:"):
        parts = data.split(":")
        if len(parts) != 3:
            return
        _, event_id, choice = parts
        clicker_id = getattr(event.source, "user_id", None)
        source_group_id = (getattr(event.source, "group_id", None)
                           or getattr(event.source, "room_id", None))
        _, reply_txt = record_sold_vote(event_id, clicker_id, choice,
                                        source_group_id=source_group_id)
        if reply_txt:
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token,
                                        messages=[TextMessage(text=reply_txt)])
                )
        return

    if not (data.startswith("sale_approve:") or data.startswith("sale_reject:")):
        return

    clicker_id = getattr(event.source, "user_id", None)
    admin_id = get_admin_user_id()
    if not admin_id or clicker_id != admin_id:
        with ApiClient(configuration) as api_client:
            MessagingApi(api_client).reply_message(
                ReplyMessageRequest(
                    reply_token=event.reply_token,
                    messages=[
                        TextMessage(
                            text="⛔ 只有管理員本人可以點「同意」或「不同意」喔！（若尚未綁定，請管理員先私訊機器人傳「綁定管理員」）"
                        )
                    ],
                )
            )
        return

    parts = data.split(":")
    if len(parts) != 3:
        return
    action, code, amount_str = parts
    amount = int(amount_str)

    if action == "sale_approve":
        snapshot = get_item_snapshot(code)
        if snapshot and snapshot["status"] == "已售出":
            reply_txt = f"⚠️ 編號 {code}（{snapshot['name']}）已經登記售出了，沒有重複登記。"
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                )
            return
        found, item_name, today_str, _ = mark_sheet_sold(code, amount)
        if found:
            original_price = snapshot["original_price"] if snapshot else amount
            source_group_id = (getattr(event.source, "group_id", None)
                               or getattr(event.source, "room_id", None))
            _, group_note = notify_sold_to_group(
                code, item_name, original_price, amount,
                source_group_id=source_group_id)
            reply_txt = (f"✅ 管理員已同意！\n編號 {code}（{item_name}）已登記為「已售出」，"
                         f"實際收款 NT${amount:,}（{today_str}）。\n{group_note}")
        else:
            reply_txt = f"找不到編號 {code}，無法登記售出喔！"
    else:
        reply_txt = f"❌ 管理員不同意編號 {code}（NT${amount:,}）的收款登記，請重新確認。"

    with ApiClient(configuration) as api_client:
        MessagingApi(api_client).reply_message(
            ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
        )


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 8000))
    app.run(host="0.0.0.0", port=port)