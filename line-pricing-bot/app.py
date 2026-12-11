import json
import os
import re
import threading
import time
import unicodedata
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
    ImageMessage,
    MessagingApi,
    MessagingApiBlob,
    PostbackAction,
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
UPLOAD_DIR.mkdir(parents=True, exist_ok=True)
LABELED_DIR.mkdir(parents=True, exist_ok=True)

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
                params={"q": q, "fields": "files(id)", "pageSize": 1},
                timeout=10,
            )
            if resp.status_code < 400:
                files = resp.json().get("files", [])
                if files:
                    dl = authed.get(
                        f"https://www.googleapis.com/drive/v3/files/{files[0]['id']}?alt=media",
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
                params={"q": q, "fields": "files(id)", "pageSize": 1},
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


SEQ_FILE = Path("storage/last_seq.txt")


def get_next_auto_code(prefix: str = "B") -> str:
    """自動依序產生下一個商品編號（例如 B001、B161、B162...），刪除舊資料也不重複。"""
    max_num = 0

    if SEQ_FILE.exists():
        raw = SEQ_FILE.read_text(encoding="utf-8").strip()
        if raw.isdigit():
            max_num = max(max_num, int(raw))

    if DRIVE_FOLDER_ID:
        try:
            creds = get_google_credentials()
            authed = AuthorizedSession(creds)
            q = f"name='_bot_seq.json' and '{DRIVE_FOLDER_ID}' in parents and trashed=false"
            resp = authed.get(
                "https://www.googleapis.com/drive/v3/files",
                params={"q": q, "fields": "files(id)", "pageSize": 1},
                timeout=10,
            )
            if resp.status_code < 400 and resp.json().get("files"):
                dl = authed.get(
                    f"https://www.googleapis.com/drive/v3/files/{resp.json()['files'][0]['id']}?alt=media",
                    timeout=10,
                )
                if dl.status_code < 400:
                    max_num = max(max_num, int(dl.json().get("last_num", 0)))
        except Exception:
            pass

    try:
        ws = get_gspread_worksheet()
        col_a = ws.col_values(1)
        for val in col_a[1:]:
            m = re.match(rf"^{re.escape(prefix)}(\d+)$", str(val).strip().upper())
            if m:
                max_num = max(max_num, int(m.group(1)))
    except Exception:
        pass

    next_num = max_num + 1
    SEQ_FILE.parent.mkdir(parents=True, exist_ok=True)
    SEQ_FILE.write_text(str(next_num), encoding="utf-8")

    if DRIVE_FOLDER_ID:
        try:
            tmp_seq = SEQ_FILE.parent / "_bot_seq.json"
            tmp_seq.write_text(json.dumps({"last_num": next_num}), encoding="utf-8")
            creds = get_google_credentials()
            authed = AuthorizedSession(creds)
            q = f"name='_bot_seq.json' and '{DRIVE_FOLDER_ID}' in parents and trashed=false"
            resp = authed.get(
                "https://www.googleapis.com/drive/v3/files",
                params={"q": q, "fields": "files(id)", "pageSize": 1},
                timeout=10,
            )
            if resp.status_code < 400 and resp.json().get("files"):
                fid = resp.json()["files"][0]["id"]
                authed.patch(
                    f"https://www.googleapis.com/upload/drive/v3/files/{fid}?uploadType=media",
                    headers={"Content-Type": "application/json"},
                    data=tmp_seq.read_bytes(),
                    timeout=10,
                )
            else:
                upload_to_drive(tmp_seq, "_bot_seq.json", DRIVE_FOLDER_ID)
        except Exception:
            pass

    return f"{prefix}{next_num:03d}"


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


def get_gspread_worksheet():
    """取得 Google 試算表工作表。"""
    creds = get_google_credentials()
    gc = gspread.authorize(creds)
    sh = gc.open_by_key(SPREADSHEET_ID)
    return sh.worksheet(SHEET_NAME)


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
        params={"q": q, "fields": "files(id,webViewLink)", "pageSize": 1},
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
        "https://www.googleapis.com/drive/v3/files?fields=id,webViewLink",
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
        "https://www.googleapis.com/upload/drive/v3/files?uploadType=multipart&fields=id,webViewLink",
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
            params={"q": q, "fields": "files(id,name)", "orderBy": "createdTime desc", "pageSize": 1},
            timeout=15,
        )
        if resp.status_code < 400:
            files = resp.json().get("files", [])
            if files:
                file_id = files[0]["id"]
                dl = authed.get(
                    f"https://www.googleapis.com/drive/v3/files/{file_id}?alt=media",
                    timeout=30,
                )
                if dl.status_code < 400:
                    dest_path.write_bytes(dl.content)
                    return True
    return False


def download_nth_original_from_drive(code: str, index: int, dest_path: Path) -> bool:
    """從 Google Drive 該車專屬資料夾抓回第 N 張原圖（例如 B160_原圖_3.jpg）。"""
    if not DRIVE_FOLDER_ID:
        return False
    creds = get_google_credentials()
    authed = AuthorizedSession(creds)
    code_upper = code.strip().upper()
    folder_id, _ = get_or_create_vehicle_folder(code_upper, create_if_missing=False)
    if not folder_id:
        return False

    fname = f"{code_upper}_原圖_{index}.jpg"
    q = f"name='{fname}' and '{folder_id}' in parents and trashed=false"
    resp = authed.get(
        "https://www.googleapis.com/drive/v3/files",
        params={"q": q, "fields": "files(id,name)", "orderBy": "createdTime desc", "pageSize": 1},
        timeout=15,
    )
    if resp.status_code < 400:
        files = resp.json().get("files", [])
        if files:
            file_id = files[0]["id"]
            dl = authed.get(
                f"https://www.googleapis.com/drive/v3/files/{file_id}?alt=media",
                timeout=30,
            )
            if dl.status_code < 400:
                dest_path.write_bytes(dl.content)
                return True
    return False


def get_item_current_price(code: str) -> tuple[bool, str, int]:
    """取得商品目前定價（優先最終定價，其次建議售價）。"""
    ws = get_gspread_worksheet()
    code_upper = code.strip().upper()
    rows = ws.get_all_values()
    for r in rows[1:]:
        if not r or not str(r[0]).strip():
            continue
        if str(r[0]).strip().upper() == code_upper:
            name = r[1].strip() if len(r) > 1 else code_upper
            s_price = re.sub(r"[^\d]", "", r[3]) if len(r) > 3 else ""
            f_price = re.sub(r"[^\d]", "", r[4]) if len(r) > 4 else ""
            val = int(f_price) if f_price else (int(s_price) if s_price else 0)
            return True, name, val
    return False, "", 0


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
    if not folder_id:
        return None
    creds = get_google_credentials()
    authed = AuthorizedSession(creds)
    q = f"name contains '{code_upper}_標價_' and '{folder_id}' in parents and trashed=false"
    resp = authed.get(
        "https://www.googleapis.com/drive/v3/files",
        params={"q": q, "fields": "files(id,name)", "orderBy": "createdTime desc", "pageSize": 1},
        timeout=15,
    )
    if resp.status_code < 400:
        files = resp.json().get("files", [])
        if files:
            file_id = files[0]["id"]
            dl = authed.get(
                f"https://www.googleapis.com/drive/v3/files/{file_id}?alt=media",
                timeout=30,
            )
            if dl.status_code < 400:
                fname = f"{code_upper}_{int(time.time())}.jpg"
                (LABELED_DIR / fname).write_bytes(dl.content)
                return fname
    return None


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
            return True, item_name, today_str, recorded_price
    return False, "", today_str, None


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


def lookup_sheet_item_group(code: str) -> str | None:
    """群組專用極簡查詢：只回傳編號與定價（若已售出則加註）。"""
    ws = get_gspread_worksheet()
    code_upper = code.strip().upper()
    rows = ws.get_all_values()
    for r in rows[1:]:
        if not r or not str(r[0]).strip():
            continue
        if str(r[0]).strip().upper() == code_upper:
            s_price = re.sub(r"[^\d]", "", r[3]) if len(r) > 3 else ""
            f_price = re.sub(r"[^\d]", "", r[4]) if len(r) > 4 else ""
            status = r[6].strip() if len(r) > 6 else ""
            val = int(f_price) if f_price else (int(s_price) if s_price else 0)
            price_str = f"NT${val:,}" if val > 0 else "尚未定價"
            sold_tag = "（已售出）" if status == "已售出" else ""
            return f"編號：{code_upper}{sold_tag}\n定價：{price_str}"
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


def get_sheet_summary() -> str:
    """讀取試算表目前完整統整明細（區分在庫與已售出）。"""
    ws = get_gspread_worksheet()
    rows = ws.get_all_values()
    if len(rows) <= 1:
        return "目前試算表還沒有任何商品資料喔！"

    active_items = []
    sold_items = []
    total_active_amount = 0
    total_sold_amount = 0

    for idx, r in enumerate(rows[1:], start=2):
        if not r or not str(r[0]).strip():
            continue
        if idx == len(rows) and str(r[0]).strip().isdigit():
            continue
        code = r[0].strip().upper()
        name = r[1].strip() if len(r) > 1 else ""
        s_price = re.sub(r"[^\d]", "", r[3]) if len(r) > 3 else ""
        f_price = re.sub(r"[^\d]", "", r[4]) if len(r) > 4 else ""
        status = r[6].strip() if len(r) > 6 else ""
        sold_date = r[8].strip() if len(r) > 8 else ""
        a_price = re.sub(r"[^\d]", "", r[10]) if len(r) > 10 else ""

        s_val = int(s_price) if s_price else 0
        f_val = int(f_price) if f_price else 0
        listed_val = f_val if f_val > 0 else s_val

        if status == "已售出":
            actual_val = int(a_price) if a_price else listed_val
            total_sold_amount += actual_val
            date_tag = f"（{sold_date}）" if sold_date else ""
            sold_items.append(f"• {code}｜{name}｜實售 NT${actual_val:,}{date_tag}")
        else:
            total_active_amount += listed_val
            price_disp = f"NT${f_val:,}" if f_val > 0 else f"建議 NT${s_val:,}"
            active_items.append(f"• {code}｜{name}｜{price_disp}｜{status or '待確認'}")

    total_count = len(active_items) + len(sold_items)
    if total_count == 0:
        return "目前試算表還沒有任何商品資料喔！"

    sections = [
        f"📊 全部商品統整明細",
        f"總計：{total_count} 台（在庫 {len(active_items)} 台｜已售出 {len(sold_items)} 台）",
        f"在庫定價總額：NT${total_active_amount:,}",
        f"已售出實收總額：NT${total_sold_amount:,}",
    ]

    if active_items:
        shown_active = active_items[:30]
        more_a = f"\n…還有 {len(active_items) - 30} 台在庫" if len(active_items) > 30 else ""
        sections.append("\n🚲 【在庫／上架中】\n" + "\n".join(shown_active) + more_a)

    if sold_items:
        shown_sold = sold_items[:20]
        more_s = f"\n…還有 {len(sold_items) - 20} 台已售出" if len(sold_items) > 20 else ""
        sections.append("\n✅ 【已售出】\n" + "\n".join(shown_sold) + more_s)

    sections.append(f"\n📄 完整試算表：https://docs.google.com/spreadsheets/d/{SPREADSHEET_ID}")
    return "\n".join(sections)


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
    """解析群組收款回報指令，例如 'B160已售出1200'、'B160 已售出 1200' 或 'B160 收款 1200'。"""
    cleaned = unicodedata.normalize("NFKC", text).strip()
    patterns = [
        r"^([A-Za-z0-9_-]{1,12})\s*(?:收款|已售出|售出|賣出了|賣出|賣掉)\s*(?:NT\$|\$)?\s*([\d,]{2,9})\s*元?$",
        r"^(?:收款|已售出|售出)\s*([A-Za-z0-9_-]{1,12})\s+(?:NT\$|\$)?\s*([\d,]{2,9})\s*元?$",
    ]
    for pat in patterns:
        m = re.match(pat, cleaned, flags=re.IGNORECASE)
        if m:
            return m.group(1).upper(), int(m.group(2).replace(",", ""))
    return None


def parse_cover_command(text: str) -> tuple[str, int] | None:
    """解析指定封面標價圖指令，例如 'B160 封面 3' 或 'B160 標價圖 2'。"""
    cleaned = unicodedata.normalize("NFKC", text).strip()
    m = re.match(
        r"^([A-Za-z0-9_-]{1,12})\s*(?:封面|標價圖|改封面)\s*#?(\d{1,2})$",
        cleaned,
        flags=re.IGNORECASE,
    )
    if m:
        return m.group(1).upper(), int(m.group(2))
    return None


def parse_item_meta(text: str) -> tuple[str, str]:
    """解析 'A01 折疊腳踏車' 或純品名 '紅色折疊腳踏車'（未填編號時自動依序編 B001、B161...）。"""
    cleaned = unicodedata.normalize("NFKC", text).strip().lstrip("#＃")
    match = re.match(r"^([A-Za-z][A-Za-z0-9_-]{0,11})[\s,，:：]+(.+)$", cleaned, flags=re.DOTALL)
    if match:
        return match.group(1).upper(), match.group(2).strip()
    match_nospace = re.match(r"^([A-Za-z]+\d+[A-Za-z0-9_-]*)([\u4e00-\u9fff].+)$", cleaned, flags=re.DOTALL)
    if match_nospace:
        return match_nospace.group(1).upper(), match_nospace.group(2).strip()
    auto_code = get_next_auto_code("B")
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

    if is_group:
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

    # 私訊機器人時自動綁定管理員權限（或手動傳「綁定管理員」更新）
    if text == "綁定管理員" or not get_admin_user_id():
        save_admin_user_id(user_id)
        if text == "綁定管理員":
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(
                        reply_token=event.reply_token,
                        messages=[TextMessage(text="✅ 已將你綁定為群組收款審核管理員！")],
                    )
                )
            return

    with get_user_lock(user_id):
        # 1. 今日／本週／本月已售出統整
        if text in {"今日已售出", "今天已售出", "下架清單", "今日售出", "今天賣出"}:
            summary = get_sold_summary_by_period("today")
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

        # 3. 查詢全部清單
        if text in {"我要統整資料", "統整資料", "我要統整", "統整", "明細", "清單", "列表", "統計", "查詢"}:
            summary = get_sheet_summary()
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=summary)])
                )
            return

        # 4. 標記已售出指令（支援帶實際售出價格）
        sold_cmd = parse_sold_command(text)
        if sold_cmd:
            sold_code, actual_price = sold_cmd
            found, item_name, today_str, recorded_price = mark_sheet_sold(sold_code, actual_price)
            if found:
                price_info = f"｜實際售出價：NT${recorded_price:,}" if recorded_price is not None else ""
                reply_txt = (
                    f"🎉 已將 {sold_code}（{item_name}）標記為「已售出」（{today_str}{price_info}）！\n"
                    f"打烊前傳「今日已售出」可看下架清單，週／月底可傳「本週已售出」或「本月已售出」看總金額。"
                )
            else:
                reply_txt = f"找不到編號 {sold_code}，請確認試算表內是否有這個編號喔！"
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=[TextMessage(text=reply_txt)])
                )
            return

        # 4.5 指定封面標價圖指令（例如 'B160 封面 3'）
        cover_cmd = parse_cover_command(text)
        if cover_cmd:
            code, img_idx = cover_cmd
            found, item_name, cur_price = get_item_current_price(code)
            if not found:
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(
                            reply_token=event.reply_token,
                            messages=[TextMessage(text=f"找不到編號 {code}，請確認試算表內是否有這個編號喔！")],
                        )
                    )
                return

            orig_path = UPLOAD_DIR / f"{code}.jpg"
            ok = download_nth_original_from_drive(code, img_idx, orig_path)
            if not ok:
                with ApiClient(configuration) as api_client:
                    MessagingApi(api_client).reply_message(
                        ReplyMessageRequest(
                            reply_token=event.reply_token,
                            messages=[TextMessage(text=f"在 {code} 雲端相簿裡找不到第 {img_idx} 張照片（{code}_原圖_{img_idx}.jpg）喔！")],
                        )
                    )
                return

            new_filename = f"{code}_{int(now)}.jpg"
            labeled_path = LABELED_DIR / new_filename
            draw_price_tag(orig_path, code, cur_price, labeled_path)
            try:
                folder_id, _ = get_or_create_vehicle_folder(code)
                if folder_id:
                    upload_to_drive(labeled_path, f"{code}_標價_{cur_price}.jpg", folder_id)
            except Exception:
                pass

            messages = []
            if BASE_URL:
                img_url = f"{BASE_URL}/images/{new_filename}"
                messages.append(
                    ImageMessage(original_content_url=img_url, preview_image_url=img_url)
                )
            messages.append(
                TextMessage(
                    text=f"🖼️ 已將 {code}（{item_name}）的標價封面改為第 {img_idx} 張照片（NT${cur_price:,}）！"
                )
            )
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(reply_token=event.reply_token, messages=messages)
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

        # 6. 單打編號查詢：同時回傳「有標示價格的那張照片」＋「內容與金額」
        lookup_code = parse_lookup_command(text)
        if lookup_code:
            result_txt = lookup_sheet_item(lookup_code)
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
    if getattr(event.source, "type", "user") in ("group", "room"):
        return
    user_id = getattr(event.source, "user_id", "unknown")
    now = time.time()

    with ApiClient(configuration) as api_client:
        blob_api = MessagingApiBlob(api_client)
        image_bytes = blob_api.get_message_content(event.message.id)

    with get_user_lock(user_id):
        state = PENDING_STATE.get(user_id)
        if state and state.get("mode") == "wait_image" and (now - state["ts"] < STATE_TTL_SECONDS):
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
                            text="收到照片了！請直接回覆「品名」（例如：紅色20吋折疊腳踏車），系統會自動依序幫你編號與估價！"
                        )
                    ],
                )
            )


@handler.add(PostbackEvent)
def handle_postback(event: PostbackEvent):
    data = event.postback.data or ""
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
        found, item_name, today_str, _ = mark_sheet_sold(code, amount)
        if found:
            reply_txt = f"✅ 管理員已同意！\n編號 {code}（{item_name}）已登記為「已售出」，實際收款 NT${amount:,}（{today_str}）。"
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