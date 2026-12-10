import json
import os
import re
import time
from pathlib import Path

from flask import Flask, abort, request, send_from_directory
from google import genai
from google.genai import types
from google.oauth2.service_account import Credentials
import gspread
from linebot.v3 import WebhookHandler
from linebot.v3.exceptions import InvalidSignatureError
from linebot.v3.messaging import (
    ApiClient,
    Configuration,
    ImageMessage,
    MessagingApi,
    MessagingApiBlob,
    ReplyMessageRequest,
    TextMessage,
)
from linebot.v3.webhooks import ImageMessageContent, MessageEvent, TextMessageContent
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
BASE_URL = os.environ.get("BASE_URL", "").rstrip("/")
PRICING_STRATEGY = os.environ.get("PRICING_STRATEGY", "一般台灣二手市場行情價")

UPLOAD_DIR = Path("storage/originals")
LABELED_DIR = Path("storage/labeled")
UPLOAD_DIR.mkdir(parents=True, exist_ok=True)
LABELED_DIR.mkdir(parents=True, exist_ok=True)

configuration = Configuration(access_token=CHANNEL_ACCESS_TOKEN)
handler = WebhookHandler(CHANNEL_SECRET)
gemini_client = genai.Client(api_key=GEMINI_API_KEY) if GEMINI_API_KEY else None

# 暫存每位使用者待綁定的文字或照片（TTL 5 分鐘）
PENDING_STATE: dict[str, dict] = {}
STATE_TTL_SECONDS = 300


def get_gspread_worksheet():
    """取得 Google 試算表工作表。"""
    creds_raw = os.environ.get("GOOGLE_CREDENTIALS_JSON", "").strip()
    if not creds_raw:
        raise RuntimeError("尚未設定環境變數 GOOGLE_CREDENTIALS_JSON")

    creds_info = json.loads(creds_raw)
    scopes = [
        "https://www.googleapis.com/auth/spreadsheets",
        "https://www.googleapis.com/auth/drive",
    ]
    creds = Credentials.from_service_account_info(creds_info, scopes=scopes)
    gc = gspread.authorize(creds)
    sh = gc.open_by_key(SPREADSHEET_ID)
    return sh.worksheet(SHEET_NAME)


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
        model="gemini-2.5-flash",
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
) -> str:
    """新增或更新 Google 試算表中的商品資料。"""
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
    ]
    ws.insert_row(row_values, index=insert_at, value_input_option="USER_ENTERED")
    return f"已新增至第 {insert_at} 列"


def update_sheet_price(code: str, new_price: int) -> tuple[bool, str]:
    """依商品編號更新最終定價與狀態。"""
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
            return True, item_name
    return False, ""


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


def parse_item_meta(text: str) -> tuple[str, str]:
    """解析 'A01 折疊腳踏車' 格式，回傳 (編號, 品名)。"""
    cleaned = text.strip()
    match = re.match(r"^([A-Za-z0-9_-]{1,12})[\s,，:：]+(.+)$", cleaned)
    if match:
        return match.group(1).upper(), match.group(2).strip()
    auto_code = f"P{int(time.time()) % 10000:04d}"
    return auto_code, cleaned


def parse_price_update(text: str) -> tuple[str, int] | None:
    """解析改價指令，例如 'A01 改 2800' 或 '改價 A01 2800' 或 'A01 2800'。"""
    cleaned = text.strip()
    patterns = [
        r"^(?:改價\s*)?([A-Za-z0-9_-]{1,12})\s*(?:改|調為|定價|=|：|:)?\s*(\d{2,7})$",
        r"^([A-Za-z0-9_-]{1,12})\s+改\s*(\d{2,7})$",
    ]
    for pat in patterns:
        m = re.match(pat, cleaned)
        if m:
            return m.group(1).upper(), int(m.group(2))
    return None


def process_and_reply(reply_token: str, image_path: Path, code: str, item_name: str):
    """估價、壓字標價、寫入試算表並回覆 LINE 訊息。"""
    image_bytes = image_path.read_bytes()
    est = estimate_secondhand_price(image_bytes, code, item_name)

    final_name = est.get("item_name", item_name)
    condition = est.get("condition", "八成新")
    suggested_price = int(est.get("suggested_price", 500))
    price_range = est.get("price_range", "")
    note = est.get("note", "")

    saved_orig = UPLOAD_DIR / f"{code.upper()}.jpg"
    if image_path != saved_orig:
        saved_orig.write_bytes(image_bytes)

    labeled_filename = f"{code.upper()}_{int(time.time())}.jpg"
    labeled_path = LABELED_DIR / labeled_filename
    draw_price_tag(saved_orig, code, suggested_price, labeled_path)

    sheet_msg = upsert_sheet_item(
        code=code,
        item_name=final_name,
        condition=condition,
        suggested_price=suggested_price,
        final_price=suggested_price,
        status="待確認",
        note=note,
    )

    summary_text = (
        f"✅ 已完成估價與標價（{sheet_msg}）\n"
        f"編號：{code.upper()}\n"
        f"品名：{final_name}\n"
        f"成色：{condition}\n"
        f"建議二手價：NT${suggested_price:,}\n"
        f"行情區間：NT${price_range}\n"
        f"備註：{note}\n\n"
        f"💡 想改價請直接回覆：\n「{code.upper()} 改 金額」（例如：{code.upper()} 改 1800）"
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
        line_bot_api = MessagingApi(api_client)
        line_bot_api.reply_message(
            ReplyMessageRequest(reply_token=reply_token, messages=messages)
        )


@app.route("/", methods=["GET"])
def health_check():
    return "LINE 二手估價小助手運行中！", 200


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
    user_id = event.source.user_id
    text = event.message.text.strip()
    now = time.time()

    if text in {"清單", "列表", "統計", "查詢"}:
        summary = get_sheet_summary()
        with ApiClient(configuration) as api_client:
            MessagingApi(api_client).reply_message(
                ReplyMessageRequest(
                    reply_token=event.reply_token,
                    messages=[TextMessage(text=summary)],
                )
            )
        return

    price_cmd = parse_price_update(text)
    if price_cmd:
        code, new_price = price_cmd
        found, item_name = update_sheet_price(code, new_price)
        if not found:
            reply_txt = f"找不到編號 {code}，請確認試算表內是否有這個編號喔！"
            with ApiClient(configuration) as api_client:
                MessagingApi(api_client).reply_message(
                    ReplyMessageRequest(
                        reply_token=event.reply_token,
                        messages=[TextMessage(text=reply_txt)],
                    )
                )
            return

        orig_path = UPLOAD_DIR / f"{code}.jpg"
        messages = []
        if orig_path.exists() and BASE_URL:
            new_filename = f"{code}_{int(now)}.jpg"
            draw_price_tag(orig_path, code, new_price, LABELED_DIR / new_filename)
            img_url = f"{BASE_URL}/images/{new_filename}"
            messages.append(
                ImageMessage(original_content_url=img_url, preview_image_url=img_url)
            )
            reply_txt = f"💰 已更新 {code}（{item_name}）的最終定價為 NT${new_price:,}，並重新產生標價圖！"
        else:
            reply_txt = (
                f"💰 已更新試算表 {code}（{item_name}）為 NT${new_price:,}！\n"
                f"（因免費雲端重啟清除暫存原圖，若要重出標價圖請再傳一次該照片）"
            )
        messages.append(TextMessage(text=reply_txt))

        with ApiClient(configuration) as api_client:
            MessagingApi(api_client).reply_message(
                ReplyMessageRequest(reply_token=event.reply_token, messages=messages)
            )
        return

    state = PENDING_STATE.get(user_id)
    if state and state.get("mode") == "wait_meta" and (now - state["ts"] < STATE_TTL_SECONDS):
        code, item_name = parse_item_meta(text)
        img_path = Path(state["image_path"])
        PENDING_STATE.pop(user_id, None)
        if img_path.exists():
            process_and_reply(event.reply_token, img_path, code, item_name)
            return

    code, item_name = parse_item_meta(text)
    PENDING_STATE[user_id] = {
        "mode": "wait_image",
        "code": code,
        "name": item_name,
        "ts": now,
    }
    with ApiClient(configuration) as api_client:
        MessagingApi(api_client).reply_message(
            ReplyMessageRequest(
                reply_token=event.reply_token,
                messages=[
                    TextMessage(
                        text=f"收到！編號：{code}｜品名：{item_name}\n請接著傳送商品照片給我 📸"
                    )
                ],
            )
        )


@handler.add(MessageEvent, message=ImageMessageContent)
def handle_image(event: MessageEvent):
    user_id = event.source.user_id
    now = time.time()

    with ApiClient(configuration) as api_client:
        blob_api = MessagingApiBlob(api_client)
        image_bytes = blob_api.get_message_content(event.message.id)

    temp_path = UPLOAD_DIR / f"tmp_{user_id}_{int(now)}.jpg"
    temp_path.write_bytes(image_bytes)

    state = PENDING_STATE.get(user_id)
    if state and state.get("mode") == "wait_image" and (now - state["ts"] < STATE_TTL_SECONDS):
        code = state["code"]
        item_name = state["name"]
        PENDING_STATE.pop(user_id, None)
        process_and_reply(event.reply_token, temp_path, code, item_name)
        return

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
                        text="收到照片了！請回覆「編號 品名」（例如：A01 折疊腳踏車），我馬上幫你估價與標價。"
                    )
                ],
            )
        )


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 8000))
    app.run(host="0.0.0.0", port=port)
