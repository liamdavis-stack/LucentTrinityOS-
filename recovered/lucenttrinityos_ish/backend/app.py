from fastapi import FastAPI, WebSocket
from fastapi.middleware.cors import CORSMiddleware
import os
import asyncio
from backend.agents import stream_tokens

app = FastAPI()
app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_methods=["*"],
    allow_headers=["*"]
)

SECRET_KEY = os.getenv("JWT_SECRET_KEY", "supersecretkey123")

@app.websocket("/ws/simulate")
async def ws_simulate(ws: WebSocket):
    await ws.accept()
    try:
        async for tokens in stream_tokens():
            await ws.send_json(tokens)
    except Exception:
        await ws.close()
