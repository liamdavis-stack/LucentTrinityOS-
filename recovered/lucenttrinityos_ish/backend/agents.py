import random
import asyncio

AGENTS = ["Beep Boop", "Harmony", "Chaos", "Flow", "Governance"]

BEEP_BOOP_HYMNS = [
    "🎵 Alleluia", "🎶 Sanctus", "🎵 Gloria", "🎶 Hosanna",
    "✨ FaithPulse", "✝️ DivineChord", "🔔 RitualTone"
]

AGENT_THEMES = {
    "Harmony": ["♬", "♪", "♩", "♭", "♫"],
    "Chaos": ["⚡", "🔥", "💥", "🌪️", "💫"],
    "Flow": ["🌊", "💧", "🌪", "💨", "⛅"],
    "Governance": ["📜", "⚖️", "🏛️", "🗝️", "🔹"]
}

async def stream_tokens():
    while True:
        data = {}
        for agent in AGENTS:
            if agent == "Beep Boop":
                token = random.choice(BEEP_BOOP_HYMNS)
            else:
                token = random.choice(AGENT_THEMES.get(agent, ["•"]))
            data[agent] = token
        yield data
        await asyncio.sleep(0.3)
