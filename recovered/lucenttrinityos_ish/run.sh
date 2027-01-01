#!/bin/sh
# iSH-optimized LucentTrinityOS+ run script

# Install dependencies
apk update
apk add python3 py3-pip curl bash

# Install Python packages
pip3 install --no-cache-dir -r backend/requirements.txt

# Start backend
echo "Starting backend (FastAPI)..."
uvicorn backend.app:app --host 0.0.0.0 --port 8000 &

# Wait a few seconds
sleep 3

# Start frontend server
echo "Serving frontend (static HTML)..."
cd frontend
python3 -m http.server 3000
