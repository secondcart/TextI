#!/usr/bin/env python3

"""
Compatibility patch for the hosted Lean4Game frontend.

The current GameServer uses "theorems", while the
deployed frontend may still expect "lemmas".

Remove this script once the frontend supports "theorems".
"""

import json
from pathlib import Path

root = Path(__file__).resolve().parent.parent
gamedata = root / ".lake" / "gamedata"

if not gamedata.is_dir():
    raise SystemExit(f"Game data not found: {gamedata}")

levels = sorted(gamedata.glob("level__*.json"))

if not levels:
    raise SystemExit("No level JSON files found.")

files = [gamedata / "inventory.json", *levels]

patched = 0
skipped = 0

for path in files:
    data = json.loads(path.read_text(encoding="utf-8"))

    if not isinstance(data.get("theorems"), list):
        raise SystemExit(f"Invalid theorems field: {path}")

    if "lemmas" in data:
        if data["lemmas"] != data["theorems"]:
            raise SystemExit(f"Conflicting lemmas field: {path}")

        skipped += 1
        continue

    data["lemmas"] = data["theorems"]

    path.write_text(
        json.dumps(data, ensure_ascii=False) + "\n",
        encoding="utf-8"
    )

    patched += 1
    print(f"Patched: {path.name}")

print()
print(f"Level files:     {len(levels)}")
print(f"Patched files:   {patched}")
print(f"Already patched: {skipped}")
print("Compatibility patch completed.")
