"""Shared helpers for the alignment cache."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

PROMPT_VERSION = "judson_alignment_v1"
CACHE_ROOT = Path("cache/alignment")


def cache_path(concept_id: str, model: str, root: Path = CACHE_ROOT) -> Path:
    digest = hashlib.sha256(f"{PROMPT_VERSION}|{concept_id}|{model}".encode("utf-8")).hexdigest()[:32]
    return root / f"agent__{model}" / f"{digest}.json"


def write_response(concept_id: str, model: str, response: dict, root: Path = CACHE_ROOT) -> Path:
    path = cache_path(concept_id, model, root)
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "prompt_version": PROMPT_VERSION,
        "concept_id": concept_id,
        "model": model,
        "response": response,
    }
    path.write_text(json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=1) + "\n", encoding="utf-8", newline="\n")
    return path


def read_response(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))
