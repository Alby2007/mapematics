"""Shared utilities for Judson layer-2 dependency extraction."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any, Literal

from schema.models import LLMExtractionResponse

InputVariant = Literal["with_xrefs", "without_xrefs"]
PROMPT_FILE = Path("extract/prompts/judson_dependency_v1.md")


def load_records(data_dir: Path = Path("data/judson")) -> list[dict[str, Any]]:
    payload = json.loads((data_dir / "parsed_blocks.json").read_text(encoding="utf-8"))
    return sorted(payload["records"], key=lambda row: row["order"])


def truncate(text: str, length: int = 170) -> str:
    text = re.sub(r"\s+", " ", text).strip()
    if len(text) <= length:
        return text
    return text[: length - 1].rstrip() + "…"


def candidate_summary(record: dict[str, Any]) -> str:
    if record["kind"] == "term":
        return truncate(f"term: {record['name']} — {record['statement']}")
    return truncate(record["statement"] or record["name"])


def candidates_for(records: list[dict[str, Any]], target: dict[str, Any]) -> list[dict[str, Any]]:
    return [record for record in records if record["order"] < target["order"]]


def render_candidates(candidates: list[dict[str, Any]]) -> str:
    return "\n".join(
        f"- `{record['id']}` | {record['kind']} | {record['name']} | {candidate_summary(record)}"
        for record in candidates
    )


def render_prompt(
    template: str,
    target: dict[str, Any],
    candidates: list[dict[str, Any]],
    input_variant: InputVariant,
) -> str:
    text = target["input"][input_variant]
    replacements = {
        "{{BLOCK_ID}}": target["id"],
        "{{BLOCK_KIND}}": target["kind"],
        "{{CHAPTER}}": target["chapter"],
        "{{SECTION}}": target["section"],
        "{{STATEMENT}}": text["statement"] or "(empty)",
        "{{PROOF}}": text["proof"] or "(no proof provided)",
        "{{CANDIDATES}}": render_candidates(candidates) or "(no candidates)",
    }
    rendered = template
    for placeholder, value in replacements.items():
        rendered = rendered.replace(placeholder, value)
    return rendered


def prompt_version(prompt_path: Path, input_variant: InputVariant) -> str:
    # The xref input variant is part of the effective prompt/input version.
    return f"{prompt_path.stem}:{input_variant}"


def safe_model_name(model: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", model)


def cache_key(prompt_version_value: str, block_id: str, backend: str, model: str) -> str:
    material = "\x1f".join([prompt_version_value, block_id, backend, model])
    return hashlib.sha256(material.encode("utf-8")).hexdigest()


def cache_path(
    cache_dir: Path,
    prompt_version_value: str,
    block_id: str,
    backend: str,
    model: str,
) -> Path:
    key = cache_key(prompt_version_value, block_id, backend, model)
    return cache_dir / "judson" / f"{backend}__{safe_model_name(model)}" / f"{key}.json"


def load_response(path: Path) -> LLMExtractionResponse:
    return LLMExtractionResponse.model_validate_json(path.read_text(encoding="utf-8"))


def validate_response_ids(response: LLMExtractionResponse, candidates: list[dict[str, Any]], target_id: str) -> None:
    if response.block_id != target_id:
        raise ValueError(f"response block_id {response.block_id!r} does not match target {target_id!r}")
    candidate_ids = {record["id"] for record in candidates}
    for relation, uses in [("statement_uses", response.statement_uses), ("proof_uses", response.proof_uses)]:
        for use in uses:
            if use.id not in candidate_ids:
                raise ValueError(
                    f"{target_id}: {relation} uses id {use.id!r}, which is not an earlier candidate"
                )


def write_response(path: Path, response: LLMExtractionResponse) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(
        json.dumps(response.model_dump(mode="json"), ensure_ascii=False, sort_keys=True, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    temporary.replace(path)
