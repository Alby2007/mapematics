"""Pluggable backends for layer-2 extraction.

The `agent` backend is intentionally cache-only: a coding agent fills the cache
out of band, and the pipeline reads those responses deterministically. The
`api` backend is for a later independent Anthropic run.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Any, Protocol


class CompletionBackend(Protocol):
    name: str
    model: str

    def complete(self, prompt: str) -> dict[str, Any]:
        """Return a JSON-decoded completion for one rendered prompt."""


class AgentBackend:
    name = "agent"

    def __init__(self, model: str) -> None:
        self.model = model

    def complete(self, prompt: str) -> dict[str, Any]:  # pragma: no cover - defensive by design
        raise RuntimeError("the agent backend does not generate responses at pipeline runtime; fill the cache first")


class AnthropicBackend:
    name = "api"

    def __init__(self, model: str, client: Any | None = None) -> None:
        self.model = model
        if client is None:
            from anthropic import Anthropic

            client = Anthropic()
        self.client = client

    def complete(self, prompt: str) -> dict[str, Any]:
        response = self.client.messages.create(
            model=self.model,
            max_tokens=4096,
            temperature=0,
            messages=[{"role": "user", "content": prompt}],
        )
        text = "".join(
            block.text for block in response.content if getattr(block, "type", None) == "text"
        )
        return json.loads(text)


def load_dotenv(path: Path = Path(".env")) -> None:
    """Load simple KEY=VALUE lines without overriding existing environment variables."""

    if not path.exists():
        return
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = line.split("=", 1)
        key = key.strip()
        value = value.strip().strip('"').strip("'")
        os.environ.setdefault(key, value)


def backend_from_name(name: str, model: str | None) -> CompletionBackend:
    load_dotenv()
    if name == "agent":
        return AgentBackend(model or os.environ.get("MATHATLAS_AGENT_MODEL", "SWE-2.1-Max"))
    if name == "api":
        api_model = model or os.environ.get("MATHATLAS_ANTHROPIC_MODEL")
        if not api_model:
            raise ValueError("the api backend requires MATHATLAS_ANTHROPIC_MODEL or --model")
        return AnthropicBackend(api_model)
    raise ValueError(f"unknown backend {name!r}")
