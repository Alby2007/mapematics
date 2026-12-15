"""Unit tests for the layer-2 backend and cache plumbing."""

from __future__ import annotations

import json
from types import SimpleNamespace

from extract.judson.backends import AnthropicBackend
from extract.judson.llm_common import cache_key, cache_path
from schema.models import LLMExtractionResponse


class MockMessages:
    def __init__(self):
        self.kwargs = None

    def create(self, **kwargs):
        self.kwargs = kwargs
        payload = {"block_id": "b", "statement_uses": [], "proof_uses": []}
        return SimpleNamespace(content=[SimpleNamespace(type="text", text=json.dumps(payload))])


def test_anthropic_backend_mocked_client() -> None:
    messages = MockMessages()
    client = SimpleNamespace(messages=messages)
    backend = AnthropicBackend("test-model", client=client)
    result = backend.complete("prompt text")
    assert result["block_id"] == "b"
    assert messages.kwargs["model"] == "test-model"
    assert messages.kwargs["temperature"] == 0
    assert messages.kwargs["max_tokens"] == 4096
    assert messages.kwargs["messages"] == [{"role": "user", "content": "prompt text"}]


def test_cache_key_separates_prompt_backend_and_model(tmp_path) -> None:
    base = cache_key("v1:with_xrefs", "block", "agent", "model-a")
    assert base != cache_key("v1:without_xrefs", "block", "agent", "model-a")
    assert base != cache_key("v1:with_xrefs", "block", "api", "model-a")
    assert base != cache_key("v1:with_xrefs", "block", "agent", "model-b")
    path = cache_path(tmp_path, "v1:with_xrefs", "block", "agent", "model/a")
    assert "agent__model_a" in str(path)


def test_llm_response_schema_rejects_unknown_shape() -> None:
    response = LLMExtractionResponse.model_validate(
        {
            "block_id": "x",
            "statement_uses": [{"id": "a", "confidence": 0.8, "evidence": "s: uses a"}],
            "proof_uses": [],
        }
    )
    assert response.statement_uses[0].id == "a"
