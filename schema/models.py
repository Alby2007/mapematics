"""Pydantic models for the shared Math Atlas graph format."""

from __future__ import annotations

from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, model_validator

Source = Literal["mathlib", "judson"]
NodeKind = Literal[
    "definition",
    "structure",
    "class",
    "instance",
    "theorem",
    "lemma",
    "proposition",
    "corollary",
    "example",
    "term",
    "boundary",
]
Tier = Literal["anchor", "documented", "other"]
Relation = Literal["statement_uses", "proof_uses"]
Provenance = Literal["lean", "xref", "llm"]


class Location(BaseModel):
    """Source location.

    Lean nodes use ``file`` and ``line``. Judson nodes use ``chapter`` and
    ``section``; ``file`` may also be populated for traceability.
    """

    model_config = ConfigDict(extra="forbid")

    file: str | None = None
    line: int | None = Field(default=None, ge=0)
    chapter: str | None = None
    section: str | None = None

    @model_validator(after="self")
    def at_least_one_field(self) -> "Location":
        if self.file is None and self.chapter is None:
            raise ValueError("location must contain at least a file or a chapter")
        return self


class Node(BaseModel):
    model_config = ConfigDict(extra="forbid")

    id: str = Field(min_length=1)
    source: Source
    kind: NodeKind
    name: str = Field(min_length=1)
    statement: str = ""
    location: Location
    tier: Tier | None = None
    flags: list[str] = Field(default_factory=list)

    @model_validator(after="self")
    def tier_matches_source(self) -> "Node":
        if self.source == "mathlib" and self.tier is None:
            raise ValueError("mathlib nodes must have a tier")
        if self.source == "judson" and self.tier is not None:
            raise ValueError("judson nodes must not have a tier")
        return self


class Edge(BaseModel):
    """A directed dependency edge: ``src`` depends on ``dst``."""

    model_config = ConfigDict(extra="forbid")

    src: str = Field(min_length=1)
    dst: str = Field(min_length=1)
    relation: Relation
    provenance: Provenance
    confidence: float = Field(ge=0.0, le=1.0)
    evidence: str | None = Field(default=None, max_length=300)

    @model_validator(after="self")
    def provenance_rules(self) -> "Edge":
        if self.provenance in {"lean", "xref"} and self.confidence != 1.0:
            raise ValueError("lean and xref edges must have confidence 1.0")
        if self.provenance == "llm" and not self.evidence:
            raise ValueError("llm edges must carry evidence")
        return self


class LLMEdgeUse(BaseModel):
    """One dependency returned by the layer-2 extraction prompt."""

    model_config = ConfigDict(extra="forbid")

    id: str = Field(min_length=1)
    confidence: float = Field(ge=0.0, le=1.0)
    evidence: str = Field(min_length=1, max_length=300)


class LLMExtractionResponse(BaseModel):
    """Cached layer-2 response for one theorem-like Judson block."""

    model_config = ConfigDict(extra="forbid")

    block_id: str = Field(min_length=1)
    statement_uses: list[LLMEdgeUse] = Field(default_factory=list)
    proof_uses: list[LLMEdgeUse] = Field(default_factory=list)

    @model_validator(after="self")
    def no_duplicate_ids_within_relation(self) -> "LLMExtractionResponse":
        for relation, uses in (
            ("statement_uses", self.statement_uses),
            ("proof_uses", self.proof_uses),
        ):
            ids = [use.id for use in uses]
            if len(ids) != len(set(ids)):
                raise ValueError(f"duplicate ids in {relation}")
        return self
