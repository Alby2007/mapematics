"""Pydantic models for the shared Math Atlas graph format."""

from __future__ import annotations

from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, model_validator

Source = Literal["mathlib", "judson", "ernst"]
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

    @model_validator(mode="after")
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

    @model_validator(mode="after")
    def tier_matches_source(self) -> "Node":
        if self.source == "mathlib" and self.tier is None:
            raise ValueError("mathlib nodes must have a tier")
        if self.source in ("judson", "ernst") and self.tier is not None:
            raise ValueError("judson/ernst nodes must not have a tier")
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
    # Brief 4: whether this edge crosses a discipline boundary (ring -> group
    # in Judson; either direction in mathlib). Optional so Brief 1-3 edges validate.
    cross_discipline: bool | None = None

    @model_validator(mode="after")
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

    @model_validator(mode="after")
    def no_duplicate_ids_within_relation(self) -> "LLMExtractionResponse":
        for relation, uses in (
            ("statement_uses", self.statement_uses),
            ("proof_uses", self.proof_uses),
        ):
            ids = [use.id for use in uses]
            if len(ids) != len(set(ids)):
                raise ValueError(f"duplicate ids in {relation}")
        return self


ConceptKind = Literal["concept", "result"]
RealizationRole = Literal["defines", "characterizes", "twin", "mention"]
AlignmentLabel = Literal["exact", "more_general", "more_specific", "reformulated", "partial", "none"]
# "verified" is the legacy Brief-3 value; v3.1 splits it into full/partial.
LeanVerified = Literal["verified", "verified_full", "verified_partial", "failed", "not_formalised", "not_applicable"]


class ClaimCoverage(BaseModel):
    """One claim inside a (possibly bundled) Judson statement and which Lean
    check part, if any, verifies it."""

    model_config = ConfigDict(extra="forbid")

    text: str = Field(min_length=1)
    part: str | None = None  # lean check part id ("1", "2", ...) or None if unformalised


class CoverageNote(BaseModel):
    """The full coverage decomposition of one formalised result concept:
    every separate claim in the Judson statement and its Lean coverage."""

    model_config = ConfigDict(extra="forbid")

    judson_concept_id: str = Field(min_length=1)
    claims: list[ClaimCoverage] = Field(min_length=1)


class Realization(BaseModel):
    """One graph node realizing a concept."""

    model_config = ConfigDict(extra="forbid")

    source: Source
    node_id: str = Field(min_length=1)
    role: RealizationRole
    seed: bool = False


class ConceptNode(BaseModel):
    """A mathematical concept or result, spanning both source graphs."""

    model_config = ConfigDict(extra="forbid")

    id: str = Field(min_length=1)
    name: str = Field(min_length=1)
    description: str = ""
    aliases: list[str] = Field(default_factory=list)
    kind: ConceptKind
    realizations: list[Realization] = Field(default_factory=list)

    @model_validator(mode="after")
    def unique_realization_nodes(self) -> "ConceptNode":
        keys = [(r.source, r.node_id) for r in self.realizations]
        if len(keys) != len(set(keys)):
            raise ValueError("duplicate realization node in concept")
        return self


class AlignmentRecord(BaseModel):
    """The alignment judgement for one Judson concept."""

    model_config = ConfigDict(extra="forbid")

    judson_concept_id: str = Field(min_length=1)
    label: AlignmentLabel
    confidence: float = Field(ge=0.0, le=1.0)
    justification: str = Field(min_length=1, max_length=400)
    mathlib_realizations: list[Realization] = Field(default_factory=list)
    # v3 fields (defaulted so Brief-2 records still validate)
    typeclass_general: bool = False
    lean_verified: LeanVerified | None = None

    @model_validator(mode="after")
    def none_means_no_realizations(self) -> "AlignmentRecord":
        if self.label == "none" and self.mathlib_realizations:
            raise ValueError("label none must not carry mathlib realizations")
        if self.label != "none" and not self.mathlib_realizations:
            raise ValueError("non-none labels require at least one mathlib realization")
        for realization in self.mathlib_realizations:
            if realization.source != "mathlib":
                raise ValueError("alignment realizations must be mathlib nodes")
        return self


class EdgeChange(BaseModel):
    """One re-pointed edge in edges.v2.jsonl."""

    model_config = ConfigDict(extra="forbid")

    src: str = Field(min_length=1)
    old_dst: str = Field(min_length=1)
    new_dst: str = Field(min_length=1)
    relation: Relation
    provenance: Provenance
    reason: str = Field(min_length=1, max_length=400)


class JudsonMerge(BaseModel):
    """One merge of Judson nodes into a shared concept."""

    model_config = ConfigDict(extra="forbid")

    concept_id: str = Field(min_length=1)
    defines: str = Field(min_length=1)
    merged_node: str = Field(min_length=1)
    role: RealizationRole
    reason: str = Field(min_length=1, max_length=400)


class NoneEvidence(BaseModel):
    """Search record backing a 'none' alignment (v3)."""

    model_config = ConfigDict(extra="forbid")

    judson_concept_id: str = Field(min_length=1)
    queries: list[str] = Field(min_length=1)
    candidates: list[dict] = Field(default_factory=list)
    note: str = ""
