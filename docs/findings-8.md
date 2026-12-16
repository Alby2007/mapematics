# Math Atlas — Brief 8 findings: Discovery, second attempt

Brief 8 reruns the discovery experiment with the defects Brief 7's review
exposed fixed by construction: a hand-written dictionary with explicit
mathlib-level translation maps, tier-segregated evidence rules, agent-written
semantic translations instead of token substitution, well-formedness and
circularity gates **before** the freeze, and retrodiction measured on **all**
candidates rather than only those that survived filtering.

Process artifacts:
- Freeze 1 (dictionary): commit `f81a146`, sha256 of dictionary.jsonl
  `12add2c690d4ce9c408e89e5100ce8804e219dd095ee8ab215c11f5651396981`
- Freeze 2 (candidates): commit `c4b1fe7`, sha256 candidates `aaf30e40dc17…`,
  top `916705794225…`, baseline `235ee9dc49b1…`
- Repo published at <https://github.com/Alby2007/mapematics> (Part 0), tags
  pushed at Part F: `group-theory-v3.1`, plus the brief-8 freeze tags (see
  the final section for the pushed hashes).

## Part 0 — publication

The pre-push history rewrite (authorized because nothing had been pushed)
removed three regenerable blobs over 100 MB from history; the data lives in
the private HF dataset `cybercatcatcher/mapematics-data` (revision
`163532a3c0d6134879c90cb2d310094bec4a985e`), manifest in `data/MANIFEST.md`.
Repo MIT-licensed with Judson (GFDL) and Ernst (CC BY-SA 4.0) credits in the
README. Pushed tags at Part 0: `group-theory-v3.1`.

## Part A — small fixes

### A1: correspondence detector v3

Property-transfer detection now fires for all four cases Brief 7 named:
`instIsCyclicUnitsOfFinite` (rank 770), `isCyclic_subgroup_units` (1033),
`ZMod.instField` (1225), `AdjoinRoot.instField` (658). Root causes were
layered: boundary instance statements were unextracted, module-table
resolution misclassified boundary modules, conclusion tokenization missed
the units argument, and the discipline-count scoring term inflated under the
broader resolution — fixed by splitting stable ranking inputs from enhanced
detection (pre-registered). Junk examples `Basis.le_span''` and
`Basis.ofRankEqZero_apply` are excluded; `Field.rank_mul` variants merged
from 7 families to 5. 1,225 families: 576 invariant-equality, 242
equivalence, 553 property-transfer, 6 order-correspondence. FTGT back at
rank 9 with the corrected scoring.

Top 20 families: Galois cardinality tower (`IsGalois.card_fixingSubgroup…`,
`FixedPoints.rank_eq_card`, `IsGalois.card_eq_rank`), the `rank_mul`
multiplicativity cluster, FTGT at family rank 9, `Submodule.gi` (the Galois
connection), finite-field power/counting correspondences. Full list in the
v3 output file.

### A2: fields alignment v3

All six reviewer-identified corrections applied using the reviewer's own
named declarations (verified in extraction scope before use):
`mk_eq_mk_of_basis` (basis cardinality), `minpoly.degree_dvd` (corollary 2),
`FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic` (frobenius order),
`FixedPoints.toAlgAutMulEquiv` (galois corollary 3), `IsGalois.tfae`
(characterizations), `minpoly.equivAdjoin` (simple extension isomorphism).
Tower-law is no longer `verified_full` on the degree equation alone: goal 1
now carries Judson's finite-extension hypotheses and compiles with
`exact Module.finrank_mul_finrank F E K`. Review sample v3 generated last
(see below) for independent scoring of whether 85% improves.

## Part B — the frozen dictionary

18 pairs: 10 tier 1 (group↔ring, evidence-verified), 8 tier 2 (field/linear,
agent-justified, never pooled). Every pair carries the ambient structure
change and declaration-level substitution list hand-written at the mathlib
level; full text in `data/predictions_v2/dictionary.jsonl` and the
justifications in `extract/predictions_v2/translation_maps.py`. Design
amendments (documented in decisions.md before the freeze): layer membership
not required since textbooks don't cover the ring-side concepts; three
shared-declaration tier-2 pairs admitted because the ambient change makes
no-op translation impossible, with the circularity gate as backstop. The
injectivekernel candidate was dropped pre-freeze (theorem-level evidence, no
layer concepts). One honest evidence correction was made during verification:
normalsubgroup-ideal cites the proof-reuse pair `homomorph-theorem-1 ↔
ring-kernel-is-ideal` rather than a statement-channel pair that does not
exist in the top 200.

## Pre-freeze attrition

Authored: 104 candidates (87 transfer, 10 structural, 5 unification).
- Well-formedness: 104/104 elaborate with `sorry` after at most 2 attempts
  (none needed the third). Failures fixed along the way are documented in
  the translation notes — including two genuine mathematical obstructions:
  the zero map is not a unital ring homomorphism (t-ker-2), and
  noncommutative quotient rings need `[I.IsTwoSided]` (the quotients batch).
- Circularity: 2 rejected — t-uni-3 and t-lin-3 collapsed back into the
  source discipline (fields), i.e. they were not translations at all. Both
  rejections are themselves informative: unit-ness of nonzero elements is
  already a field statement, and eigenvalue content does not move off fields.

Freeze-2 composition: 102 candidates. Top list 55 rows (40 transfer with the
4-per-pair cap, 10 structural, all 5 unification). Baseline 20 transfer,
disjoint; structural baseline empty by arithmetic (all 10 structural
candidates are inside the top list since fewer than 20 exist); no
unification baseline (5 < 20, per the brief).

## Part D — outcomes

(outcome tables are filled in after D1/D2 complete — see below)

## Notes

- Blind checks skipped again: no `ANTHROPIC_API_KEY` present.
- No force-push at any point; freeze commits appear on GitHub in original
  order with original hashes.
