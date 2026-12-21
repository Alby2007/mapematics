# Math Atlas: Brief 48a

Corrective addendum to Brief 48: the degenerate-decomposition resolution

This is a **small corrective brief** addressing exactly one review finding in Brief 48. The finding: `WellFactorable` as formalized quantifies over *all* `M, N ≥ 1` with `M·N = D`, including the degenerate split `M = D, N = 1`. At that split the convolution witnesses are pinned — `β` supported below `1` forces `λ(d) = α(d)·β(1)` for every `d ≥ 1` — so the pointwise bound `|λ| ≤ 1` (and support below `D`) **follows from the primitive definition as formalized**. The file comment in `WellFactorable.lean` claiming the converse "is false in general" and the bridge document's translation item (a) claiming "it does not follow from the convolution form" are mathematically incorrect as reasoning. No theorem is unsound — but documentation correctness is the deliverable in this track, and the relationship between the primitive and strengthened predicates is misdescribed. This brief resolves the question properly. **Nothing else is in scope: no other corrections, no constant improvements, no new obligations, no analytic content.**

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-48a.md` unchanged.

## Workstream 1. The literature resolution (own commit)

The decisive question is what the literature actually intends. Answer it by re-reading the primary sources — exact quotations with page/line citations, never memory:

1. **Iwaniec 1980** (the original well-factorable remainder paper): the exact quantification in the definition/theorem — are the factors constrained beyond `M, N ≥ 1`? Is support strict (`m < M`) or non-strict? Is there any exclusion of trivial factorizations, explicit or implicit? Note the evidentiary tension already documented in Brief 48: under *strict* support, the degenerate split `N = 1` would force `β` supported below `1`, hence `λ ≡ 0` — so strict support is coherent only if degenerate splits are excluded somehow. This tension is part of the evidence chain and must be addressed, not ignored.
2. **FI2010 Definition 12.1** (page 255) and surrounding text: the exact quantifier, and whether anywhere in the book the definition is applied or discussed at a degenerate split.
3. **MS2017**: the exact inline definition — and critically, whether anything in the paper's *use* of the concept is inconsistent with the pointwise bound being automatic (if the bound were redundant, its explicit inclusion is mere emphasis; if the quantification differs subtly, find exactly how).
4. **The verdict, one of three**: **(A)** degenerate splits admitted in the literature as written — then the pointwise bound is redundant everywhere including in MS, and the honest report says so; **(B)** degenerate splits excluded in the literature — then state exactly how (which constraint, which source, quoted), because the Lean definition must be amended to match; **(C)** genuinely ambiguous or contradictory across sources — then the ambiguity *is* the finding, documented with exact citations, plus a reasoned design decision for the Lean definition with its rationale stated.
5. If the physical sources cannot settle it, the outcome is **(C) by default** — never a guessed (A) or (B).
6. Write the resolution as a dated section of `docs/sg_chen_bridge.md`. Checkpoint: the verdict fixed before any Lean change.

## Workstream 2. The machine-checked mathematics (own commit)

Implement the WS1 verdict in Lean. In all cases:

1. **Machine-check the exact relationship** between the primitive and strengthened predicates under the final definitions. In case (A) or case (C)-with-definitions-kept: prove the pinning argument as a theorem — `WellFactorable lam D` with `1 ≤ D` implies `∀ d, |lam d| ≤ 1` (mind `d = 0`: the empty divisor sum forces `lam 0 = 0`) and `(d : ℝ) > D → lam d = 0` for `d ≥ 1`; deduce `MSWellFactorable lam R ↔ WellFactorable lam R` for `1 ≤ R` as a machine-checked equivalence, and keep `MSWellFactorable` as a marked predicate (the obligations quote MS verbatim — fidelity to the source text) with the redundancy explicitly documented. In case (B): amend `WellFactorable` to exclude degenerate splits exactly as the literature does, re-verify `wellFactorable_one` and everything downstream, and machine-check whatever the true relationship then is — likely only the trivial direction already present, with the genuine independence of the pointwise condition now correctly documented.
2. **Correct the false claims.** The `WellFactorable.lean` comment about the converse is rewritten to state the machine-checked truth. No comment anywhere in the library may assert a mathematical claim the development contradicts.
3. **Usage audit, documented in the commit message or docstrings:** `MSWellFactorable` is currently never instantiated — it appears only in the obligation quantifications (`AnalyticObligations.lean`), the L4 bundle (`ChenMap.lean`), and the audit (`AxiomAudit.lean`). Verify this remains true, and document in one honest paragraph what the definitional decision does to the *strength* of the hypotheses the chain assumes: unchanged, stronger, or weaker, and why.

## Workstream 3. Documentation corrections (own commit)

1. Rewrite `docs/sg_chen_bridge.md` item (a) of the formulation-differences analysis with the correct mathematics — including the resolution of the strict-support tension from WS1 item 1.
2. Sweep for every other occurrence of the incorrect claim (`grep` for "does not follow", "converse is false", "highly composite" across `docs/`, `lean/`, `README.md`, the notebook) and correct each.
3. Add a dated addendum to the bridge document recording the review catch, the resolution, and the verdict — the track's standard practice for corrections.

## Workstream 4. Freeze (own commit)

1. Frozen tracks bit-identical: `git diff brief-47 HEAD` empty on all Brief-47 `.lean` files; no `.lean` file outside `SophieGermain/LowerBound/{WellFactorable,AnalyticObligations,ChenMap}.lean` and `AxiomAudit.lean` modified, except as the definitional decision strictly requires.
2. Full `check.sh` at final state must exit 0; update fingerprints if the declaration set changed; axiom audit shows standard axioms only for every declaration.
3. **Re-tag:** the local tag `brief-48` currently at `ec63c3412b3f2eaa317381a2930fb52d4f232e96` was never pushed. Delete it locally and re-create it at the final corrected HEAD — the frozen state of Brief 48 is the corrected state. Report the new hash.
4. **Do not push anything.** `git ls-remote` must still show `brief-48` absent remotely. Pushing waits for the reviewer's explicit instruction.

## Hard constraints

- Everything at standard axioms; no `sorry`, `native_decide`, new axioms, or soundness-weakening `set_option`s.
- No changes to the *content* of the obligations beyond what the definitional decision strictly requires.
- No other modifications of any kind — this brief's diff should be small. If WS1 reveals the question is deeper than expected (e.g. the sources genuinely conflict in ways that affect the interface), stop and report rather than expanding scope.
