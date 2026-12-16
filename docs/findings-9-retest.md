# Findings note: brief-8-retest — the dimension cluster with correct imports

Frozen as its own re-test at tag `brief-8-retest` (commit of the
pre-registration); findings-8 is not edited. Per the independent review,
the Brief 8 claim of a mathlib boundary — "StrongRankCondition synthesizes
only via Noetherian, absent even for ZMod 5" — was wrong on two counts:
the instance `commRing_strongRankCondition` exists at
`Mathlib/LinearAlgebra/FreeModule/StrongRankCondition.lean` line 39 for
every nontrivial commutative ring, and my earlier grep pattern simply
missed the `public instance (priority := 200)` declaration form. With
`import Mathlib` the instance chain synthesizes.

## t-dim-2 (tower law for finite free extensions of commutative rings): PROVED

`lean/predictions_v2/retest/t-dim-2.lean` compiles clean end-to-end on the
pinned toolchain. The nontrivial case closes by the library tower law
`Module.finrank_mul_finrank` with all instances synthesizing — exactly
what Brief 8 claimed impossible. The proof also uncovered real degenerate
mathematics the original analysis missed: over a trivial ring the finrank
of any module is 1 (not 0), so the tower law holds as 1 = 1 * 1; and the
middle ring can be trivial even when the base is not, a case needing
`finrank_zero_of_subsingleton` on both base finranks. Three-way case
analysis handles all of it.

Corrected outcome: **proved** (was: open, misdiagnosed as a mathlib
boundary).

## t-dim-4 (rank-nullity for free finite modules over commutative rings): OPEN, but the boundary moved

The correct-imports landscape: `HasRankNullity` instances exist in mathlib
only for division rings and commutative domains — rank-nullity as a class
is genuinely absent for general commutative rings (the mathlib source
carries the TODO itself, `Dimension/RankNullity.lean` line 25). BUT the
candidate does not need the class: for free finite modules the splitting
proof works, and every ingredient exists in the pinned mathlib —
`LinearMap.exists_rightInverse_of_surjective` (free implies projective),
`Submodule.prodEquivOfIsCompl`, `Module.finrank_prod` (needs only finite,
no rank condition), `LinearEquiv.finrank_eq`. The attempt in
`lean/predictions_v2/retest/t-dim-4.lean` does not compile: what remains
is proof engineering (API surface details), not a library boundary.
Documented as open with the full proof path recorded; the 20-minute agent
budget was exceeded across iterations.

Corrected outcome: **open** (was: open) — but the reason is now honestly
proof-engineering budget, not a falsely claimed library boundary.

## u-finrank-ext (equal finrank + inclusion implies equality for subalgebras): OPEN, and almost certainly FALSE

Correct imports do not repair this candidate because the statement itself
fails. Counterexample analysis: over R = ℤ, take S = ℤ[√2] (free rank 2),
T = ℤ[2√2] = {a + 2b√2} and U = S. T is a subalgebra: it contains 1 and is
closed under multiplication since (a + 2b√2)(c + 2d√2) = (ac + 8bd) +
2(ad + bc)√2. T is free of rank 2 with basis {1, 2√2}; U free rank 2 with
basis {1, √2}; T < U strictly (√2 ∉ T). Equal finrank plus strict
inclusion — the exact configuration the statement forbids. Over fields the
statement is true (dimension forces equality), so this is a genuine
field-to-ring analogy break of the same family as t-fin-1. Formalizing
the counterexample is beyond budget (mathlib's Zsqrtd has no module/basis
infrastructure; a subalgebra+finrank computation would be built from
scratch). Documented as open with the counterexample witness analysis; if
formalized later it becomes a disproof, not a proof.

Corrected outcome: **open** (was: open) — with high-confidence analysis
that the true outcome is disproved.

## What the retest changes in the Brief 8 headline

Brief 8 reported "the dimension cluster exposes a mathlib boundary". The
correct statement: the cluster exposed an import-scope artifact in the
project's own check files plus one genuine absence (rank-nullity as a
typeclass for non-domain rings, which mathlib itself marks as TODO) that
the candidates did not actually need. The tower law — the flagship of the
cluster — is fully derivable in the pinned mathlib. This is exactly the
correction the independent reviewer made, now machine-verified.
