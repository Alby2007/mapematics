/-
Copyright (c) 2026 Albert Jemmett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Albert Jemmett
-/
import PsiQ2.SophieGermain.LowerBound.CoprimeReduction

/-!
# The coprime variance obligation, re-fixed (Brief 56, Workstream 3)

**This file contains no proofs and no analytic content.** It registers the
re-fixed target of the coprime large sieve part 1 exactly as the Brief-56
extraction fixed it (`docs/sg_character_large_sieve.md` §13.9), alongside —
not replacing — the frozen obligation register of `CharacterObligations.lean`.
Nothing here is a theorem, a distribution estimate, or progress on prime
distribution.

## What is registered and why

`coprimeVarianceLargeSieve_obligation` — Harper's Theorem 7.2 part 1 in its
exact literature shape, re-extracted positionally from the source PDF in
Brief 56: the **`q`-weighted** coprime-class variance

```
Σ_{q≤Q} q·Σ_{(a,q)=1} |Z(q,a) − (1/φ(q))·Σ_{(n,q)=1} aₙ|²
    ≤ Q(Q+N)·Σ|aₙ|²
```

with the coprime-class mean `M_q` written in the project's principal-character
form `(q.totient)⁻¹ · characterSum q M N a 1` (exactly as in the
machine-checked `variance_identity_coprime_classes`). The constant is the
explicit `1` with the exact bracket `Q·(Q+N)` — the shape Harper states with
an implicit constant, and the constant the elementary proof recorded in the
audit (§13.9) actually delivers, in the sharper form `NQ + Q(Q+1)/2`.

## The mis-fixing record, plainly

The Brief-55 §10.1 target was fixed with the `φ(q)` weight — strictly weaker
than Harper's statement term-by-term since `φ(q) ≤ q` — chosen because the
machine-checked variance identity produces it at zero cost. That is a
compilability-driven fixing, and it was wrong: Harper's statement, Harper's
part-2 hypothesis, and the type-II consumption are all `q`-weighted. The
before/after evidence is documented in the audit §13.6–§13.10. The §10.1
target was never registered in Lean, so nothing frozen is contradicted; the
`φ`-weighted statement remains true and follows termwise from the
`q`-weighted one registered here.

## What would discharge it

The elementary arrangement of the audit §13.9.2 — per-class Cauchy–Schwarz,
the coprime-class partition, and finite summation. No large sieve, no
character machinery, no divisor arithmetic: every piece of Briefs 53–54 is
orphaned for this target (sunk cost, recorded plainly in the audit).
-/

noncomputable section

attribute [local instance] Classical.propDecidable

open Finset Real Complex DirichletCharacter ZMod

namespace PsiQ2

/-- **OBLIGATION: the coprime variance large sieve, part 1, re-fixed** —
Harper's Theorem 7.2 part 1 verbatim, `q`-weighted:

```
Σ_{q∈[1,Q]} q·Σ_{a∈[0,q), (a,q)=1} ‖Z(q,a) − M_q‖²
    ≤ Q·(Q+N)·Σ_{n∈Ico M (M+N)} ‖aₙ‖²
```

with `Z(q,a) = classSumNat q M N a acls` the windowed class sum and
`M_q = (q.totient)⁻¹ · characterSum q M N a 1` the coprime-class mean.
*Source*: Harper, *Elementary methods* notes 2, Theorem 7.2 part 1, exact
statement re-extracted in Brief 56 (`docs/sg_character_large_sieve.md` §13.9.1).
*Discharged by*: the elementary arrangement of the audit §13.9.2 — no sieve
input. Declared as a `Prop`; **not proved**, and nothing in this file may be
read as a distribution estimate. -/
def coprimeVarianceLargeSieve_obligation : Prop :=
  ∀ N Q M : ℕ, 1 ≤ N → 1 ≤ Q → ∀ a : ℕ → ℂ,
    (∀ n : ℕ, n ∉ Finset.Ico M (M + N) → a n = 0) →
      ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) *
        ∑ acls ∈ (Finset.range q).filter (fun x => x.Coprime q),
          ‖classSumNat q M N a acls -
            (q.totient : ℂ)⁻¹ * characterSum q M N a (1 : DirichletCharacter ℂ q)‖ ^ 2
        ≤ (Q : ℝ) * ((Q : ℝ) + (N : ℝ)) *
          ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2

end PsiQ2
