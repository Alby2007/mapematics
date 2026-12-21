/-
Copyright (c) 2026 Albert Jemmett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Albert Jemmett
-/
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import PsiQ2.SophieGermain.LowerBound.LargeSieveBridge

/-!
# The character-form obligation catalogue (Brief 51, Workstream 3)

**This file contains no proofs and no analytic content.** It is the exact
interface register fixed by the Brief-51 audit (`docs/sg_character_large_sieve.md`),
in the project's obligation-catalogue pattern: every declaration is a
`def … : Prop` naming a statement the literature consumes, together with its
source theorem and what would discharge it. **Nothing here is a theorem, a
distribution estimate, or progress on prime distribution.** No proof
placeholders, no decision procedures, no new axioms — statements only, per the
brief's hard gate against implementation creep.

## The register

1. `characterLargeSieve_obligation` — the character large sieve in the
   audit-fixed shape (Jameson LS3.17 with the project's constants).
   *Source*: Jameson, *The large sieve*, Theorem LS3.17.
   *Discharged by*: the transfer `additiveToCharacterTransfer_obligation`
   plus `largeSieveUniform_holds` (proved, Brief 50) — i.e. the transfer is
   the whole remaining cost.
2. `additiveToCharacterTransfer_obligation` — the transfer as an explicit
   implication. *Source*: Jameson Lemma LS3.16's proof mechanism (audit §2.2).
   *Discharged by*: finite algebra — the primitive expansion
   (`gaussSum_mulShift_of_isPrimitive`, mathlib), enlargement, orthogonality
   (`DirichletCharacter.sum_char_inv_mul_char_eq`, mathlib), the Gauss-sum
   norm (item 3), and the additive large sieve.
3. `gaussSumNormPrimitive_obligation` — `‖τ(χ)‖² = q` for primitive `χ` at
   composite `q`, as an explicit interface. *Source*: Apostol's classical
   finite Fourier computation (audit §3.1). *Discharged by*: either the
   elementary derivation (costed, small — all ingredients at the pin) or
   mathlib's `DirichletCharacter.norm_gaussSum_stdAddChar` — present but
   routed through the L-function functional equation, a dependency import the
   audit flags as backwards for this chain.
4. `conductorReorganization_obligation` — the conductor-split double-sum
   identity. *Source*: standard primitive/imprimitive bookkeeping (audit
   §3.2). *Discharged by*: mathlib's conductor machinery
   (`changeLevel_primitiveCharacter`, `changeLevel_injective`, all present)
   plus fiber-counting finite combinatorics.
5. `bilinearDistribution_obligation` — the bilinear/maximum-form estimate in
   verbatim literature shape. *Source*: Harper, *Elementary methods* notes 2,
   Proposition 7.4. *Discharged by*: the character large sieve applied
   bilinearly plus the small-modulus equidistribution input (Siegel–Walfisz
   strength) — the class-(i) engine of the whole distribution side.

## The explicit open item

The canonical `largeSieve_obligation` (constant `N + Q²`, declared in
`AnalyticObligations.lean`, unproved, **bit-identical** since Brief 48) is
registered here as the interface catalogue's open sharpening: its path is the
Montgomery–Vaughan generalized Hilbert inequality (Jameson LS1.3–LS1.6,
operator-norm machinery — Selberg's harmonic-analysis alternative recorded by
Jameson as "considerably harder"). It is **not required downstream** — the
proved relaxed form `πN + Q²` propagates through the transfer verbatim with
no loss in the application — but it must not be obscured by the relaxed form's
existence: it is the sharp statement, and it remains open.
-/

noncomputable section

-- Character primitivity and coprimality filters need decidability; these are
-- `Prop`-valued interface statements with no computational content, so the
-- classical instance is appropriate and sound here.
attribute [local instance] Classical.propDecidable

open Finset Real Complex DirichletCharacter ZMod

namespace PsiQ2

/-- **The character sum** `T(χ) = Σ_{n ∈ Ico M (M+N)} aₙ χ(n)` — the object
the character large sieve bounds. `χ` is a Dirichlet character mod `q` with
complex values, applied to `n` cast into `ZMod q`. -/
def characterSum (q M N : ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ico M (M + N), a n * χ (n : ZMod q)

/-- **OBLIGATION: the character large sieve**, audit-fixed shape (Jameson
LS3.17 with the project's uniform constant):

```
Σ_{q≤Q} (q/φ(q)) Σ*_{χ mod q} |T(χ)|² ≤ (πN + Q²) · Σ |aₙ|²
```

with `*` over primitive characters, the window `Ico M (M+N)`, and the weight
`q/φ(q)` exactly. *Source*: Jameson, Theorem LS3.17. *Discharged by*: the
transfer (finite algebra) plus `largeSieveUniform_holds` — see the file
header. Declared as a `Prop`; **not proved**, and nothing in this file may be
read as a distribution estimate. -/
def characterLargeSieve_obligation : Prop :=
  ∀ N Q M : ℕ, 1 ≤ N → 1 ≤ Q → ∀ a : ℕ → ℂ,
    (∀ n : ℕ, n ∉ Finset.Ico M (M + N) → a n = 0) →
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ‖characterSum q M N a χ‖ ^ 2
        ≤ (Real.pi * N + Q ^ 2 : ℝ) *
          ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2

/-- **OBLIGATION: the additive-to-character transfer** as an explicit
implication. The additive large sieve (uniform form, proved as
`largeSieveUniform_holds` in Brief 50) implies the character form. *Source*:
Jameson, Lemma LS3.16 — the direct route: primitive expansion, enlargement,
orthogonality, verbatim application of the additive theorem (audit §2.2; no
duality, no Cauchy–Schwarz). *Discharged by*: finite algebra plus the
Gauss-sum norm interface. Declared as a `Prop`; **not proved**. -/
def additiveToCharacterTransfer_obligation : Prop :=
  largeSieveUniform_obligation → characterLargeSieve_obligation

/-- **OBLIGATION: the composite-modulus Gauss-sum norm** —
`‖τ(χ)‖ = √q` for primitive `χ` mod `q` at **arbitrary** `q`, composite
included, for the standard additive character. *Source*: Apostol's classical
computation (audit §3.1). *Discharged by* either of the two routes the audit
records: (i) the elementary finite Fourier derivation — all ingredients at the
pin (`gaussSum_mulShift_of_isPrimitive`, `AddChar.sum_mulShift`,
`ZMod.isPrimitive_stdAddChar`), costed at 150–300 lines; or (ii) mathlib's
`DirichletCharacter.norm_gaussSum_stdAddChar`, which is exactly this statement
but proved through the functional equation of the completed L-function — a
dependency import the audit flags as backwards for a finite-algebra chain.
Declared as a `Prop` interface; **not proved here** (hard gate). -/
def gaussSumNormPrimitive_obligation : Prop :=
  ∀ q : ℕ, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q

/-- **OBLIGATION: the conductor-reorganization identity** — the
primitive/imprimitive split as a finite-sum rearrangement. For any weight `F`
on characters of all moduli, the sum over all characters of all moduli up to
`Q` reorganizes by conductor: each character is the induction of a unique
primitive character of its conductor, and the fiber over `(d, χ₀)` is the
multiples of `d` up to `Q` (the `if`-form carries the divisibility evidence).
*Source*: standard bookkeeping (audit §3.2). *Discharged by*: mathlib's
conductor machinery (`changeLevel_primitiveCharacter`,
`primitiveCharacter_isPrimitive`, `conductor_dvd_level`,
`changeLevel_injective` — all present) plus fiber reindexing. Declared as a
`Prop`; **not proved**. -/
def conductorReorganization_obligation : Prop :=
  ∀ Q : ℕ, 1 ≤ Q → ∀ F : ∀ {q : ℕ}, DirichletCharacter ℂ q → ℂ,
    ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q, F χ
      = ∑ d ∈ Finset.Icc 1 Q,
        ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ₀ => χ₀.IsPrimitive),
          ∑ q ∈ Finset.Icc 1 Q,
            if h : d ∣ q then
              F (DirichletCharacter.changeLevel h χ₀) else 0

/-- **The bilinear deviation at one modulus and one coprime class** — the
quantity maximized in the bilinear distribution estimate: the convolution sum
over `uv ≡ a (mod q)` minus its coprimality-restricted mean `1/φ(q)`. Harper's
Proposition 7.4 shape verbatim. -/
noncomputable def bilinearDeviation (U V q a : ℕ) (α β : ℕ → ℂ) : ℂ :=
  (∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
    if (u * v) % q = a % q then α u * β v else 0) -
  ((Nat.totient q : ℂ))⁻¹ *
    ∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
      if Nat.Coprime (u * v) q then α u * β v else 0

/-- **OBLIGATION: the bilinear/maximum-form distribution estimate** — Harper,
*Elementary methods* notes 2, Proposition 7.4, verbatim shape: for sequences
`α` (length `U`) and `β` (length `V`), if `β` is equidistributed in coprime
classes to small moduli at scale `R` (the hypothesis whose discharge is
Siegel–Walfisz-strength input), then the sum over `q ≤ Q` of the maximum over
coprime classes of the bilinear deviation is controlled by
`(Q + √(U+V)·log²(QUV) + √(UV)·log³Q/√R)·(Σ|α|²)^{1/2}(Σ|β|²)^{1/2}`.
The maximum is rendered as the finset maximum over the coprime classes in
`range q` (nonempty: `1` is always coprime). *Discharged by*: the character
large sieve applied bilinearly — the class-(i) engine, audit §4.2. Declared
as a `Prop`; **not proved**. The implicit constants of the literature's `≪`
are here explicit-shape parameters `C₁ C₂ C₃`: the literature statement is
uniformly constanted, and this interface does not fix the constants' values —
fixing them is part of discharging the obligation. -/
def bilinearDistribution_obligation : Prop :=
  ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ U V Q R : ℕ, 2 ≤ R → R ≤ Q → ∀ α β : ℕ → ℂ,
      (∀ r a : ℕ, 1 ≤ r → r ≤ Q → Nat.Coprime a r →
        ‖(∑ v ∈ Finset.Icc 1 V, if v % r = a % r then β v else 0) -
          ((Nat.totient r : ℂ))⁻¹ *
            ∑ v ∈ Finset.Icc 1 V, if Nat.Coprime v r then β v else 0‖ ≤
          Real.sqrt ((∑ v ∈ Finset.Icc 1 V, ‖β v‖ ^ 2) * V) / (R : ℝ) ^ 4) →
      ∑ q ∈ Finset.Icc 1 Q,
        (((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a =>
          ‖bilinearDeviation U V q a α β‖)).max.getD 0
        ≤ (C₁ * Q + C₂ * Real.sqrt ((U + V : ℕ) : ℝ) * Real.log ((Q * U * V : ℕ) : ℝ) ^ 2 +
            C₃ * Real.sqrt ((U * V : ℕ) : ℝ) * Real.log Q ^ 3 / Real.sqrt (R : ℝ)) *
          Real.sqrt (∑ u ∈ Finset.Icc 1 U, ‖α u‖ ^ 2) *
          Real.sqrt (∑ v ∈ Finset.Icc 1 V, ‖β v‖ ^ 2)

end PsiQ2
