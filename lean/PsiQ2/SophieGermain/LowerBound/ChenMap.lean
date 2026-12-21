import PsiQ2.SophieGermain.LowerBound.ChenDominance
import PsiQ2.SophieGermain.LowerBound.AnalyticObligations
import PsiQ2.SophieGermain.LowerBound.WellFactorable

/-!
# The machine-checked map of the Chen bridge (Brief 48, Workstream 4 item 5)

The brief's defining deliverable: a single module collecting every obligation
of the Chen Sophie Germain argument, with the dependency structure itself
machine-checked — not a catalogue of `Prop` definitions with a prose diagram.
The test the spec sets: it must be impossible, reading the dependency
structure, to confuse the *distribution estimates* (L4) with *the weighted
Chen inequality* (L2) — the missing bridge is visible in the actual
dependencies, as the named gap `chenL3MissingSpan` through which alone the
L4 side can reach the L2 side.

## The acceptance table, with machine-checked evidence

| Requirement | Evidence |
|---|---|
| Each analytic obligation exists | the seven Lean propositions of `AnalyticObligations.lean`, re-exported and layer-tagged below (`map_obligations_exist`) |
| Factorisation algebra supports the remainder interface | **proved implication** — `weightedRemainder_le_of_bilinear_control` (WS2), aliased at `map_factorisation_supports_interface` so the dependency is inspectable from this module |
| Remainder interface connects to the sieve-output layer | **explicitly named gap** — `chenL3MissingSpan`; no proved implication exists, and the gap is the only junction |
| `ChenWeightedSieveInput` relates to the new formulation | **proved implication** — `chenWeightedSieveInput_of_sieveOutput` (WS4.3): the transparent hypotheses refine the black box; the converse fails, documented non-equivalence in `docs/sg_chen_bridge.md` |
| The L3 missing span is visible in the dependency structure | `chenL3MissingSpan`, referenced by both sides: the L4 side (`ChenDistributionInputs`) is its domain, the L2 side (`ChenSieveOutputInput`) its codomain, and the chain theorem `exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap` passes through it and nothing else |
| Final Chen conclusion remains conditional | the chain theorem's hypothesis list is explicit and inspectable: `ChenDistributionInputs` (unproved L4 obligations) **and** `chenL3MissingSpan` (the absent machine) are both required — the theorem is conditional exactly on the named gaps |

## The stratification, as machine-checked here

- **L1** — the finite algebra: `ChenDecomposition.lean` (the exact identity
  `2S = 2·S1 − S2 − T1 − 2·T2`), `WellFactorable.lean` (the rearrangement),
  `ChenExceptionBound.lean` (the one unconditional theorem of the bridge:
  the exception count). These modules prove theorems; nothing in them is
  hypothetical.
- **L2** — the sieve-output layer: the four estimates of
  `ChenSieveOutputInput`, each named for the literature piece discharging
  it. The passage L2 → weighted-sum positivity is machine-checked
  (`weightedSum_gt_exceptions_of_sieveOutput`) — it is *not* part of any
  hypothesis.
- **L3** — the missing span: `chenL3MissingSpan`. The linear sieve machine
  with well-factorable remainder that would turn distribution inputs into
  sieve-output estimates. Absent. Named. Referenced by both sides, never
  bypassed.
- **L4** — the distribution layer: `ChenDistributionInputs`, the verbatim
  literature obligations of Hypothesis 6.3 and the type-II input. Never
  hypothesised to imply anything directly; the only machine-checked use the
  chain makes of them is as the *input of the gap*.

## The consistency audit's standing

`ChenConsistency.lean` machine-checks the elementary compatibility of the
parameter cluster and names the exception-dominance specification,
`chen_exception_dominance_open_item`. **Closed in Brief 49**: the
specification is inhabited by `chen_exception_dominance_witnessed`
(`ChenDominance.lean`) — the literature-scale witness `z(x) = ⌊x^{1/10}⌋`
exhibited, the dominance comparison proved by explicit inequality chaining at
extractible thresholds, and the end-to-end consumption machine-checked in
`chenWeightedSum_gt_exceptions_at_witness` — so the parameter cluster of the
chain is now entirely unconditional. What remains conditional is exactly the
analytic input: the four L2 sieve-output estimates and the L4 distribution
inputs upstream of them. This module's dependency documentation is updated
accordingly; the change is recorded correction-visible in
`docs/sg_chen_bridge.md`.
-/

namespace PsiQ2

open Finset Filter

/-- **The L4 input bundle — the analytic rock.** The distribution-level
obligations of the Chen Sophie Germain argument, exactly as catalogued in
`AnalyticObligations.lean` from [MS2017] Hypothesis 6.3 and the type-II
literature. Each field is an unproved proposition; the structure existing is
the map's way of saying precisely which propositions the analytic input
comprises. The supporting obligations — the large sieve, Siegel–Walfisz,
type-I — are what the literature uses to *discharge* these; they sit one
level deeper and are catalogued in the same module. -/
structure ChenDistributionInputs where
  /-- The critical one: well-factorable Bombieri–Vinogradov at level
  `x^{1/2−ε}` — [MS2017] Hypothesis 6.3(1). The analytic rock of the whole
  argument; unlike Brun's exact integer equidistribution, primes in
  arithmetic progressions are not exactly equidistributed, and this is where
  that difficulty lives. -/
  wfBV : wellFactorableBV_obligation
  /-- Almost-prime distribution — [MS2017] Hypothesis 6.3(2): the switched
  forms with prime support in the ranges `B₁`, `B₂`, at the instance density
  `φ_{L₂}(r) = φ(2r)`. -/
  almostPrimeDist : almostPrimeDistribution_obligation
  /-- Non-concentration — [MS2017] Hypothesis 6.3(3): the almost-prime ranges
  do not concentrate in smooth moduli classes. -/
  nonConcentration : nonConcentration_obligation
  /-- The type-II input of the switching argument — the genuinely bilinear
  distribution shape controlling the triple corrections in switched form. -/
  typeII : typeII_obligation

/-- **The L3 missing span, named** — the linear sieve machine with
well-factorable remainder, at the Chen Sophie Germain instance. This
proposition is the absent bridge: given the distribution inputs (L4), it
would produce a valid sieve-output input (L2) — the four estimates with
parameters, constants, and numerology. In the literature this is [MS2017]
Lemma A.1 (the `L(ε) = e^{1/ε³}` coefficient systems, the sieve functions,
the level computation) applied to the Hypothesis 6.3 inputs, together with
the appendix constant comparison. Nothing of it exists in this project —
and the dependency structure below never pretends otherwise: the gap is a
hypothesis of every theorem that needs the passage, visible in every type
signature. -/
def chenL3MissingSpan : Prop :=
  ChenDistributionInputs → Nonempty ChenSieveOutputInput

/-- **The full conditional chain, re-anchored at L4** — the map's central
theorem and the spec's final-row evidence. The infinitude conclusion follows
from exactly two hypotheses: the distribution inputs (the unproved L4
obligations, bundled) and the missing span (the absent L3 machine, named).
Reading the dependency structure: the distribution estimates never touch the
weighted Chen inequality directly — the only path is `hgap hdist`, the gap
applied to its designated input. The chain through L2 to the conclusion is
machine-checked in full: sieve-output input → weighted-sum positivity
(through the decomposition algebra and the *proved* exception bound) → the
refinement of the old black-boxed input → the finite combinatorics of the
weighting device → infinitude. Everything except the two named hypotheses is
unconditional. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap
    (hdist : ChenDistributionInputs) (hgap : chenL3MissingSpan) (P₀ : ℕ) :
    ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) := by
  obtain ⟨input⟩ := hgap hdist
  exact exists_prime_almostPrime_two_mul_add_one_of_sieveOutput input P₀

/-- **Acceptance row 2, machine-checked**: the factorisation algebra supports
the remainder interface — a proved implication, aliased here so the
dependency is inspectable from the map module. Given a convolution
coefficient system and bilinear control at the matching decomposition, the
weighted remainder is controlled — no analytic input, finite algebra only
(`WellFactorable.lean`). The general decomposition-wise case — the factorisation
varying with the decomposition, as `WellFactorable` permits — is part of what
the L3 machine's error-term bookkeeping would assemble; the single-decomposition
template is proved. -/
theorem map_factorisation_supports_interface :
    ∀ (r lam : ℕ → ℝ) (z D : ℕ) (α β : ℕ → ℝ) (M N : ℕ) (bound : ℝ),
      (∀ d : ℕ, lam d = dirichletConv α β d) →
      (∀ m : ℕ, M < m → α m = 0) → (∀ n : ℕ, N < n → β n = 0) →
      (∀ d ∈ (sieveProduct z).divisors.filter (fun d => d ≤ D), d ≠ 0) →
      |bilinearRemainderSum r z D α β M N| ≤ bound →
        |weightedRemainder r lam z D| ≤ bound :=
  weightedRemainder_le_of_bilinear_control

/-- **Acceptance row 1, machine-checked**: every analytic obligation of the
catalogue exists as a Lean proposition — the seven of them, layer-tagged.
The supporting obligations (large sieve, Siegel–Walfisz, type-I) discharge
the direct ones in the literature; the direct ones are the fields of
`ChenDistributionInputs`. -/
theorem map_obligations_exist :
    (largeSieve_obligation → largeSieve_obligation) ∧
    (siegelWalfisz_obligation → siegelWalfisz_obligation) ∧
    (typeI_obligation → typeI_obligation) ∧
    (typeII_obligation → typeII_obligation) ∧
    (wellFactorableBV_obligation → wellFactorableBV_obligation) ∧
    (almostPrimeDistribution_obligation → almostPrimeDistribution_obligation) ∧
    (nonConcentration_obligation → nonConcentration_obligation) :=
  ⟨id, id, id, id, id, id, id⟩

/-- **The conditional-on-L2 chain as a standalone junction** — evidence that
the L2 side references the gap's codomain and nothing upstream of it: given
*only* a sieve-output input (however obtained), the infinitude conclusion
follows with no reference to distribution estimates at all. This is the
machine-checked sense in which the weighted Chen inequality is downstream of
the sieve-output layer alone. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_L2
    (input : ChenSieveOutputInput) (P₀ : ℕ) :
    ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) :=
  exists_prime_almostPrime_two_mul_add_one_of_sieveOutput input P₀

/-- **The unconditional exception control, restated in the map's voice** —
the one theorem of the bridge that is not conditional: the exception count of
the Chen argument is elementarily bounded, machine-checked in
`ChenExceptionBound.lean`. It enters the chain inside
`weightedSum_gt_exceptions_of_sieveOutput` — inspectable there, never
hypothesised. Aliased here for the audit surface. -/
theorem map_exception_bound_unconditional :
    ∀ (x z y : ℕ), 2 ≤ z →
      ((chenExceptions x z y).card : ℝ) ≤ (2 * x + 1) / ((z : ℝ) - 1) :=
  chenExceptions_card_le

/-- **The exception dominance, closed — the map's row updated** (Brief 49).
What this audit formerly named as its one blocker is now a theorem:
`chen_exception_dominance_witnessed` inhabits the specification with the
literature-scale witness, by explicit inequality chaining — and the
comparison is consumed end to end in
`chenWeightedSum_gt_exceptions_at_witness`. The map's conditional content is
thereby sharpened, visibly: the exception side of the chain carries no
remaining hypotheses of any kind, and the parameter cluster needs no
numerology assumptions. Nothing about the L4 distribution inputs or the L3
missing span changes — those remain exactly the conditional content of the
chain. -/
theorem map_exception_dominance_closed : chen_exception_dominance_open_item :=
  chen_exception_dominance_witnessed

end PsiQ2
