import PsiQ2.SophieGermain.LowerBound.KFrameInterface
import PsiQ2.SophieGermain.LowerBound.TypeII

/-!
# The corrected type-II obligation and its discharge (Brief 62)

The analogue of `LargeSieveBridge.lean` for the type-II formalization target.
Brief 61 proved Koukoulopoulos' Theorem 26.6 as
`typeIICharacterSum_holds_QsqrtM` and found that the frozen registration
`typeIICharacterSum_obligation` (Brief 60, `KFrameInterface.lean` — untouched
here and forever) misread the source: it carries the bracket
`√(MN) + √(MQ) + √(NQ) + Q²` where the book prints `√(MN) + √M·Q + √N·Q + Q²`
with the vinculums of the second and third radicals extending over `M` and
`N` only. The frozen form is strictly stronger than the theorem, since
`√(MQ) ≤ Q√M` for `Q ≥ 1`; the reviewer's numerical test indicates it is
false for every constant.

Following the `largeSieve_obligation` → `largeSieveUniform_obligation`
precedent, the correction is registered alongside the frozen obligation, not
in place of it:

* `typeIICharacterSumCorrected_obligation` — the verbatim shape at the true
  bracket;
* `typeIICharacterSum_obligation_implies_corrected` — the machine-checked
  logical relationship: the frozen form implies the corrected one;
* `typeIICharacterSumCorrected_holds` — the discharge, witness `C = 150`,
  a few lines off `typeIICharacterSum_holds_QsqrtM`. No new mathematics.

**Honesty frame, unchanged.** Theorem 26.6 is a general-sequence inequality,
not a distribution estimate; nothing about primes is proved. The corrected
obligation is not a genuine analytic input: its only non-elementary input is
the machine-checked character large sieve.
-/

namespace PsiQ2

attribute [local instance] Classical.propDecidable

/-- **CORRECTED OBLIGATION: the type-II character-sum estimate** —
Koukoulopoulos, Theorem 26.6 (GSM 203), verbatim shape at the true bracket:

```
Σ_{q≤Q} Σ*_{χ mod q} (q/φ(q)) · max_{y≤x} |Σ_{n≤y} (f∗g)(n)χ(n)|
  ≪ (√MN + √M Q + √N Q + Q²)·(log x)·‖f‖₂·‖g‖₂
```

for arithmetic functions `f`, `g` supported on `[1,M]`, `[1,N]`, the sum
over primitive characters only, the implicit constant absolute. The `∃ C`
binder is the `≪` of the source, uniform in everything.

*Source anchor*: book page 283 (the statement page; PDF page index 293 of
the preliminary version in circulation). The bracket prints with the second
and third radicals' vinculums extending over `M` and `N` **only** — the
verbatim reading is `(√MN + √M Q + √N Q + Q²)(log x)‖f‖₂‖g‖₂` with `Q`
outside the radicals, exactly as the proof's own expansion
`√((M+Q²)(N+Q²))` produces. Verbatim extents recorded in
`docs/sg_character_large_sieve.md` §17.2.

**Relationship to the frozen registration.** `typeIICharacterSum_obligation`
(Brief 60) carries `√(MQ)` and `√(NQ)` where the source prints `√M·Q` and
`√N·Q` — the extraction misread the vinculum extents. Since
`√(MQ) ≤ Q√M` for `Q ≥ 1`, the frozen form is strictly stronger than the
theorem; the reviewer's numerical test
(`review/independent_scoring/typeII-bracket-test.py`) indicates it is false
for every constant. The frozen registration stays bit-identical; this
corrected registration lives alongside it, and
`typeIICharacterSum_obligation_implies_corrected` machine-checks the logical
relationship.

**Classification honesty — not a genuine analytic input.** The proof
consumes exactly one non-elementary input: the primitive character large
sieve, machine-checked as `characterLargeSieve_holds` (at the relaxed
constant, immaterial to the `≪`). What remains is elementary harmonic
analysis and finite algebra. This is a general-sequence inequality, not a
distribution estimate; nothing about primes is proved. -/
def typeIICharacterSumCorrected_obligation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (M N x Q : ℕ), 1 ≤ M → 1 ≤ N → 2 ≤ x → 1 ≤ Q →
    ∀ f g : ℕ → ℂ,
      (∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0) →
      (∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) →
        (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            maxTruncatedCharSum q x (dirichletConvC f g) χ) ≤
        C * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
              (Q : ℝ) * Real.sqrt N + (Q : ℝ) ^ 2) *
          Real.log x *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2)

/-- **The pointwise bracket comparison**: `√(M·Q) ≤ Q·√M` for `Q ≥ 1`,
and symmetrically for `N` — squaring both sides gives `MQ ≤ Q²M`. This is
the whole content of "the frozen form is strictly stronger". -/
theorem sqrt_mul_cast_le_cast_mul_sqrt (M Q : ℕ) (hQ : 1 ≤ Q) :
    Real.sqrt ((M : ℝ) * Q) ≤ (Q : ℝ) * Real.sqrt (M : ℝ) := by
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · rw [mul_pow, Real.sq_sqrt hM]
    calc (M : ℝ) * Q = (M : ℝ) * Q * 1 := by ring
      _ ≤ (M : ℝ) * Q * Q := by
          apply mul_le_mul_of_nonneg_left hQ1
          exact mul_nonneg hM hQ0
      _ = (Q : ℝ) ^ 2 * M := by ring

/-- **The logical relationship, machine-checked**: the frozen obligation is
strictly stronger — it implies the corrected obligation at the same
constant. The converse does not follow by comparing brackets, since the
comparison `√(MQ) ≤ Q√M` is strict for `Q > 1`. -/
theorem typeIICharacterSum_obligation_implies_corrected :
    typeIICharacterSum_obligation → typeIICharacterSumCorrected_obligation := by
  rintro ⟨C, hC, hfrozen⟩
  refine ⟨C, hC, fun M N x Q hM hN hx hQ f g hf hg => ?_⟩
  have hfz := hfrozen M N x Q hM hN hx hQ f g hf hg
  have hmiddle1 := sqrt_mul_cast_le_cast_mul_sqrt M Q hQ
  have hmiddle2 := sqrt_mul_cast_le_cast_mul_sqrt N Q hQ
  have hbracket :
      Real.sqrt ((M : ℝ) * N) + Real.sqrt ((M : ℝ) * Q) +
          Real.sqrt ((N : ℝ) * Q) + (Q : ℝ) ^ 2 ≤
      Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ) ^ 2 := by
    linarith [Real.sqrt_nonneg ((M : ℝ) * N), Real.sqrt_nonneg ((M : ℝ) * Q),
      Real.sqrt_nonneg ((N : ℝ) * Q)]
  have hlog : (0 : ℝ) ≤ Real.log (x : ℝ) :=
    le_of_lt (Real.log_pos (by exact_mod_cast hx : (1 : ℝ) < x))
  have hsf : (0 : ℝ) ≤ Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) :=
    Real.sqrt_nonneg _
  have hsg : (0 : ℝ) ≤ Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2) :=
    Real.sqrt_nonneg _
  have htail : (0 : ℝ) ≤ Real.log (x : ℝ) *
      Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
      Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2) :=
    mul_nonneg (mul_nonneg hlog hsf) hsg
  calc (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            maxTruncatedCharSum q x (dirichletConvC f g) χ)
      ≤ C * (Real.sqrt ((M : ℝ) * N) + Real.sqrt ((M : ℝ) * Q) +
          Real.sqrt ((N : ℝ) * Q) + (Q : ℝ) ^ 2) *
        Real.log x *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2) := hfz
    _ ≤ C * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
          (Q : ℝ) * Real.sqrt N + (Q : ℝ) ^ 2) *
        Real.log x *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2) := by
        have hstep : C * (Real.sqrt ((M : ℝ) * N) + Real.sqrt ((M : ℝ) * Q) +
              Real.sqrt ((N : ℝ) * Q) + (Q : ℝ) ^ 2) ≤
            C * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
              (Q : ℝ) * Real.sqrt N + (Q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hbracket (le_of_lt hC)
        calc C * (Real.sqrt ((M : ℝ) * N) + Real.sqrt ((M : ℝ) * Q) +
                Real.sqrt ((N : ℝ) * Q) + (Q : ℝ) ^ 2) *
              Real.log x *
              Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
              Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2)
            = (C * (Real.sqrt ((M : ℝ) * N) + Real.sqrt ((M : ℝ) * Q) +
                Real.sqrt ((N : ℝ) * Q) + (Q : ℝ) ^ 2)) *
              (Real.log x *
                Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
                Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2)) := by ring
          _ ≤ (C * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
                (Q : ℝ) * Real.sqrt N + (Q : ℝ) ^ 2)) *
              (Real.log x *
                Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
                Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right hstep htail
          _ = C * (Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M +
                (Q : ℝ) * Real.sqrt N + (Q : ℝ) ^ 2) *
              Real.log x *
              Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
              Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2) := by ring

/-- **The corrected obligation is a theorem** — witness `C = 150`, the
explicit constant of `typeIICharacterSum_holds_QsqrtM` (Brief 61). A few
lines; no new mathematics. Unconditional: its only non-elementary input is
the machine-checked character large sieve. A general-sequence inequality,
not a distribution estimate; nothing about primes. -/
theorem typeIICharacterSumCorrected_holds : typeIICharacterSumCorrected_obligation := by
  refine ⟨150, by norm_num, fun M N x Q hM hN hx hQ f g hf hg => ?_⟩
  exact typeIICharacterSum_holds_QsqrtM M N x Q hM hN hx hQ f g hf hg

end PsiQ2
