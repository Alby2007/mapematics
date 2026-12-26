import PsiQ2.SophieGermain.LowerBound.IwaniecMain
import PsiQ2.SophieGermain.LowerBound.IwaniecSplit

/-!
# Iwaniec's sieve inequalities for the Sophie Germain sequence (Brief 107, WS3)

**Unconditional file.** For the sequence `a_n = #{p ≤ x : 2p + 1 = n}` on `[1, 4x + 1]` with the
density `δ(p) = 1/(p − 1)` and the main-term mass `X = Σ_{x ≤ n < 2x} 1/log(n + 1)`, this file
combines three results of earlier briefs:

* `siftedSum_le_box` / `siftedSum_ge_box` (Brief 105, notes §60.1): the sifted sum is at most
  `X·Σ_S λ⁺_box(S)∏δ + Σ_S λ⁺_box(S) r_S`, and at least the analogue with `λ⁻_box`;
* `boxUpperMain_le` / `boxLowerMain_ge` (this brief, `IwaniecMain.lean`): the main terms are
  at most `V(z)·(F(s) + E)` and at least `V(z)·(f(s) − E)`, `E = boxMainErr ε ε₁`;
* `boxedRemainder_eq_sum_bilinear` / `boxedRemainderLower_eq_sum_bilinear` (Brief 105,
  notes §60.2): the remainder is a sum over at most `(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}` signatures of bilinear
  forms with `IwaniecCoeff` coefficients at the lengths `lenM`, `lenN`.

**The dimension hypothesis for `δ`** (`hdim`) is an explicit premise, as for `rosserG_upper_le`:
`V(u) ⩽ (1 + ε₁)(log v / log u)·V(v)` for `1 < u ⩽ v`, `V(w) = ∏_{p ∈ P, p < w}(1 − δ p)`.
Nothing is assumed about the distribution of primes. The remainder is **not bounded** here: that
is the open `wellFactorableLevel_obligation` and its relatives. Both endpoints are inequalities
about a sieve with explicit weights; the upper one is an upper bound, and neither is a count of
Sophie Germain primes.
-/

namespace PsiQ2

namespace IwaniecSieve

open Finset IwaniecWeights IwaniecSplit IwaniecMain ChenMainTerms ChenPositiveCount WellFactorableHyp
open LinearSieve (siftedSum)
open LinearSieveMain (Vb)

theorem msLogWeightSum_nonneg (x : ℕ) : 0 ≤ msLogWeightSum x := by
  unfold msLogWeightSum
  exact sum_nonneg fun n _ => one_div_nonneg.mpr (Real.log_nonneg (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]))

theorem gInst_unit {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 0 ≤ gInst p ∧ gInst p < 1 := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hp.two_le.lt_of_ne (Ne.symm h2))
  unfold gInst
  constructor
  · exact one_div_nonneg.mpr (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

theorem seqA_nonneg (x n : ℕ) : 0 ≤ seqA x n := by unfold seqA; positivity

theorem two_le_ratio {D z : ℝ} (hz : 1 < z) (hzD : z ^ 2 ≤ D) :
    2 ≤ Real.log D / Real.log z := by
  have hlz : 0 < Real.log z := Real.log_pos hz
  rw [le_div_iff₀ hlz]
  have h := Real.log_le_log (by positivity) hzD
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-- **Iwaniec's upper sieve inequality for the sequence `2p + 1`** (WS3). With
`s = log D / log z` (`s ⩾ 2` follows from `z² ⩽ D`):
`S(a, P) ⩽ X·V(z)·(F(s) + E) + Σ_σ bilinearRemainder(…)`, `E = boxMainErr ε ε₁`, the sum over at
most `(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}` signatures whose coefficients are `IwaniecCoeff` at the lengths
`lenM`, `lenN`. The dimension hypothesis `hdim` is an explicit premise. The remainder is not
bounded here (`wellFactorableLevel_obligation` is open); this is an upper bound for a sifted
sum, not a count of Sophie Germain primes. -/
theorem iwaniecSieve_upper (x : ℕ) {z M N D ε e1 : ℝ} {P : Finset ℕ}
    (hD : 1 < D) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z) (hz : 1 < z) (hzD : z ^ 2 ≤ D)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N) (hu : gridPt D ε 0 ≤ z)
    (he1 : 0 ≤ e1) (he1' : e1 ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v →
      Vb P gInst u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P gInst v) :
    LinearSieve.siftedSum (seqA x) (NChen x) P ≤
        msLogWeightSum x * (Vb P gInst z *
          (LinearSieveFF.FF (Real.log D / Real.log z) + boxMainErr ε e1)) +
      ∑ σ ∈ sigSet D ε P, bilinearRemainder x (lenM D ε M) (lenN ε N)
        (coefA D ε M N P (lamUp D ε) σ) (coefB D ε M N P σ) ∧
    (∀ σ ∈ sigSet D ε P, IwaniecCoeff z (lenM D ε M) (coefA D ε M N P (lamUp D ε) σ) ∧
      IwaniecCoeff z (lenN ε N) (coefB D ε M N P σ)) ∧
    (sigSet D ε P).card ≤ (⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ := by
  have hPr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hδ : ∀ p ∈ P, 0 ≤ gInst p ∧ gInst p < 1 := fun p hp =>
    gInst_unit (hP p hp).1 (hP p hp).2.1
  have hPz : ∀ p ∈ P, (p : ℝ) < z := fun p hp => (hP p hp).2.2
  have hs := (two_le_ratio hz hzD)
  obtain ⟨hrem, hcoef, hcard⟩ := boxedRemainder_eq_sum_bilinear x hD hε (by linarith) hP hzD hM hN hMN
  have hbox := siftedSum_le_box hD hε (seqA x) (NChen x) (msLogWeightSum x) gInst hPr
    (fun n _ => seqA_nonneg x n)
  have hmain := boxUpperMain_le hD hε hε3 hPr hδ he1 he1' hdim hPz hz hu (by linarith)
  refine ⟨?_, hcoef, hcard⟩
  rw [← hrem]
  have := mul_le_mul_of_nonneg_left hmain (msLogWeightSum_nonneg x)
  linarith

/-- **Iwaniec's lower sieve inequality for the sequence `2p + 1`** (WS3), the twin of
`iwaniecSieve_upper`, with `f(s) − E` and the lower weights. -/
theorem iwaniecSieve_lower (x : ℕ) {z M N D ε e1 : ℝ} {P : Finset ℕ}
    (hD : 1 < D) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z) (hz : 1 < z) (hzD : z ^ 2 ≤ D)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N) (hu : gridPt D ε 0 ≤ z)
    (he1 : 0 ≤ e1) (he1' : e1 ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v →
      Vb P gInst u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P gInst v) :
    msLogWeightSum x * (Vb P gInst z *
          (LinearSieveFF.ff (Real.log D / Real.log z) - boxMainErr ε e1)) +
      ∑ σ ∈ sigSet D ε P, bilinearRemainder x (lenM D ε M) (lenN ε N)
        (coefA D ε M N P (lamLow D ε) σ) (coefB D ε M N P σ) ≤
      LinearSieve.siftedSum (seqA x) (NChen x) P ∧
    (∀ σ ∈ sigSet D ε P, IwaniecCoeff z (lenM D ε M) (coefA D ε M N P (lamLow D ε) σ) ∧
      IwaniecCoeff z (lenN ε N) (coefB D ε M N P σ)) ∧
    (sigSet D ε P).card ≤ (⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ := by
  have hPr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hδ : ∀ p ∈ P, 0 ≤ gInst p ∧ gInst p < 1 := fun p hp =>
    gInst_unit (hP p hp).1 (hP p hp).2.1
  have hPz : ∀ p ∈ P, (p : ℝ) < z := fun p hp => (hP p hp).2.2
  have hs := (two_le_ratio hz hzD)
  obtain ⟨hrem, hcoef, hcard⟩ :=
    boxedRemainderLower_eq_sum_bilinear x hD hε (by linarith) hP hzD hM hN hMN
  have hbox := siftedSum_ge_box hD hε (seqA x) (NChen x) (msLogWeightSum x) gInst hPr
    (fun n _ => seqA_nonneg x n)
  have hmain := boxLowerMain_ge hD hε hε3 hPr hδ he1 he1' hdim hPz hz hu hs
  refine ⟨?_, hcoef, hcard⟩
  rw [← hrem]
  have := mul_le_mul_of_nonneg_left hmain (msLogWeightSum_nonneg x)
  linarith

end IwaniecSieve

end PsiQ2
