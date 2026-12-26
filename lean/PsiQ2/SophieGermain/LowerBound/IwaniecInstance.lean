import PsiQ2.SophieGermain.LowerBound.IwaniecSieve
import PsiQ2.SophieGermain.LowerBound.ChenMainTermsGen
import PsiQ2.SophieGermain.LowerBound.ChenDyadic8

/-!
# Iwaniec's sieve for `{2p + 1}` with the small primes removed (Brief 108, WS1–WS3)

This file applies Brief 105–107's boxed sieve to the pre-sifted sequence `a' = smallSeq (seqA x) Q₀`,
`Q₀` the odd primes below `w`, over `P_large = {p ∈ P : w ⩽ p}`. The unconditional parts (the
coefficient algebra, the remainder identity) have no premises. The parts that bound the remainder
take the open `wellFactorableLevel_obligation θ` as an **explicit premise**; nothing here proves
it, claims a count, or is evidence for the Sophie Germain conjecture.
-/

namespace PsiQ2

namespace IwaniecInstance

open Finset IwaniecWeights IwaniecSplit IwaniecMain ChenMainTerms ChenPositiveCount
  WellFactorableHyp MertensPowerRange ChenParamsGen

/-! ### The coefficients `ã_k = s·a_{k/t}` for `t ∣ k` -/

/-- Absorbing a factor `t` into the `m` variable: `ã_k = s·a_{k/t}` if `t ∣ k`, else `0`. -/
noncomputable def shiftCoef (t : ℕ) (s : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if t ∣ k then s * a (k / t) else 0

/-- `shiftCoef` keeps Iwaniec's coefficient conditions, at the length `t·Lm`, when `t` is
squarefree with odd prime factors below `z` and coprime to every `m` in the support. -/
theorem shiftCoef_iwaniecCoeff {z : ℝ} {Lm M' t : ℕ} {s : ℝ} {a : ℕ → ℝ}
    (ha : IwaniecCoeff z Lm a) (hs : |s| ≤ 1) (ht : 1 ≤ t) (htsq : Squarefree t)
    (htp : ∀ q : ℕ, q.Prime → q ∣ t → q ≠ 2 ∧ (q : ℝ) < z)
    (hcop : ∀ m, a m ≠ 0 → Nat.Coprime t m) (hM : t * Lm ≤ M') :
    IwaniecCoeff z M' (shiftCoef t s a) := by
  intro k
  unfold shiftCoef
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    have ht0 : 0 < t := ht
    rw [Nat.mul_div_cancel_left m ht0]
    refine ⟨?_, fun hne => ?_⟩
    · calc |s * a m| = |s| * |a m| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hs (ha m).1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · have ham : a m ≠ 0 := fun h => hne (by rw [h, mul_zero])
      obtain ⟨hm1, hmL, hmsq, hmp⟩ := (ha m).2 ham
      have hc := hcop m ham
      refine ⟨Nat.mul_pos ht0 hm1, ?_, Nat.squarefree_mul_iff.mpr ⟨hc, htsq, hmsq⟩, ?_⟩
      · calc t * m < t * Lm := Nat.mul_lt_mul_of_pos_left hmL ht0
          _ ≤ M' := hM
      · intro q hq hqd
        rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
        · exact htp q hq h
        · exact hmp q hq h
  · exact ⟨by simp, fun h => (h rfl).elim⟩

/-! ### Supports of the coefficients of Brief 105 -/

theorem coefA_support {D ε M N : ℝ} {P : Finset ℕ} {Λ : Multiset ℕ → Finset ℕ → ℝ}
    {σ : Multiset ℕ} {m : ℕ} (h : coefA D ε M N P Λ σ m ≠ 0) :
    ∃ S ∈ P.powerset, m = ∏ p ∈ S, p := by
  unfold coefA at h
  obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨S, hS, ?_⟩
  by_contra hm
  exact hne (if_neg hm)

theorem coefB_support {D ε M N : ℝ} {P : Finset ℕ} {σ : Multiset ℕ} {n : ℕ}
    (h : coefB D ε M N P σ n ≠ 0) :
    ∃ B ∈ (largePart D ε P).powerset, n = ∏ p ∈ B, p := by
  unfold coefB at h
  obtain ⟨B, hB, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨B, hB, ?_⟩
  by_contra hn
  exact hne (if_neg hn)

/-- Every prime factor of a product of primes of `P` is at least `w`, if every prime of `P` is. -/
theorem primeFactor_ge {P S : Finset ℕ} {w : ℝ} (hP : ∀ p ∈ P, p.Prime ∧ w ≤ (p : ℝ))
    (hS : S ⊆ P) {q : ℕ} (hq : q.Prime) (hqd : q ∣ ∏ p ∈ S, p) : w ≤ (q : ℝ) := by
  obtain ⟨p, hpS, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqd
  have hpp := (hP p (hS hpS)).1
  have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp
  rw [this]
  exact (hP p (hS hpS)).2

theorem coprime_of_lt_ge {t m : ℕ} {w : ℝ} (ht : ∀ q : ℕ, q.Prime → q ∣ t → (q : ℝ) < w)
    (hm : ∀ q : ℕ, q.Prime → q ∣ m → w ≤ (q : ℝ)) : Nat.Coprime t m :=
  Nat.coprime_of_dvd fun q hq h1 h2 => absurd (hm q hq h2) (not_le.mpr (ht q hq h1))

/-! ### The bilinear form with `t` absorbed into `m` -/

/-- The bilinear form with the coefficient `shiftCoef t s a` over the longer ranges is `s` times
the form of `a`, `b` against `R(t·m·n)`: the coefficients vanish outside the original ranges, and
`Coprime (t m) n ↔ Coprime m n` where `b n ≠ 0`, since then `n` is coprime to `t`. -/
theorem bilinear_shift (R : ℕ → ℝ) {Lm Ln M' N' t : ℕ} (s : ℝ) (a b : ℕ → ℝ) (ht : 1 ≤ t)
    (ha : ∀ m, a m ≠ 0 → m < Lm) (hb : ∀ n, b n ≠ 0 → n < Ln)
    (hcopT : ∀ n, b n ≠ 0 → Nat.Coprime t n) (hM : t * Lm ≤ M') (hN : Ln ≤ N') :
    ∑ k ∈ range M', ∑ n ∈ (range N').filter (fun n => Nat.Coprime k n),
        shiftCoef t s a k * b n * R (k * n) =
      s * ∑ m ∈ range Lm, ∑ n ∈ (range Ln).filter (fun n => Nat.Coprime m n),
        a m * b n * R (t * m * n) := by
  have ht0 : 0 < t := ht
  -- the inner sum over `n`, as a sum over a range with a conditional
  have hinner : ∀ (k : ℕ) (c : ℕ → ℝ) (L : ℕ), (∀ n, b n ≠ 0 → n < L) →
      ∑ n ∈ (range L).filter (fun n => Nat.Coprime k n), c n * b n * R (k * n) =
        ∑ n ∈ range L, if Nat.Coprime k n then c n * b n * R (k * n) else 0 := by
    intro k c L _
    rw [sum_filter]
  set G : ℕ → ℝ := fun k => ∑ n ∈ range N',
    if Nat.Coprime k n then shiftCoef t s a k * b n * R (k * n) else 0 with hG
  have hLHS : ∑ k ∈ range M', ∑ n ∈ (range N').filter (fun n => Nat.Coprime k n),
      shiftCoef t s a k * b n * R (k * n) = ∑ k ∈ range M', G k := by
    refine sum_congr rfl fun k _ => ?_
    rw [sum_filter]
  rw [hLHS]
  -- reduce to the image of `m ↦ t m`
  have himg : (range Lm).image (fun m => t * m) ⊆ range M' := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    have := mem_range.mp hm
    exact mem_range.mpr (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left this ht0) hM)
  have hzero : ∀ k ∈ range M', k ∉ (range Lm).image (fun m => t * m) → G k = 0 := by
    intro k _ hk
    refine sum_eq_zero fun n _ => ?_
    by_cases hd : t ∣ k
    · obtain ⟨m, rfl⟩ := hd
      have : a m = 0 := by
        by_contra hne
        exact hk (mem_image.mpr ⟨m, mem_range.mpr (ha m hne), rfl⟩)
      unfold shiftCoef
      rw [if_pos (dvd_mul_right t m), Nat.mul_div_cancel_left m ht0, this]
      simp
    · unfold shiftCoef
      rw [if_neg hd]
      simp
  rw [← sum_subset himg hzero, sum_image (fun m _ m' _ h => Nat.eq_of_mul_eq_mul_left ht0 h)]
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have hsh : shiftCoef t s a (t * m) = s * a m := by
    unfold shiftCoef
    rw [if_pos (dvd_mul_right t m), Nat.mul_div_cancel_left m ht0]
  rw [hG]
  simp only [hsh]
  rw [sum_filter, mul_sum]
  have hsub : range Ln ⊆ range N' := range_subset_range.mpr hN
  have hout : ∀ n ∈ range N', n ∉ range Ln →
      (if Nat.Coprime (t * m) n then s * a m * b n * R (t * m * n) else 0) = 0 := by
    intro n _ hn
    have : b n = 0 := by
      by_contra hne
      exact hn (mem_range.mpr (hb n hne))
    rw [this]; simp
  rw [← sum_subset hsub hout]
  refine sum_congr rfl fun n _ => ?_
  by_cases hbn : b n = 0
  · simp [hbn]
  · have hcp : Nat.Coprime (t * m) n ↔ Nat.Coprime m n := by
      rw [Nat.coprime_mul_iff_left]
      exact ⟨fun h => h.2, fun h => ⟨hcopT n hbn, h⟩⟩
    by_cases hc : Nat.Coprime m n
    · rw [if_pos (hcp.mpr hc), if_pos hc]; ring
    · rw [if_neg (fun h => hc (hcp.mp h)), if_neg hc]; ring

/-! ### The remainder of the pre-sifted sequence -/

open LinearSieveProof (smallSeq)

/-- **The Axiom 1 identity for `a' = smallSeq (seqA x) Q₀`** (E1 of Brief 82, specialised to the
instance): for a set `S` of primes disjoint from the removed primes `Q₀`,
`r'_S = Σ_{T ⊆ Q₀} (−1)^{|T|} r(∏S·∏T)`, with `r = msRemainder x`. -/
theorem remainder_presift (x : ℕ) {Q₀ S : Finset ℕ} (hQ : ∀ p ∈ Q₀, p.Prime)
    (hS : ∀ p ∈ S, p.Prime) (hdis : Disjoint S Q₀) :
    LinearSieve.sieveRemainder (smallSeq (seqA x) Q₀) (NChen x)
        (msLogWeightSum x * LinearSieve.sieveV gInst Q₀) gInst S =
      ∑ T ∈ Q₀.powerset, (-1 : ℝ) ^ T.card *
        msRemainder x ((∏ p ∈ S, p) * ∏ p ∈ T, p) := by
  rw [LinearSieveProof.sieveRemainder_smallSeq (seqA x) (NChen x) (msLogWeightSum x) gInst Q₀ S hQ
    hS hdis]
  refine sum_congr rfl fun T hT => ?_
  have hTQ : T ⊆ Q₀ := mem_powerset.mp hT
  have hdT : Disjoint S T := Finset.disjoint_of_subset_right hTQ hdis
  rw [sieveRemainder_seqA x (S ∪ T) (fun q hq => by
    rcases mem_union.mp hq with h | h
    exacts [hS q h, hQ q (hTQ h)]), prod_union hdT]

/-- `a'` is nonnegative on `[1, N]`. -/
theorem presift_nonneg (x : ℕ) (Q₀ : Finset ℕ) :
    ∀ n ∈ Icc 1 (NChen x), 0 ≤ smallSeq (seqA x) Q₀ n :=
  LinearSieveProof.smallSeq_nonneg (fun n _ => PsiQ2.IwaniecSieve.seqA_nonneg x n) Q₀

/-! ### The boxed remainder of the pre-sifted sequence -/

/-- Every prime factor of a product of primes of `T` is below `w` if every prime of `T` is. -/
theorem primeFactor_lt {T : Finset ℕ} {w : ℝ} (hT : ∀ p ∈ T, p.Prime ∧ (p : ℝ) < w)
    {q : ℕ} (hq : q.Prime) (hqd : q ∣ ∏ p ∈ T, p) : (q : ℝ) < w := by
  obtain ⟨p, hpT, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqd
  have : q = p := (Nat.prime_dvd_prime_iff_eq hq (hT p hpT).1).mp hqp
  rw [this]
  exact (hT p hpT).2

/-- **The boxed lower remainder of `a' = smallSeq (seqA x) Q₀` over `P_large`** is a sum over the
signatures `σ` and the subsets `T ⊆ Q₀` of bilinear forms, with the factor `∏T` absorbed into the
`m` variable by `shiftCoef`, at the lengths `(∏Q₀)·lenM` and `lenN`; each coefficient is an
`IwaniecCoeff`, and `σ` ranges over at most `(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}` signatures. Unconditional. -/
theorem presift_remainder_eq (x : ℕ) {z w M N D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {PL Q₀ : Finset ℕ} (hPL : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z ∧ w ≤ (p : ℝ))
    (hQ : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < w) (hwz : w ≤ z) (hzD : z ^ 2 ≤ D)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N) :
    (∑ S ∈ PL.powerset, boxLowerW D ε S *
        LinearSieve.sieveRemainder (smallSeq (seqA x) Q₀) (NChen x)
          (msLogWeightSum x * LinearSieve.sieveV gInst Q₀) gInst S =
      ∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset,
        bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε M) (lenN ε N)
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ))
          (coefB D ε M N PL σ)) ∧
    (∀ σ ∈ sigSet D ε PL, ∀ T ∈ Q₀.powerset,
      IwaniecCoeff z ((∏ p ∈ Q₀, p) * lenM D ε M)
        (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ)) ∧
      IwaniecCoeff z (lenN ε N) (coefB D ε M N PL σ)) ∧
    (sigSet D ε PL).card ≤ (⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ := by
  have hPLz : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z := fun p hp =>
    ⟨(hPL p hp).1, (hPL p hp).2.1, (hPL p hp).2.2.1⟩
  have hPLw : ∀ p ∈ PL, p.Prime ∧ w ≤ (p : ℝ) := fun p hp =>
    ⟨(hPL p hp).1, (hPL p hp).2.2.2⟩
  have hPr : ∀ p ∈ PL, p.Prime := fun p hp => (hPL p hp).1
  have hQr : ∀ p ∈ Q₀, p.Prime := fun p hp => (hQ p hp).1
  have hdis : Disjoint PL Q₀ := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact absurd (hPL p hp).2.2.2 (not_le.mpr (hQ p hq).2.2)
  obtain ⟨hc, hd⟩ := lamLow_props hD hε hε1 (sq_le_of_lt hPLz hzD)
  have hQz : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z := fun p hp =>
    ⟨(hQ p hp).1, (hQ p hp).2.1, lt_of_lt_of_le (hQ p hp).2.2 hwz⟩
  -- the coefficient facts, for each signature
  have hA : ∀ σ ∈ sigSet D ε PL,
      IwaniecCoeff z (lenM D ε M) (coefA D ε M N PL (lamLow D ε) σ) := fun σ hσ =>
    coefA_iwaniecCoeff hD hε hPLz hM hN hMN _ (abs_lamLow_le D ε) hd (sigC2_of_mem_sigSet hσ)
  have hB : ∀ σ ∈ sigSet D ε PL, IwaniecCoeff z (lenN ε N) (coefB D ε M N PL σ) := fun σ hσ =>
    coefB_iwaniecCoeff hD hε hPLz hM hN hMN (sigC2_of_mem_sigSet hσ)
  -- coprimality of `t = ∏T` to the supports
  have hcopA : ∀ σ T, T ⊆ Q₀ → ∀ m, coefA D ε M N PL (lamLow D ε) σ m ≠ 0 →
      Nat.Coprime (∏ p ∈ T, p) m := by
    intro σ T hT m hm
    obtain ⟨S, hS, rfl⟩ := coefA_support hm
    exact coprime_of_lt_ge
      (fun q hq hqd => primeFactor_lt (fun p hp => ⟨hQr p (hT hp), (hQ p (hT hp)).2.2⟩) hq hqd)
      (fun q hq hqd => primeFactor_ge hPLw (mem_powerset.mp hS) hq hqd)
  have hcopB : ∀ σ T, T ⊆ Q₀ → ∀ n, coefB D ε M N PL σ n ≠ 0 →
      Nat.Coprime (∏ p ∈ T, p) n := by
    intro σ T hT n hn
    obtain ⟨B, hB', rfl⟩ := coefB_support hn
    have hBP : B ⊆ PL := fun p hp => (mem_filter.mp ((mem_powerset.mp hB') hp)).1
    exact coprime_of_lt_ge
      (fun q hq hqd => primeFactor_lt (fun p hp => ⟨hQr p (hT hp), (hQ p (hT hp)).2.2⟩) hq hqd)
      (fun q hq hqd => primeFactor_ge hPLw hBP hq hqd)
  have hTle : ∀ T ⊆ Q₀, ∏ p ∈ T, p ≤ ∏ p ∈ Q₀, p := fun T hT =>
    Nat.le_of_dvd (prod_pos fun p hp => (hQr p hp).pos) (prod_dvd_prod_of_subset _ _ _ hT)
  have hshift : ∀ σ ∈ sigSet D ε PL, ∀ T ∈ Q₀.powerset,
      IwaniecCoeff z ((∏ p ∈ Q₀, p) * lenM D ε M)
        (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ)) := by
    intro σ hσ T hT
    have hT' := mem_powerset.mp hT
    obtain ⟨h1, hsq, hfac⟩ := IwaniecSplit.prod_primes_props (fun p hp => hQz p (hT' hp))
    refine shiftCoef_iwaniecCoeff (hA σ hσ) (by rw [abs_pow, abs_neg, abs_one, one_pow]) h1 hsq
      (fun q hq hqd => hfac q hq hqd) (hcopA σ T hT') ?_
    exact Nat.mul_le_mul_right _ (hTle T hT')
  refine ⟨?_, fun σ hσ T hT => ⟨hshift σ hσ T hT, hB σ hσ⟩, card_sigSet_le hD hε PL⟩
  -- the remainder identity
  have hrem : ∀ S ∈ PL.powerset,
      LinearSieve.sieveRemainder (smallSeq (seqA x) Q₀) (NChen x)
          (msLogWeightSum x * LinearSieve.sieveV gInst Q₀) gInst S =
        ∑ T ∈ Q₀.powerset, (-1 : ℝ) ^ T.card * msRemainder x ((∏ p ∈ S, p) * ∏ p ∈ T, p) := by
    intro S hS
    have hSP := mem_powerset.mp hS
    exact remainder_presift x hQr (fun p hp => hPr p (hSP hp))
      (Finset.disjoint_of_subset_left hSP hdis)
  rw [sum_congr rfl fun S hS => by rw [hrem S hS]]
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [sum_comm (s := sigSet D ε PL)]
  refine sum_congr rfl fun T hT => ?_
  have hT' := mem_powerset.mp hT
  have hgen := boxRemainder_eq_sum_bilinear_gen hD hε hPr hM hN hMN (lamLow D ε) hc hd
    (fun d => msRemainder x (d * ∏ p ∈ T, p))
  have hL : ∑ S ∈ PL.powerset, boxLowerW D ε S *
        ((-1 : ℝ) ^ T.card * msRemainder x ((∏ p ∈ S, p) * ∏ p ∈ T, p)) =
      (-1 : ℝ) ^ T.card * ∑ S ∈ PL.powerset, boxLowerW D ε S *
        msRemainder x ((∏ p ∈ S, p) * ∏ p ∈ T, p) := by
    rw [mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [hL]
  have hgen' : ∑ S ∈ PL.powerset, boxLowerW D ε S * msRemainder x ((∏ p ∈ S, p) * ∏ p ∈ T, p) =
      ∑ σ ∈ sigSet D ε PL, ∑ m ∈ range (lenM D ε M),
        ∑ n ∈ (range (lenN ε N)).filter (fun n => Nat.Coprime m n),
          coefA D ε M N PL (lamLow D ε) σ m * coefB D ε M N PL σ n *
            msRemainder x (m * n * ∏ p ∈ T, p) := hgen
  rw [hgen', mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  obtain ⟨h1, -, -⟩ := IwaniecSplit.prod_primes_props (fun p hp => hQz p (hT' hp))
  have hbs := bilinear_shift (msRemainder x) (Lm := lenM D ε M) (Ln := lenN ε N)
    (M' := (∏ p ∈ Q₀, p) * lenM D ε M) (N' := lenN ε N) ((-1 : ℝ) ^ T.card)
    (coefA D ε M N PL (lamLow D ε) σ) (coefB D ε M N PL σ) h1
    (fun m hm => ((hA σ hσ m).2 hm).2.1) (fun n hn => ((hB σ hσ n).2 hn).2.1)
    (hcopB σ T hT') (Nat.mul_le_mul_right _ (hTle T hT')) le_rfl
  unfold bilinearRemainder
  rw [hbs]
  congr 1
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [mul_comm (m * n) (∏ p ∈ T, p), mul_assoc (∏ p ∈ T, p) m n]

/-! ### The dimension hypothesis on `P_large`, and the boxed sieve for `a'` -/

open LinearSieveMain (Vb)

/-- **The dimension hypothesis on `P_large`** (WS1): for a set `PL` of odd primes, all `⩾ w` with
`log w = 1 + 6·dimConst/ε₁`, `Vb PL (u) ⩽ (1 + ε₁)(log v/log u)·Vb PL (v)` for `1 < u ⩽ v`.
From Brief 82's `hdim_of_axiom2` and the Mertens-type `axiom2_inst`. Unconditional. -/
theorem hdim_large_inst {P PL : Finset ℕ} {ε₁ w : ℝ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hε0 : 0 < ε₁) (hε1 : ε₁ ≤ 1) (hw : Real.log w = 1 + 6 * MertensTwoSided.dimConst / ε₁)
    (hw0 : 0 < w) (hPL : PL ⊆ P) (hw₁ : ∀ p ∈ PL, w ≤ (p : ℝ)) :
    ∀ u v, 1 < u → u ≤ v →
      Vb PL gInst u ≤ (1 + ε₁) * (Real.log v / Real.log u) * Vb PL gInst v :=
  LinearSieveProof.hdim_of_axiom2 (fun p hp => IwaniecSieve.gInst_unit (hP p hp).1 (hP p hp).2)
    MertensTwoSided.dimConst_pos.le hε0 hε1 hw hw0
    (fun y₁ y₂ h1 h12 => axiom2_inst P hP y₁ y₂ h1 h12) hPL hw₁

/-- **Iwaniec's lower sieve inequality for the pre-sifted sequence** (WS1). With
`Q₀` the odd primes below `w`, `PL` the odd primes in `[w, z)`, `s = log D / log z`
(`s ⩾ 2` from `z² ⩽ D`) and `E = boxMainErr ε e1`:
`X₁·V(Q₀)·(V(PL; z)(f(s) − E)) + Σ_σ Σ_{T⊆Q₀} bilinearRemainder(…) ⩽ S(2p+1; Q₀ ∪ PL)`,
the bilinear forms having `IwaniecCoeff` coefficients at the lengths `(∏Q₀)·lenM`, `lenN`.
The dimension hypothesis on `PL` is an explicit premise. The remainder is not bounded here
(`wellFactorableLevel_obligation` is open); a lower bound for a sifted sum, not a count. -/
theorem presift_sieve_lower (x : ℕ) {z w M N D ε e1 : ℝ} {PL Q₀ : Finset ℕ}
    (hD : 1 < D) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hPL : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z ∧ w ≤ (p : ℝ))
    (hQ : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < w) (hwz : w ≤ z)
    (hz : 1 < z) (hzD : z ^ 2 ≤ D) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N)
    (hu : gridPt D ε 0 ≤ z) (he1 : 0 ≤ e1) (he1' : e1 ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v →
      Vb PL gInst u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb PL gInst v) :
    msLogWeightSum x * LinearSieve.sieveV gInst Q₀ *
          (Vb PL gInst z * (LinearSieveFF.ff (Real.log D / Real.log z) - boxMainErr ε e1)) +
      ∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset,
        bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε M) (lenN ε N)
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ))
          (coefB D ε M N PL σ) ≤
      LinearSieve.siftedSum (seqA x) (NChen x) (Q₀ ∪ PL) := by
  have hPr : ∀ p ∈ PL, p.Prime := fun p hp => (hPL p hp).1
  have hδ : ∀ p ∈ PL, 0 ≤ gInst p ∧ gInst p < 1 := fun p hp =>
    IwaniecSieve.gInst_unit (hPL p hp).1 (hPL p hp).2.1
  have hPz : ∀ p ∈ PL, (p : ℝ) < z := fun p hp => (hPL p hp).2.2.1
  have hs := IwaniecSieve.two_le_ratio hz hzD
  have hQδ : ∀ p ∈ Q₀, 0 ≤ gInst p ∧ gInst p < 1 := fun p hp =>
    IwaniecSieve.gInst_unit (hQ p hp).1 (hQ p hp).2.1
  have hVQ := LinearSieveProof.sieveV_pos hQδ
  have hX := IwaniecSieve.msLogWeightSum_nonneg x
  have hbox := siftedSum_ge_box hD hε (smallSeq (seqA x) Q₀) (NChen x)
    (msLogWeightSum x * LinearSieve.sieveV gInst Q₀) gInst hPr (presift_nonneg x Q₀)
  have hmain := boxLowerMain_ge hD hε hε3 hPr hδ he1 he1' hdim hPz hz hu hs
  have hrem := (presift_remainder_eq x hD hε (by linarith) hPL hQ hwz hzD hM hN hMN).1
  rw [LinearSieveProof.siftedSum_smallSeq] at hbox
  rw [← hrem]
  have := mul_le_mul_of_nonneg_left hmain (mul_nonneg hX hVQ.le)
  linarith

/-! ### WS2: lengths, monotonicity, and the choice of `ε` -/

/-- `IwaniecCoeff` is monotone in the length. -/
theorem iwaniecCoeff_mono {z : ℝ} {M M' : ℕ} {a : ℕ → ℝ} (h : IwaniecCoeff z M a)
    (hM : M ≤ M') : IwaniecCoeff z M' a := fun m =>
  ⟨(h m).1, fun hne =>
    let ⟨h1, h2, h3, h4⟩ := (h m).2 hne
    ⟨h1, lt_of_lt_of_le h2 hM, h3, h4⟩⟩

/-- A bilinear form over longer ranges equals the form over the supports' ranges, when the
coefficients vanish beyond them. -/
theorem bilinearRemainder_extend (x : ℕ) {M M' N N' : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ m, a m ≠ 0 → m < M) (hb : ∀ n, b n ≠ 0 → n < N) (hM : M ≤ M') (hN : N ≤ N') :
    bilinearRemainder x M' N' a b = bilinearRemainder x M N a b := by
  unfold bilinearRemainder
  have hinner : ∀ m : ℕ, ∑ n ∈ (range N').filter (fun n => Nat.Coprime m n),
      a m * b n * msRemainder x (m * n) =
      ∑ n ∈ (range N).filter (fun n => Nat.Coprime m n), a m * b n * msRemainder x (m * n) := by
    intro m
    symm
    refine sum_subset (filter_subset_filter _ (range_subset_range.mpr hN)) fun n hn hn' => ?_
    have : b n = 0 := by
      by_contra hne
      exact hn' (mem_filter.mpr ⟨mem_range.mpr (hb n hne), (mem_filter.mp hn).2⟩)
    rw [this]; simp
  rw [sum_congr rfl fun m _ => hinner m]
  symm
  refine sum_subset (range_subset_range.mpr hM) fun m hm hm' => ?_
  have : a m = 0 := by
    by_contra hne
    exact hm' (mem_range.mpr (ha m hne))
  refine sum_eq_zero fun n _ => ?_
  rw [this]; simp

/-- **`boxMainError_small` with a cap on `ε`**: the same statement, with `ε ⩽ c` for any `c > 0`
(the proof of `boxMainError_small` with `ε` replaced by `min(ε, c)`). -/
theorem boxMainError_small_cap {η₀ c : ℝ} (hη₀ : 0 < η₀) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 3 ∧ ε ≤ c ∧ ∃ e10 : ℝ, 0 < e10 ∧ e10 ≤ 1 / 150 ∧
      ∀ e1 : ℝ, 0 ≤ e1 → e1 ≤ e10 → boxMainErr ε e1 ≤ η₀ := by
  have hc0 := LinearSieveFF.cDecay_pos
  set A : ℝ := 8 + 1440 * LinearSieveFF.cDecay with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  set ε : ℝ := min (min (1 / 3) c) (η₀ / (2 * A)) with hε
  have hε0 : 0 < ε := lt_min (lt_min (by norm_num) hc) (by positivity)
  have hε3 : ε ≤ 1 / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hεc : ε ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have hεA : ε ≤ η₀ / (2 * A) := min_le_right _ _
  have hAε : A * ε ≤ η₀ / 2 := by
    calc A * ε ≤ A * (η₀ / (2 * A)) := mul_le_mul_of_nonneg_left hεA hA0.le
      _ = η₀ / 2 := by field_simp
  set M : ℝ := 29600 + 16 / ε ^ 6 + 118400 / ε ^ 4 with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨ε, hε0, hε3, hεc, min (1 / 150) (η₀ / 2 / M), lt_min (by norm_num) (by positivity),
    min_le_left _ _, fun e1 he1 he1' => ?_⟩
  have h1 : e1 ≤ η₀ / 2 / M := he1'.trans (min_le_right _ _)
  have h2 : e1 * M ≤ η₀ / 2 := by
    calc e1 * M ≤ η₀ / 2 / M * M := mul_le_mul_of_nonneg_right h1 hM0.le
      _ = η₀ / 2 := by field_simp
  have h3 : 8 * ε + 1440 * LinearSieveFF.cDecay * ε ^ 2 ≤ A * ε := by
    rw [hA]
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1440 * LinearSieveFF.cDecay)]
  unfold boxMainErr
  linarith

/-- **The exponent split** (WS2): real numbers `m₁, n₁ ⩾ 0` with `m₁ + n₁ = θ'`,
`θ'ε + m₁(1+η) ⩽ μ − κ` and `n₁(1+η) ⩽ ν − κ'`, provided the sum of the slacks fits. -/
theorem exists_split_exponents {θ' ε η μ ν κ κ' : ℝ} (hθ : 0 < θ') (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hν : κ' ≤ ν) (hμ : κ + θ' * ε ≤ μ)
    (hsum : κ + κ' + θ' * (ε + η) ≤ μ + ν - θ') :
    ∃ m₁ n₁ : ℝ, 0 ≤ m₁ ∧ 0 ≤ n₁ ∧ m₁ + n₁ = θ' ∧ θ' * ε + m₁ * (1 + η) ≤ μ - κ ∧
      n₁ * (1 + η) ≤ ν - κ' := by
  have h1η : 0 < 1 + η := by linarith
  set u : ℝ := (μ - κ - θ' * ε) / (1 + η) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) h1η.le
  have hu1 : u * (1 + η) = μ - κ - θ' * ε := by rw [hu]; field_simp
  refine ⟨min θ' u, θ' - min θ' u, le_min hθ.le hu0, by linarith [min_le_left θ' u], by ring, ?_, ?_⟩
  · have : min θ' u * (1 + η) ≤ u * (1 + η) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) h1η.le
    linarith
  · rcases le_total θ' u with h | h
    · rw [min_eq_left h]; simp; linarith
    · rw [min_eq_right h]
      have : (θ' - u) * (1 + η) = θ' * (1 + η) - (μ - κ - θ' * ε) := by rw [sub_mul, hu1]
      rw [this]; nlinarith

/-! ### WS2: the lengths at `D = x^θ'`, `M = x^m₁`, `N = x^n₁` -/

open Filter in
/-- The length bounds: `lenM ⩽ D^ε M^{1+η} + 1` and `lenN ⩽ N^{1+η} + 1`. -/
theorem lenM_le_real {D ε M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) :
    (lenM D ε M : ℝ) ≤ D ^ ε * M ^ (1 + eta ε) + 1 := by
  unfold lenM
  push_cast
  have := Nat.floor_le (mul_nonneg (Real.rpow_nonneg hD ε) (Real.rpow_nonneg hM (1 + eta ε)))
  linarith

theorem lenN_le_real {ε N : ℝ} (hN : 0 ≤ N) : (lenN ε N : ℝ) ≤ N ^ (1 + eta ε) + 1 := by
  unfold lenN
  push_cast
  have := Nat.floor_le (Real.rpow_nonneg hN (1 + eta ε))
  linarith

theorem lenM_pow_le (x : ℕ) (hx : 1 ≤ x) (θ' m₁ ε : ℝ) :
    (lenM ((x : ℝ) ^ θ') ε ((x : ℝ) ^ m₁) : ℝ) ≤
      (x : ℝ) ^ (θ' * ε + m₁ * (1 + eta ε)) + 1 := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hxp : (0 : ℝ) < x := by exact_mod_cast hx
  refine (lenM_le_real (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hx0 _)).trans ?_
  rw [← Real.rpow_mul hx0, ← Real.rpow_mul hx0, ← Real.rpow_add hxp]

theorem lenN_pow_le (x : ℕ) (hx : 1 ≤ x) (n₁ ε : ℝ) :
    (lenN ε ((x : ℝ) ^ n₁) : ℝ) ≤ (x : ℝ) ^ (n₁ * (1 + eta ε)) + 1 := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  refine (lenN_le_real (Real.rpow_nonneg hx0 _)).trans ?_
  rw [← Real.rpow_mul hx0]

open Filter in
/-- For `c ⩾ 1`, `a ⩽ μ − κ`, `0 < κ ⩽ μ`: eventually `c·(x^a + 1) ⩽ x^μ`. -/
theorem eventually_len_le {c a μ κ : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) (hκμ : κ ≤ μ)
    (ha : a ≤ μ - κ) : ∀ᶠ x : ℕ in atTop, c * ((x : ℝ) ^ a + 1) ≤ (x : ℝ) ^ μ := by
  have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (2 * c), eventually_ge_atTop 1] with x hx hx1
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hxp : (0 : ℝ) < x := by linarith
  have hy1 : (1 : ℝ) ≤ (x : ℝ) ^ (μ - κ) := Real.one_le_rpow hx1r (by linarith)
  have hay : (x : ℝ) ^ a ≤ (x : ℝ) ^ (μ - κ) := Real.rpow_le_rpow_of_exponent_le hx1r ha
  have hxm : (x : ℝ) ^ μ = (x : ℝ) ^ κ * (x : ℝ) ^ (μ - κ) := by
    rw [← Real.rpow_add hxp]; congr 1; ring
  rw [hxm]
  nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0 : ℝ) ≤ (x : ℝ) ^ (μ - κ))]

/-! ### WS3: the remainder bounded by `H` -/

/-- **The remainder of the pre-sifted boxed sieve, bounded by `H`** (WS3): given the bound `B` of
`wellFactorableLevel_obligation` at the lengths `splitM x μ`, `splitN x θ ε_H μ` (hypothesis
`hHx`, the instance of `H` at this `x` and `z`; `H` is **not** assumed in this file), and the
lengths fitting (`(∏Q₀)·lenM ⩽ splitM`, `lenN ⩽ splitN`), the sum of the bilinear forms is at most
`(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}·2^{|Q₀|}·B`. -/
theorem presift_remainder_le (x : ℕ) {z w M N D ε : ℝ} {PL Q₀ : Finset ℕ} {Mh Nh : ℕ} {B : ℝ}
    (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hPL : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z ∧ w ≤ (p : ℝ))
    (hQ : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < w) (hwz : w ≤ z) (hzD : z ^ 2 ≤ D)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N)
    (hlenM : (∏ p ∈ Q₀, p) * lenM D ε M ≤ Mh) (hlenN : lenN ε N ≤ Nh) (hB : 0 ≤ B)
    (hHx : ∀ a b : ℕ → ℝ, IwaniecCoeff z Mh a → IwaniecCoeff z Nh b →
      |bilinearRemainder x Mh Nh a b| ≤ B) :
    |∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset,
        bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε M) (lenN ε N)
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ))
          (coefB D ε M N PL σ)| ≤
      ((⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ : ℕ) * (2 ^ Q₀.card : ℕ) * B := by
  obtain ⟨-, hcoef, hcard⟩ := presift_remainder_eq x hD hε hε1 hPL hQ hwz hzD hM hN hMN
  have hterm : ∀ σ ∈ sigSet D ε PL, ∀ T ∈ Q₀.powerset,
      |bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε M) (lenN ε N)
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card) (coefA D ε M N PL (lamLow D ε) σ))
          (coefB D ε M N PL σ)| ≤ B := by
    intro σ hσ T hT
    obtain ⟨ha, hb⟩ := hcoef σ hσ T hT
    rw [bilinearRemainder_extend x (M := (∏ p ∈ Q₀, p) * lenM D ε M) (N := lenN ε N)
      (M' := Mh) (N' := Nh) (fun m hm => ((ha m).2 hm).2.1) (fun n hn => ((hb n).2 hn).2.1)
      hlenM hlenN |>.symm]
    exact hHx _ _ (iwaniecCoeff_mono ha hlenM) (iwaniecCoeff_mono hb hlenN)
  calc _ ≤ ∑ σ ∈ sigSet D ε PL, |∑ T ∈ Q₀.powerset, _| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset, B := by
        refine sum_le_sum fun σ hσ => (abs_sum_le_sum_abs _ _).trans ?_
        exact sum_le_sum fun T hT => hterm σ hσ T hT
    _ = ((sigSet D ε PL).card : ℝ) * ((2 ^ Q₀.card : ℕ) : ℝ) * B := by
        simp only [sum_const, card_powerset, nsmul_eq_mul]
        push_cast; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hB
        exact_mod_cast hcard

/-! ### WS2/WS3: the eventual statements -/

open Filter in
/-- **The lengths fit `H`'s lengths** (WS2): for `D = x^θ'`, `M = x^m₁`, `N = x^n₁` with the
exponent inequalities of `exists_split_exponents` (strict slack `κ, κ' > 0`), eventually
`cw·lenM ⩽ splitM x μ` and `lenN ⩽ splitN x θ ε_H μ`. -/
theorem eventually_lengths (cw : ℕ) (hcw : 1 ≤ cw) {θ θ' m₁ n₁ ε μ κ κ' ε_H : ℝ}
    (hκ : 0 < κ) (hκμ : κ ≤ μ) (hκ' : 0 < κ') (hκ'ν : κ' ≤ θ - ε_H - μ)
    (ha : θ' * ε + m₁ * (1 + eta ε) ≤ μ - κ) (hb : n₁ * (1 + eta ε) ≤ (θ - ε_H - μ) - κ') :
    ∀ᶠ x : ℕ in atTop,
      cw * lenM ((x : ℝ) ^ θ') ε ((x : ℝ) ^ m₁) ≤ splitM x μ ∧
        lenN ε ((x : ℝ) ^ n₁) ≤ splitN x θ ε_H μ := by
  have hcw' : (1 : ℝ) ≤ cw := by exact_mod_cast hcw
  filter_upwards [eventually_len_le hcw' hκ hκμ ha, eventually_len_le (le_refl (1 : ℝ)) hκ' hκ'ν hb,
    eventually_ge_atTop 1] with x h1 h2 hx
  constructor
  · unfold splitM
    have hle := lenM_pow_le x hx θ' m₁ ε
    have hc : ((cw * lenM ((x : ℝ) ^ θ') ε ((x : ℝ) ^ m₁) : ℕ) : ℝ) ≤ (x : ℝ) ^ μ := by
      push_cast
      calc (cw : ℝ) * (lenM ((x : ℝ) ^ θ') ε ((x : ℝ) ^ m₁) : ℝ)
          ≤ cw * ((x : ℝ) ^ (θ' * ε + m₁ * (1 + eta ε)) + 1) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (x : ℝ) ^ μ := h1
    exact_mod_cast hc.trans (Nat.le_ceil _)
  · unfold splitN
    have hle := lenN_pow_le x hx n₁ ε
    have hc : (lenN ε ((x : ℝ) ^ n₁) : ℝ) ≤ (x : ℝ) ^ (θ - ε_H - μ) := by
      calc (lenN ε ((x : ℝ) ^ n₁) : ℝ) ≤ (x : ℝ) ^ (n₁ * (1 + eta ε)) + 1 := hle
        _ = 1 * ((x : ℝ) ^ (n₁ * (1 + eta ε)) + 1) := (one_mul _).symm
        _ ≤ _ := h2
    exact_mod_cast hc.trans (Nat.le_ceil _)

open Filter in
/-- **The remainder is small against the main term** (WS3): for constants `K, C ⩾ 0` and
`η₁ > 0`, `0 < α ⩽ 1`, eventually `K·(C·X₁/(log x)²) ⩽ η₁·(X₁·V₁(x^α))`. From
`V1_zChenGen_ge`: `V₁(x^α) ⩾ c₀/log x`. -/
theorem eventually_rem_small {K C η₁ α : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hη₁ : 0 < η₁)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᶠ x : ℕ in atTop, K * (C * msLogWeightSum x / Real.log x ^ (2 : ℝ)) ≤
      η₁ * (msLogWeightSum x * V1 (zChenGen α x)) := by
  have hv := MertensTwoSided.vConst_pos
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (K * C / (η₁ * MertensTwoSided.vConst)),
    eventually_ge_atTop 2] with x hL hx2
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hX := IwaniecSieve.msLogWeightSum_nonneg x
  have hV := PsiQ2.ChenDyadic8.V1_zChenGen_ge hα0 hα1 hx2
  rw [Real.rpow_two]
  have h1 : K * C ≤ η₁ * MertensTwoSided.vConst * Real.log x := by
    rw [div_le_iff₀ (by positivity)] at hL; linarith
  have h2 : K * (C * msLogWeightSum x / Real.log x ^ 2) ≤
      η₁ * (msLogWeightSum x * (MertensTwoSided.vConst / Real.log x)) := by
    rw [show K * (C * msLogWeightSum x / Real.log x ^ 2) =
        (K * C) * msLogWeightSum x / Real.log x ^ 2 by ring,
      show η₁ * (msLogWeightSum x * (MertensTwoSided.vConst / Real.log x)) =
        (η₁ * MertensTwoSided.vConst * Real.log x) * msLogWeightSum x / Real.log x ^ 2 by
          field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hX) (by positivity)
  exact h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hX) hη₁.le)

end IwaniecInstance

end PsiQ2
