import PsiQ2.SophieGermain.LowerBound.IwaniecSieve
import PsiQ2.SophieGermain.LowerBound.ChenMainTermsGen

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
  WellFactorableHyp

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

end IwaniecInstance

end PsiQ2
