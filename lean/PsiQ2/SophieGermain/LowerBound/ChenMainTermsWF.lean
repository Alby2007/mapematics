import PsiQ2.SophieGermain.LowerBound.IwaniecInstance

/-!
# Brief 108, WS4: the main term `S₁` from Iwaniec's sieve, conditional on `H`

**Conditional file.** `chenMainGenWF_lower` has `wellFactorableLevel_obligation θ` as an explicit
premise `hH`. That obligation is **open**: nothing here proves it, and nothing is a count.

For `θ' < θ` and `α > 0` with `2 ⩽ θ'/α ⩽ 6`, `α ⩽ 1`, and every `η > 0`, eventually
`X₁·V₁(x^α)·(2e^γ f₀(θ'/α) − η) ⩽ S1Gen α x`. It has the shape of `chenMainGen_lower`, with the
level `499/1000` replaced by `θ'`. The proof applies Iwaniec's boxed lower sieve at level
`D = x^{θ'}` to the pre-sifted sequence (primes below `w` removed), and bounds the remainder by
the instance of `H` at the lengths `splitM`, `splitN`.

A lower bound for a sifted sum, conditional on `H`. It is not a count of Sophie Germain primes, and
is not evidence for the Sophie Germain conjecture.
-/

namespace PsiQ2

namespace ChenMainTermsWF

open Finset Filter Real LinearSieve IwaniecWeights IwaniecSplit IwaniecMain ChenMainTerms
  ChenPositiveCount WellFactorableHyp MertensPowerRange ChenParamsGen ChenMainTermsGen
  IwaniecInstance
open LinearSieveMain (Vb)

/-- The product of the primes of `Q₀ ⊆ [0, w)` is at most `⌈w⌉^⌈w⌉`, a constant of `w`. -/
theorem prod_le_const {Q₀ : Finset ℕ} {w : ℝ} (hQ : ∀ p ∈ Q₀, (p : ℝ) < w) :
    (∏ p ∈ Q₀, p) ≤ ⌈w⌉₊ ^ ⌈w⌉₊ ∧ Q₀.card ≤ ⌈w⌉₊ := by
  have hlt : ∀ p ∈ Q₀, p < ⌈w⌉₊ := fun p hp =>
    Nat.cast_lt.mp ((hQ p hp).trans_le (Nat.le_ceil w))
  have hcard : Q₀.card ≤ ⌈w⌉₊ := by
    have := card_le_card (show Q₀ ⊆ range ⌈w⌉₊ from fun p hp => mem_range.mpr (hlt p hp))
    simpa using this
  refine ⟨?_, hcard⟩
  calc (∏ p ∈ Q₀, p) ≤ ⌈w⌉₊ ^ Q₀.card := prod_le_pow_card _ _ _ fun p hp => (hlt p hp).le
    _ ≤ ⌈w⌉₊ ^ ⌈w⌉₊ := by
        rcases Nat.eq_zero_or_pos ⌈w⌉₊ with h | h
        · rw [h] at hcard; simp [Nat.le_zero.mp hcard, h]
        · exact Nat.pow_le_pow_right h hcard

/-- **The pointwise inequality** (WS4): for one `x`, with every condition of the sieve and the
instance of `H` at this `x` as hypotheses, `X₁·V₁(x^α)·(ff(θ'/α) − η) ⩽ S1Gen α x`.
Unconditional: the hypotheses `hHx` and `hrem` are the `H`-bounds at this `x`. -/
theorem wf_pointwise (x : ℕ) {α θ' θ εH μ ε e1 w η m₁ n₁ C K : ℝ}
    (hx : 2 ≤ x) (hα : 0 < α) (hα1 : α ≤ 1) (hθ' : 0 < θ') (h2 : 2 ≤ θ' / α)
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3) (he10 : 0 < e1) (he1' : e1 ≤ 1 / 150)
    (hm₁ : 0 ≤ m₁) (hn₁ : 0 ≤ n₁) (hsplit : m₁ + n₁ = θ') (hεα : θ' * ε ^ 2 ≤ α)
    (hw : Real.log w = 1 + 6 * MertensTwoSided.dimConst / e1) (hw0 : 0 < w)
    (hwz : w ≤ (x : ℝ) ^ α) (hE : boxMainErr ε e1 ≤ η / 3) (hη : 0 < η)
    (hlen : ⌈w⌉₊ ^ ⌈w⌉₊ * lenM ((x : ℝ) ^ θ') ε ((x : ℝ) ^ m₁) ≤ splitM x μ ∧
      lenN ε ((x : ℝ) ^ n₁) ≤ splitN x θ εH μ)
    (hC : 0 ≤ C)
    (hHx : ∀ a b : ℕ → ℝ, IwaniecCoeff ((x : ℝ) ^ α) (splitM x μ) a →
      IwaniecCoeff ((x : ℝ) ^ α) (splitN x θ εH μ) b →
      |bilinearRemainder x (splitM x μ) (splitN x θ εH μ) a b| ≤
        C * msLogWeightSum x / Real.log x ^ (2 : ℝ))
    (hK : K = (((⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ : ℕ) : ℝ) * ((2 ^ ⌈w⌉₊ : ℕ) : ℝ))
    (hrem : K * (C * msLogWeightSum x / Real.log x ^ (2 : ℝ)) ≤
      η / 3 * (msLogWeightSum x * V1 (zChenGen α x))) (h6 : θ' / α ≤ 6) :
    msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ' / α) - η) ≤
      (S1Gen α x : ℝ) := by
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hxp : (0 : ℝ) < x := by linarith
  set z : ℝ := (x : ℝ) ^ α with hzdef
  have hzz : zChenGen α x = z := rfl
  have hz1 : 1 < z := Real.one_lt_rpow hx1 hα
  set D : ℝ := (x : ℝ) ^ θ' with hDdef
  have hD1 : 1 < D := Real.one_lt_rpow hx1 hθ'
  have hM1 : 1 ≤ (x : ℝ) ^ m₁ := Real.one_le_rpow hx1.le hm₁
  have hN1 : 1 ≤ (x : ℝ) ^ n₁ := Real.one_le_rpow hx1.le hn₁
  have hMN : D ≤ (x : ℝ) ^ m₁ * (x : ℝ) ^ n₁ := by
    rw [← Real.rpow_add hxp, hsplit]
  have hα2 : 2 * α ≤ θ' := by
    have := mul_le_mul_of_nonneg_right h2 hα.le
    rwa [div_mul_cancel₀ _ hα.ne'] at this
  have hzD : z ^ 2 ≤ D := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hxp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by push_cast; linarith)
  have hu : gridPt D ε 0 ≤ z := by
    unfold gridPt
    rw [pow_zero, mul_one, hDdef, ← Real.rpow_mul hxp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  -- the sets
  set P := P1Gen α x with hP
  set Q₀ := P.filter (fun p : ℕ => (p : ℝ) < w) with hQ₀
  set PL := P.filter (fun p : ℕ => w ≤ (p : ℝ)) with hPLdef
  have hPmem : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z := fun p hp => mem_P1Gen.mp hp
  have hPL : ∀ p ∈ PL, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z ∧ w ≤ (p : ℝ) := fun p hp =>
    let h := Finset.mem_filter.mp hp
    ⟨(hPmem p h.1).1, (hPmem p h.1).2.1, (hPmem p h.1).2.2, h.2⟩
  have hQ : ∀ p ∈ Q₀, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < w := fun p hp =>
    let h := Finset.mem_filter.mp hp
    ⟨(hPmem p h.1).1, (hPmem p h.1).2.1, h.2⟩
  have hunion : Q₀ ∪ PL = P := by
    rw [hQ₀, hPLdef]
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases lt_or_ge (p : ℝ) w with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hdim := hdim_large_inst (P := P) (PL := PL) (ε₁ := e1) (w := w)
    (fun p hp => ⟨(hPmem p hp).1, (hPmem p hp).2.1⟩) he10 (he1'.trans (by norm_num)) hw hw0
    (filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2)
  have hsieve := presift_sieve_lower x hD1 hε0 hε3 hPL hQ hwz hz1 hzD hM1 hN1 hMN hu he10.le he1' hdim
  rw [hunion] at hsieve
  -- the main term identity
  have hPLz : ∀ p ∈ PL, (p : ℝ) < z := fun p hp => (hPL p hp).2.2.1
  have hmain : LinearSieve.sieveV gInst Q₀ * Vb PL gInst z = V1 (zChenGen α x) := by
    rw [LinearSieveMain.Vb_eq_prod hPLz]
    have h1 := LinearSieveProof.sieveV_filter_mul gInst P w
    have h2 : LinearSieve.sieveV gInst P = V1 (zChenGen α x) := sieveV_P1Gen α x
    exact h1.trans h2
  have hs : Real.log D / Real.log z = θ' / α := by
    rw [hDdef, hzdef, Real.log_rpow hxp, Real.log_rpow hxp,
      mul_div_mul_right _ _ (Real.log_pos hx1).ne']
  rw [hs, LinearSieveConst.ff_eq_sieveSmallF0 h2 h6] at hsieve
  -- the remainder
  obtain ⟨hprod, hcard⟩ := prod_le_const (Q₀ := Q₀) (w := w) fun p hp => (hQ p hp).2.2
  have hX := IwaniecSieve.msLogWeightSum_nonneg x
  have hlogp : 0 < Real.log x ^ (2 : ℝ) := Real.rpow_pos_of_pos (Real.log_pos hx1) _
  have hB : 0 ≤ C * msLogWeightSum x / Real.log x ^ (2 : ℝ) :=
    div_nonneg (mul_nonneg hC hX) hlogp.le
  have hlenM : (∏ p ∈ Q₀, p) * lenM D ε ((x : ℝ) ^ m₁) ≤ splitM x μ :=
    (Nat.mul_le_mul_right _ hprod).trans hlen.1
  have hrl := presift_remainder_le x (hD1) hε0 (by linarith) hPL hQ
    (hwz) hzD hM1 hN1 hMN hlenM hlen.2 hB (fun a b ha hb => hHx a b ha hb)
  have hcast : ((2 ^ Q₀.card : ℕ) : ℝ) ≤ ((2 ^ ⌈w⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_right two_pos hcard)
  have hREM : |∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset,
        bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε ((x : ℝ) ^ m₁)) (lenN ε ((x : ℝ) ^ n₁))
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card)
            (coefA D ε ((x : ℝ) ^ m₁) ((x : ℝ) ^ n₁) PL (lamLow D ε) σ))
          (coefB D ε ((x : ℝ) ^ m₁) ((x : ℝ) ^ n₁) PL σ)| ≤
      K * (C * msLogWeightSum x / Real.log x ^ (2 : ℝ)) := by
    refine hrl.trans ?_
    rw [hK]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (by positivity)) hB
  -- assemble
  have hV1 : 0 ≤ V1 (zChenGen α x) :=
    (div_nonneg MertensTwoSided.vConst_pos.le (Real.log_pos hx1).le).trans
      (PsiQ2.ChenDyadic8.V1_zChenGen_ge hα hα1 hx)
  have hXV : 0 ≤ msLogWeightSum x * V1 (zChenGen α x) := mul_nonneg hX hV1
  rw [← siftedSum_seqA_gen α x, ← hP]
  generalize hRdef : (∑ σ ∈ sigSet D ε PL, ∑ T ∈ Q₀.powerset,
        bilinearRemainder x ((∏ p ∈ Q₀, p) * lenM D ε ((x : ℝ) ^ m₁)) (lenN ε ((x : ℝ) ^ n₁))
          (shiftCoef (∏ p ∈ T, p) ((-1 : ℝ) ^ T.card)
            (coefA D ε ((x : ℝ) ^ m₁) ((x : ℝ) ^ n₁) PL (lamLow D ε) σ))
          (coefB D ε ((x : ℝ) ^ m₁) ((x : ℝ) ^ n₁) PL σ)) = R at hsieve hREM
  have hneg := neg_abs_le R
  have hmul : msLogWeightSum x * LinearSieve.sieveV gInst Q₀ *
      (Vb PL gInst z * (2 * Real.exp Real.eulerMascheroniConstant *
        ChenMargin.sieveSmallF0 (θ' / α) - boxMainErr ε e1)) =
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ' / α) -
          boxMainErr ε e1) := by
    rw [← hmain]; ring
  rw [hmul] at hsieve
  have hEb := mul_le_mul_of_nonneg_left hE hXV
  generalize msLogWeightSum x * V1 (zChenGen α x) = XV at hXV hEb hsieve hrem ⊢
  generalize 2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ' / α) = F at hsieve ⊢
  generalize boxMainErr ε e1 = E at hsieve hEb hE
  have e1 : XV * (F - E) = XV * F - XV * E := by ring
  have e2 : XV * (F - η) = XV * F - XV * η := by ring
  have e3 : XV * (η / 3) = η / 3 * XV := by ring
  rw [e1] at hsieve
  rw [e2]
  have hpos := mul_nonneg hη.le hXV
  linarith

/-- **The main term `S₁` from Iwaniec's sieve at a level `θ' < θ`, conditional on `H`.**
For `θ' < θ`, `0 < α ⩽ 1` with `2 ⩽ θ'/α ⩽ 6`, and every `η > 0`, eventually
`X₁·V₁(x^α)·(2e^γ f₀(θ'/α) − η) ⩽ S1Gen α x`. This is `chenMainGen_lower` with `499/1000`
replaced by `θ'`. **Conditional**: `hH : wellFactorableLevel_obligation θ` is open. A lower bound
for a sifted sum, not a count of Sophie Germain primes. -/
theorem chenMainGenWF_lower {θ : ℝ} (hH : wellFactorableLevel_obligation θ) {θ' α : ℝ}
    (hθ' : θ' < θ) (hα : 0 < α) (hα1 : α ≤ 1) (h2 : 2 ≤ θ' / α) (h6 : θ' / α ≤ 6) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          ChenMargin.sieveSmallF0 (θ' / α) - η) ≤ (S1Gen α x : ℝ) := by
  intro η hη
  have hα2 : 2 * α ≤ θ' := by
    have := mul_le_mul_of_nonneg_right h2 hα.le
    rwa [div_mul_cancel₀ _ hα.ne'] at this
  have hθ'0 : 0 < θ' := by linarith
  set εH : ℝ := (θ - θ') / 2 with hεH
  have hεH0 : 0 < εH := by rw [hεH]; linarith
  obtain ⟨μ, hμ0, hμθ, hHA⟩ := hH εH hεH0
  obtain ⟨C, hC0, x₀, hx₀⟩ := hHA 2 (by norm_num)
  set ν : ℝ := θ - εH - μ with hν
  have hν0 : 0 < ν := by rw [hν]; linarith
  have hκ0 : 0 < min μ εH / 4 := by positivity
  have hκ'0 : 0 < min ν εH / 4 := by positivity
  have hm1 : min μ εH ≤ μ := min_le_left _ _
  have hm2 : min μ εH ≤ εH := min_le_right _ _
  have hn1 : min ν εH ≤ ν := min_le_left _ _
  have hn2 : min ν εH ≤ εH := min_le_right _ _
  have hc0 : 0 < min (min μ εH / (4 * θ')) (α / θ') := by positivity
  obtain ⟨ε, hε0, hε3, hεc, e10, he10, he10', hE⟩ :=
    boxMainError_small_cap (η₀ := η / 3) (c := min (min μ εH / (4 * θ')) (α / θ'))
      (by positivity) hc0
  have hεc1 : ε ≤ min μ εH / (4 * θ') := hεc.trans (min_le_left _ _)
  have hεc2 : ε ≤ α / θ' := hεc.trans (min_le_right _ _)
  have hεθ : θ' * ε ≤ min μ εH / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * θ')).mp hεc1
    linarith
  have hεα' : θ' * ε ≤ α := by
    have := (le_div_iff₀ hθ'0).mp hεc2
    linarith
  have hε1 : ε ≤ 1 := by linarith
  have hεα : θ' * ε ^ 2 ≤ α := by
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  have hηe : eta ε ≤ ε := by
    unfold eta
    exact pow_le_of_le_one hε0.le hε1 (by norm_num)
  have hηe0 : 0 ≤ eta ε := by unfold eta; positivity
  have hθη : θ' * eta ε ≤ θ' * ε := mul_le_mul_of_nonneg_left hηe hθ'0.le
  obtain ⟨m₁, n₁, hm₁, hn₁, hsplit, ha, hb⟩ := exists_split_exponents (θ' := θ') (ε := ε)
    (η := eta ε) (μ := μ) (ν := ν) (κ := min μ εH / 4) (κ' := min ν εH / 4) hθ'0 hε0.le hηe0
    hκ0.le hκ'0.le (by linarith) (by linarith)
    (by
      have : μ + ν - θ' = εH := by rw [hν, hεH]; ring
      nlinarith)
  -- the small primes
  set w : ℝ := Real.exp (1 + 6 * MertensTwoSided.dimConst / e10) with hwdef
  have hw : Real.log w = 1 + 6 * MertensTwoSided.dimConst / e10 := Real.log_exp _
  have hw0 : 0 < w := Real.exp_pos _
  have hcw1 : 1 ≤ ⌈w⌉₊ ^ ⌈w⌉₊ := Nat.one_le_pow _ _ (Nat.ceil_pos.mpr hw0)
  set K : ℝ := (((⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ : ℕ) : ℝ) * ((2 ^ ⌈w⌉₊ : ℕ) : ℝ) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hwz : ∀ᶠ x : ℕ in atTop, w ≤ (x : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop w
  filter_upwards [eventually_ge_atTop (max x₀ 2),
    eventually_lengths (⌈w⌉₊ ^ ⌈w⌉₊) hcw1 (θ := θ) (θ' := θ') (m₁ := m₁) (n₁ := n₁) (ε := ε)
      (μ := μ) (κ := min μ εH / 4) (κ' := min ν εH / 4) (ε_H := εH) hκ0 (by linarith) hκ'0
      (by rw [← hν]; linarith) ha (by rw [← hν]; exact hb),
    hwz, eventually_rem_small hK0 hC0.le (div_pos hη (by norm_num : (0 : ℝ) < 3)) hα hα1]
    with x hx hlen hwzx hrem
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hzle : (x : ℝ) ^ α ≤ (x : ℝ) ^ ((θ - εH) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hxr (by rw [hεH]; linarith)
  exact wf_pointwise x hx2 hα hα1 hθ'0 h2 hε0 hε3 he10 he10' hm₁ hn₁ hsplit hεα hw hw0 hwzx
    (hE e10 he10.le le_rfl) hη hlen hC0.le
    (fun a b ha hb => hx₀ x ((le_max_left _ _).trans hx) _ hzle a b ha hb) hKdef hrem h6

/-- **The instance at `α = 3/11`**, for the level `θ' = 577/1000 ∈ (6/11, 29/50)`: with `H` at
`29/50` as an explicit premise, eventually
`X₁·V₁(x^{3/11})·(2e^γ f₀(6347/3000) − η) ⩽ S1Gen (3/11) x`. Conditional on `H`, which is open;
a lower bound for a sifted sum, not a count of Sophie Germain primes. -/
theorem chenMain311WF_lower (hH : wellFactorableLevel_obligation (29 / 50)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen (3 / 11) x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (6347 / 3000) - η) ≤
      (S1Gen (3 / 11) x : ℝ) := by
  have h := chenMainGenWF_lower hH (θ' := 577 / 1000) (α := 3 / 11) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rwa [show (577 / 1000 : ℝ) / (3 / 11) = 6347 / 3000 by norm_num] at h

end ChenMainTermsWF

end PsiQ2
