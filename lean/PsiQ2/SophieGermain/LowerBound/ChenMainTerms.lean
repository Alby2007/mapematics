import PsiQ2.SophieGermain.LowerBound.LinearSieve
import PsiQ2.SophieGermain.LowerBound.MertensPowerRange
import PsiQ2.SophieGermain.LowerBound.ChenPositiveCount

/-!
# The main and small terms of Chen's weighted sum (Brief 74, WS3–WS5)

**Conditional file.** Every endpoint here assumes `linearSieve_obligation` (GSM 203
p. 202, registered in `LinearSieve.lean`, not proved) and `siegelWalfisz_obligation`
(not proved, ineffective). Nothing here is a positive Chen-weighted count: the
switched sums `S₃`, `S₄` (Brief 75 onward) and the assembly remain.

The instance is the [MS2017] one for `2p + 1` (pp. 29–33, §31.1 of the large-sieve
notes), with the dyadic window `x < p ⩽ 2x` of Briefs 71–72:
* the sequence `a_m = #{x < p ⩽ 2x prime : 2p + 1 = m}` on `[1, 4x + 1]`;
* the sifting set `P = {odd primes q < z}`, `z = x^{1/10}`;
* the density `δ(q) = 1/(q − 1)` (`gInst`), main `X₁ = msLogWeightSum`, remainders
  `msRemainder` (Brief 71), Axiom 2 from `prod_inv_one_sub_le` (Brief 72), Axiom 3
  from `chenRemainder_sum_le_of_siegelWalfisz` (Brief 71);
* `S₁` at `u = 4.99` (level `x^{0.499}`); `S₂` cut into `J` power ranges of `q`, each
  sifted at its own `u ∈ [1.66, 3.99]`.
-/

namespace PsiQ2.ChenMainTerms

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.ChenPositiveCount
  PsiQ2.MertensTwoSided

/-! ### The instance -/

/-- The sifting limit `z = x^{1/10}`. -/
noncomputable def zChen (x : ℕ) : ℝ := (x : ℝ) ^ ((1 : ℝ) / 10)

/-- The sifting set: the odd primes `q < x^{1/10}`. -/
noncomputable def P1 (x : ℕ) : Finset ℕ := oddPrimesBelow (zChen x)

/-- The support bound `N = 4x + 1 ⩾ 2p + 1`. -/
def NChen (x : ℕ) : ℕ := 4 * x + 1

/-- The sequence `a_m = #{x < p ⩽ 2x prime : 2p + 1 = m}`. -/
noncomputable def seqA (x m : ℕ) : ℝ := (((primesIn x).filter fun p => 2 * p + 1 = m).card : ℝ)

/-- **`S₁`**: the primes `p ∈ (x, 2x]` with no odd prime factor of `2p + 1` below
`x^{1/10}`. -/
noncomputable def S1 (x : ℕ) : ℕ :=
  ((primesIn x).filter fun p => ∀ q ∈ P1 x, ¬ q ∣ 2 * p + 1).card

theorem mem_P1 {x q : ℕ} : q ∈ P1 x ↔ q.Prime ∧ q ≠ 2 ∧ (q : ℝ) < zChen x :=
  mem_oddPrimesBelow

theorem zChen_nonneg (x : ℕ) : 0 ≤ zChen x := Real.rpow_nonneg (Nat.cast_nonneg x) _

/-- `z^u = x^{u/10}`. -/
theorem zChen_rpow (x : ℕ) (u : ℝ) : zChen x ^ u = (x : ℝ) ^ (u / 10) := by
  unfold zChen
  rw [← Real.rpow_mul (Nat.cast_nonneg x)]
  congr 1; ring

theorem two_mul_add_one_mem {x p : ℕ} (hp : p ∈ primesIn x) : 2 * p + 1 ∈ Icc 1 (NChen x) := by
  unfold primesIn at hp
  obtain ⟨h1, -⟩ := mem_filter.mp hp
  obtain ⟨-, h2⟩ := mem_Ico.mp h1
  unfold NChen; rw [mem_Icc]; omega

/-- The fibres of `p ↦ 2p + 1`: a sum of `a_m` over a filter of `[1, N]` is a count of
primes. -/
theorem sum_seqA_filter (x : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ m ∈ (Icc 1 (NChen x)).filter Q, seqA x m =
      (((primesIn x).filter fun p => Q (2 * p + 1)).card : ℝ) := by
  unfold seqA
  rw [← Nat.cast_sum]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun p => 2 * p + 1) (t := (Icc 1 (NChen x)).filter Q)]
  · refine sum_congr rfl fun m hm => ?_
    congr 1
    have hQ := (mem_filter.mp hm).2
    rw [filter_filter]
    refine filter_congr fun p _ => ?_
    constructor
    · intro h; exact ⟨h ▸ hQ, h⟩
    · intro h; exact h.2
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨two_mul_add_one_mem hp1, hp2⟩

theorem divSum_seqA (x d : ℕ) :
    divSum (seqA x) (NChen x) d = (((primesIn x).filter fun p => d ∣ 2 * p + 1).card : ℝ) := by
  unfold divSum; exact sum_seqA_filter x (fun n => d ∣ n)

theorem siftedSum_seqA (x : ℕ) : LinearSieve.siftedSum (seqA x) (NChen x) (P1 x) = (S1 x : ℝ) := by
  unfold LinearSieve.siftedSum S1; exact sum_seqA_filter x (fun n => ∀ p ∈ P1 x, ¬ p ∣ n)

/-- **Axiom 1 for the instance**: the remainder at `d = ∏ S` is Brief 71's
`msRemainder x d`. -/
theorem sieveRemainder_seqA (x : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    sieveRemainder (seqA x) (NChen x) (msLogWeightSum x) gInst S =
      msRemainder x (∏ q ∈ S, q) := by
  unfold sieveRemainder
  rw [divSum_seqA]
  have hset : ((primesIn x).filter fun p => (∏ q ∈ S, q) ∣ 2 * p + 1) =
      (primesIn x).filter fun p => ∀ q ∈ S, q ∣ 2 * p + 1 := by
    ext p; simp only [mem_filter]; rw [forall_dvd_iff_prod_dvd S hS]
  have h : ((((primesIn x).filter fun p => ∀ q ∈ S, q ∣ 2 * p + 1).card : ℕ) : ℝ) =
      msLogWeightSum x * ∏ q ∈ S, gInst q + msRemainder x (∏ q ∈ S, q) := by
    convert count_eq x S hS
  rw [hset, h]
  ring

theorem sieveV_P1 (x : ℕ) : sieveV gInst (P1 x) = V1 (zChen x) := rfl

theorem three_le_of_mem_P1 {x q : ℕ} (hq : q ∈ P1 x) : 3 ≤ q :=
  three_le_of_mem_oddPrimesBelow hq

theorem gInst_mem {q : ℕ} (hq : 3 ≤ q) : 0 ≤ gInst q ∧ gInst q < 1 := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold gInst
  refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]; linarith

/-- Axiom 2 for the instance (`prod_inv_one_sub_le`, Brief 72), for any set of odd
primes. -/
theorem axiom2_inst (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (y₁ y₂ : ℝ)
    (h1 : 3 / 2 ≤ y₁) (h12 : y₁ ≤ y₂) :
    ∏ p ∈ P.filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂), (1 - gInst p)⁻¹ ≤
      (1 + dimConst / Real.log y₁) * (Real.log y₂ / Real.log y₁) := by
  refine prod_inv_one_sub_le y₁ y₂ h1 h12 _ fun p hp => ?_
  obtain ⟨hpP, hyp⟩ := mem_filter.mp hp
  exact ⟨(hP p hpP).1, (hP p hpP).2, hyp.1, hyp.2⟩

/-! ### Remainder sums over odd squarefree moduli -/

/-- A family of sets of odd primes whose products are at most `2x^{1/2 − 1/1000}`
injects into the odd moduli of Brief 71's remainder sum. -/
theorem sum_abs_remainder_le (x : ℕ) (Ds : Finset (Finset ℕ))
    (hprime : ∀ S ∈ Ds, ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (hsupp : ∀ S ∈ Ds, ((∏ q ∈ S, q : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ)) :
    ∑ S ∈ Ds, |msRemainder x (∏ q ∈ S, q)| ≤
      ∑ r ∈ (Icc 1 ⌊2 * (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ)⌋₊).filter (fun r => Odd r),
        |msRemainder x r| := by
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) Ds := by
    intro S hS S' hS' hSS'
    have h1 := Nat.primeFactors_prod fun q hq => (hprime S hS q hq).1
    have h2 := Nat.primeFactors_prod fun q hq => (hprime S' hS' q hq).1
    simp only at hSS'
    rw [← h1, ← h2, hSS']
  rw [← sum_image (f := fun r => |msRemainder x r|) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro r hr
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hr
  rw [mem_filter, mem_Icc]
  have hpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hprime S hS q hq).1.pos
  refine ⟨⟨hpos, Nat.le_floor (hsupp S hS)⟩, ?_⟩
  exact prod_induction _ (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one
    fun q hq => (hprime S hS q hq).1.odd_of_ne_two (hprime S hS q hq).2

/-! ### Sizes: transfer of Axiom 3 and of `D ⩽ X` -/

/-- `X₁ ⩽ x` for `x ⩾ 2`. -/
theorem msLogWeightSum_le (x : ℕ) (hx : 2 ≤ x) : msLogWeightSum x ≤ x := by
  unfold msLogWeightSum
  have hcard : (Ico x (2 * x)).card = x := by rw [Nat.card_Ico]; omega
  calc ∑ n ∈ Ico x (2 * x), (1 : ℝ) / Real.log (n + 1) ≤ ∑ n ∈ Ico x (2 * x), (1 : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        have hn : (2 : ℝ) ≤ n := by
          have := (mem_Ico.mp hn).1; exact_mod_cast (by omega : 2 ≤ n)
        have h1 : 1 ≤ Real.log (n + 1) := by
          rw [Real.le_log_iff_exp_le (by linarith)]
          have := Real.exp_one_lt_d9; linarith
        rw [div_le_one (by linarith)]; exact h1
    _ = x := by rw [sum_const, hcard, nsmul_eq_mul, mul_one]

/-- `x/(2 log x) ⩽ X₁` for `x ⩾ 2`. -/
theorem msLogWeightSum_ge_half (x : ℕ) (hx : 2 ≤ x) :
    1 / 2 * x / Real.log x ≤ msLogWeightSum x := by
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hxr
    linarith
  refine le_trans ?_ (msLogWeightSum_ge x (by omega))
  rw [show 1 / 2 * (x : ℝ) / Real.log x = x / (2 * Real.log x) by ring]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg x)
    (Real.log_pos (by linarith)) hl2x

/-- `log x ⩽ c·x^θ` eventually, for `c, θ > 0`. -/
theorem eventually_log_le_mul_rpow {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∀ᶠ x : ℕ in atTop, Real.log x ≤ c * (x : ℝ) ^ θ := by
  have h1 := (isLittleO_log_rpow_rpow_atTop 1 hθ).bound hc
  have h2 : ∀ᶠ X : ℝ in atTop, Real.log X ≤ c * X ^ θ := by
    filter_upwards [h1, eventually_ge_atTop 1] with X hX hX1
    have hl : 0 ≤ Real.log X := Real.log_nonneg hX1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_one] at hX
    exact hX
  exact tendsto_natCast_atTop_atTop.eventually h2

/-- **The size transfer.** If `c·x/log x ⩽ X' ⩽ K·x` eventually, then
`x^θ ⩽ X'` eventually for every `θ < 1`, `X' → ∞`, and
`x/(log x)^{A + 2} ⩽ X'/(log X')^A` eventually for every `A > 0`. -/
theorem size_transfer {Xf : ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (h : ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ Xf x ∧ Xf x ≤ K * x) :
    (∀ θ : ℝ, θ < 1 → ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ θ ≤ Xf x) ∧
    Tendsto Xf atTop atTop ∧
    (∀ A : ℝ, 0 < A → ∀ᶠ x : ℕ in atTop,
      (x : ℝ) / Real.log x ^ (A + 2) ≤ Xf x / Real.log (Xf x) ^ A) := by
  have hpow : ∀ θ : ℝ, θ < 1 → ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ θ ≤ Xf x := by
    intro θ hθ
    filter_upwards [h, eventually_log_le_mul_rpow hc (by linarith : 0 < 1 - θ),
      eventually_ge_atTop 2] with x hx hlog hx2
    have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    have hx0 : (0 : ℝ) < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    refine le_trans ?_ hx.1
    rw [le_div_iff₀ hl]
    have hsplit : (x : ℝ) = (x : ℝ) ^ θ * (x : ℝ) ^ (1 - θ) := by
      rw [← Real.rpow_add hx0]; simp
    have h1 := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le θ)
    calc (x : ℝ) ^ θ * Real.log x ≤ (x : ℝ) ^ θ * (c * (x : ℝ) ^ (1 - θ)) := h1
      _ = c * ((x : ℝ) ^ θ * (x : ℝ) ^ (1 - θ)) := by ring
      _ = c * x := by rw [← hsplit]
  have htend : Tendsto Xf atTop atTop := by
    have h1 : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono' atTop (hpow (1 / 2) (by norm_num)) h1
  refine ⟨hpow, htend, fun A hA => ?_⟩
  have hlogx := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (Real.log K) (max (2 ^ A / c) 1))
  filter_upwards [h, hlogx, htend.eventually_ge_atTop (Real.exp 1), eventually_ge_atTop 2]
    with x hx hL hXe hx2
  simp only [Function.comp_apply] at hL
  set L := Real.log x with hLdef
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hx0 : (0 : ℝ) < x := by linarith
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLK : Real.log K ≤ L := (le_max_left _ _).trans hL
  have hLA : 2 ^ A / c ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL0 : 0 < L := by linarith
  have hXf0 : 0 < Xf x := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hlXf1 : 1 ≤ Real.log (Xf x) := by
    rw [Real.le_log_iff_exp_le hXf0]; exact hXe
  have hlXf : Real.log (Xf x) ≤ 2 * L := by
    have h1 : Real.log (Xf x) ≤ Real.log (K * x) := Real.log_le_log hXf0 hx.2
    rw [Real.log_mul (by linarith) hx0.ne'] at h1
    linarith
  have hpowle : Real.log (Xf x) ^ A ≤ 2 ^ A * L ^ A := by
    rw [← Real.mul_rpow (by norm_num) hL0.le]
    exact Real.rpow_le_rpow (by linarith) hlXf hA.le
  have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have h2A : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
  have hlXfA : 0 < Real.log (Xf x) ^ A := Real.rpow_pos_of_pos (by linarith) A
  have hsplit : L ^ (A + 2) = L ^ A * L ^ 2 := by
    rw [Real.rpow_add hL0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hsplit]
  calc (x : ℝ) / (L ^ A * L ^ 2) = c * x / L / (2 ^ A * L ^ A) * (2 ^ A / (c * L)) := by
        field_simp
    _ ≤ c * x / L / (2 ^ A * L ^ A) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]
        rw [div_le_iff₀ hc] at hLA
        linarith
    _ = c * x / L / (2 ^ A * L ^ A) := mul_one _
    _ ≤ Xf x / Real.log (Xf x) ^ A :=
        div_le_div₀ (by positivity) hx.1 hlXfA hpowle

/-- The size of `X₁`: `x/(2 log x) ⩽ X₁ ⩽ x`, eventually. -/
theorem msLogWeightSum_size :
    ∀ᶠ x : ℕ in atTop, 1 / 2 * x / Real.log x ≤ msLogWeightSum x ∧ msLogWeightSum x ≤ 1 * x := by
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact ⟨msLogWeightSum_ge_half x hx, by rw [one_mul]; exact msLogWeightSum_le x hx⟩

/-! ### WS3: the main term `S₁` -/

/-- The level of `S₁`: `z^{4.99} = x^{0.499}`. -/
theorem zChen_rpow_main (x : ℕ) : zChen x ^ ((499 : ℝ) / 100) = (x : ℝ) ^ ((499 : ℝ) / 1000) := by
  rw [zChen_rpow]; norm_num

/-- **The `S₁` family satisfies the hypotheses of the linear sieve** at `u = 4.99`,
`C = 22e^{32}`, conditional on `siegelWalfisz_obligation` (Axiom 3). -/
theorem linearSieveHyp_S1 (hSW : siegelWalfisz_obligation) :
    LinearSieveHyp NChen seqA P1 gInst msLogWeightSum zChen (499 / 100) dimConst := by
  obtain ⟨hpow, htend, hrem⟩ := size_transfer (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    msLogWeightSum_size
  refine ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_, dimConst_pos.le, ?_, ?_, htend, ?_, ?_⟩
  · intro x p hp
    obtain ⟨hpr, -, hlt⟩ := mem_P1.mp hp
    exact ⟨hpr, hlt.le⟩
  · exact fun x p hp => gInst_mem (three_le_of_mem_P1 hp)
  · intro x y₁ y₂ h1 h12
    exact axiom2_inst (P1 x) (fun q hq => ⟨(mem_P1.mp hq).1, (mem_P1.mp hq).2.1⟩) y₁ y₂ h1 h12
  · exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  · filter_upwards [hpow (499 / 1000) (by norm_num)] with x hx
    rw [zChen_rpow_main]; exact hx
  · intro A hA
    obtain ⟨x₀, hx₀⟩ :=
      ChenDistribution.chenRemainder_sum_le_of_siegelWalfisz hSW (A + 2) (1 / 1000)
        (by linarith) (by norm_num)
    filter_upwards [hrem A hA, eventually_ge_atTop x₀] with x hx hx0
    refine le_trans ?_ hx
    refine le_trans ?_ (hx₀ x hx0)
    have hsets : ∀ S ∈ (P1 x).powerset.filter
        (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChen x ^ ((499 : ℝ) / 100)),
        ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun S hS q hq => by
      have := mem_P1.mp ((mem_powerset.mp (mem_filter.mp hS).1) hq)
      exact ⟨this.1, this.2.1⟩
    rw [show ∑ S ∈ (P1 x).powerset.filter
          (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChen x ^ ((499 : ℝ) / 100)),
          |sieveRemainder (seqA x) (NChen x) (msLogWeightSum x) gInst S| =
        ∑ S ∈ (P1 x).powerset.filter
          (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChen x ^ ((499 : ℝ) / 100)),
          |msRemainder x (∏ q ∈ S, q)| from
      sum_congr rfl fun S hS => by
        rw [sieveRemainder_seqA x S fun q hq => (hsets S hS q hq).1]]
    refine sum_abs_remainder_le x _ hsets fun S hS => ?_
    have h1 := (mem_filter.mp hS).2
    rw [zChen_rpow_main] at h1
    have h2 : (0 : ℝ) ≤ (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg x) _
    rw [show (1 / 2 - 1 / 1000 : ℝ) = 499 / 1000 by norm_num] at h2 ⊢
    linarith

/-- **The main term `S₁`, lower bound**, conditional on `linearSieve_obligation` and
`siegelWalfisz_obligation`. For every `η > 0`, eventually
`X₁·V₁(x^{1/10})·(2e^γ f₀(4.99) − η) ⩽ S₁(x)`, where `S₁(x)` counts the primes
`p ∈ (x, 2x]` with `2p + 1` free of odd prime factors below `x^{1/10}`. The lower linear
sieve at `u = 4.99` (level `x^{0.499}`), with Axiom 3 from Siegel–Walfisz. A standard
textbook step ([MS2017] p. 31); not a positive Chen-weighted count, and nothing about
Sophie Germain primes. -/
theorem chenMain_lower (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChen x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (499 / 100) - η) ≤
      (S1 x : ℝ) := by
  intro η hη
  filter_upwards [hLS _ _ _ _ _ _ _ _ (linearSieveHyp_S1 hSW) η hη] with x hx
  have h := hx.1 (by norm_num) (by norm_num)
  rwa [siftedSum_seqA, sieveV_P1] at h

end PsiQ2.ChenMainTerms
