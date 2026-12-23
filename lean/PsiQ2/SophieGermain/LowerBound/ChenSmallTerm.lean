import PsiQ2.SophieGermain.LowerBound.ChenMainTerms

/-!
# The small-prime correction `S₂` of Chen's weighted sum (Brief 74, WS4–WS5)

**Conditional file.** The endpoints assume `linearSieve_obligation` (GSM 203 p. 202,
not proved) and `siegelWalfisz_obligation` (not proved, ineffective). Nothing here is a
positive Chen-weighted count: the switched sums and the assembly remain.

`S₂(x) = Σ_{x^{1/10} ⩽ q < x^{997/3000}} #{x < p ⩽ 2x : 2p + 1 counted in S₁, q | 2p + 1}`.
The range of `q` is cut into `J` power ranges `[x^{t_i}, x^{t_{i+1}})`; on each, the
weighted sequence `Σ_q 1_{q | m} a_m` is sifted by the upper linear sieve at its own
`u_i = 4.99 − 10 t_{i+1} ∈ [1.66, 3.99]`, with main `X₁·Σ_q 1/(q − 1)` and remainders
`Σ_q r_{q d}`. The products `q·d` are distinct odd squarefree moduli below `x^{0.499}`
(`q` is the largest prime factor), so Brief 71's remainder sum controls Axiom 3. The
Riemann sum `Σ_i log(t_{i+1}/t_i)·F₀(u_i)` tends to `∫ F₀(4.99 − 10t)/t dt` by uniform
continuity of `F₀` on a compact interval.
-/

namespace PsiQ2.ChenSmallTerm

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.ChenPositiveCount
  PsiQ2.MertensTwoSided PsiQ2.ChenMainTerms

/-! ### The partition and the Riemann sum -/

/-- The partition points `t_i = 1/10 + i·(997/3000 − 1/10)/J`. -/
noncomputable def tJ (J i : ℕ) : ℝ := 1 / 10 + i * ((997 / 3000 - 1 / 10) / J)

theorem step_nonneg (J : ℕ) : (0 : ℝ) ≤ (997 / 3000 - 1 / 10) / J := by
  apply div_nonneg (by norm_num) (Nat.cast_nonneg J)

theorem tJ_zero (J : ℕ) : tJ J 0 = 1 / 10 := by simp [tJ]

theorem tJ_self {J : ℕ} (hJ : 1 ≤ J) : tJ J J = 997 / 3000 := by
  unfold tJ
  have : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  field_simp
  ring

theorem tJ_succ (J i : ℕ) : tJ J (i + 1) = tJ J i + (997 / 3000 - 1 / 10) / J := by
  unfold tJ; push_cast; ring

theorem tJ_ge (J i : ℕ) : 1 / 10 ≤ tJ J i := by
  unfold tJ
  have := mul_nonneg (Nat.cast_nonneg i) (step_nonneg J)
  linarith

theorem tJ_le {J i : ℕ} (hJ : 1 ≤ J) (hi : i ≤ J) : tJ J i ≤ 997 / 3000 := by
  rw [← tJ_self hJ]
  unfold tJ
  have : (i : ℝ) ≤ J := by exact_mod_cast hi
  nlinarith [step_nonneg J]

theorem tJ_lt_succ {J : ℕ} (hJ : 1 ≤ J) (i : ℕ) : tJ J i < tJ J (i + 1) := by
  rw [tJ_succ]
  have : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have : (0 : ℝ) < (997 / 3000 - 1 / 10) / J := div_pos (by norm_num) this
  linarith

theorem tJ_pos (J i : ℕ) : 0 < tJ J i := lt_of_lt_of_le (by norm_num) (tJ_ge J i)

/-- `F₀(4.99 − 10t)`. -/
noncomputable def Fu (t : ℝ) : ℝ := ChenMargin.sieveF0 (499 / 100 - 10 * t)

theorem sieveF0_pos {s : ℝ} (hs : 0 < s) : 0 < ChenMargin.sieveF0 s := by
  unfold ChenMargin.sieveF0
  have := ChenMargin.sieveI_nonneg (le_max_right s 3)
  exact div_pos (by linarith) hs

theorem Fu_pos {t : ℝ} (ht : t ≤ 997 / 3000) : 0 < Fu t := sieveF0_pos (by linarith)

theorem Fu_continuousOn : ContinuousOn Fu (Set.Icc (1 / 10) (997 / 3000)) := by
  refine ChenMargin.sieveF0_continuousOn.comp
    ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn) ?_
  intro t ht
  simp only [Set.mem_Ioi]
  linarith [ht.2]

theorem chenG_eq (t : ℝ) : ChenMargin.chenG t = Fu t * t⁻¹ := by
  rw [ChenMargin.chenG, Fu, div_eq_mul_inv]

theorem inv_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  exact continuousOn_inv₀.mono fun t ht => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]

/-- One piece of the Riemann sum: if `F₀(4.99 − 10·)` varies by at most `ε'` over
distances `⩽ δ` and the mesh is `⩽ δ`, then
`log(t_{i+1}/t_i)·Fu(t_{i+1}) ⩽ ∫_{t_i}^{t_{i+1}} chenG + ε'·log(t_{i+1}/t_i)`. -/
theorem riemann_piece {J i : ℕ} (hJ : 1 ≤ J) (hi : i < J) {ε' δ : ℝ}
    (hδ : ∀ s ∈ Set.Icc (1 / 10 : ℝ) (997 / 3000), ∀ t ∈ Set.Icc (1 / 10 : ℝ) (997 / 3000),
      dist s t ≤ δ → dist (Fu s) (Fu t) ≤ ε')
    (hmesh : (997 / 3000 - 1 / 10) / (J : ℝ) ≤ δ) :
    Real.log (tJ J (i + 1) / tJ J i) * Fu (tJ J (i + 1)) ≤
      (∫ t in (tJ J i)..(tJ J (i + 1)), ChenMargin.chenG t) +
        ε' * Real.log (tJ J (i + 1) / tJ J i) := by
  set a := tJ J i
  set b := tJ J (i + 1)
  have ha : 1 / 10 ≤ a := tJ_ge J i
  have ha0 : 0 < a := tJ_pos J i
  have hab : a < b := tJ_lt_succ hJ i
  have hb : b ≤ 997 / 3000 := tJ_le hJ (by omega)
  have hb0 : 0 < b := by linarith
  have hinv := inv_intervalIntegrable ha0 hab.le
  have hG := ChenMargin.chenG_intervalIntegrable ha hab.le hb
  have e1 : Real.log (b / a) * Fu b = ∫ t in a..b, Fu b * t⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0]; ring
  have e2 : (∫ t in a..b, ChenMargin.chenG t + ε' * t⁻¹) =
      (∫ t in a..b, ChenMargin.chenG t) + ε' * Real.log (b / a) := by
    rw [intervalIntegral.integral_add hG (hinv.const_mul ε'),
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0]
  rw [e1, ← e2]
  refine intervalIntegral.integral_mono_on hab.le (hinv.const_mul _)
    (hG.add (hinv.const_mul ε')) fun t ht => ?_
  have ht0 : 0 < t := by linarith [ht.1]
  have hdist : dist b t ≤ δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.2])]
    have : b - a = (997 / 3000 - 1 / 10) / (J : ℝ) := by
      show tJ J (i + 1) - tJ J i = _; rw [tJ_succ]; ring
    linarith [ht.1]
  have hF := hδ b ⟨by linarith, hb⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hdist
  rw [Real.dist_eq, abs_le] at hF
  rw [chenG_eq]
  have hinv0 : 0 ≤ t⁻¹ := (inv_pos.mpr ht0).le
  have := mul_le_mul_of_nonneg_right (show Fu b ≤ Fu t + ε' by linarith [hF.2]) hinv0
  linarith

/-- `Σ_i log(t_{i+1}/t_i) = log(997/300)`. -/
theorem sum_log_ratio {J : ℕ} (hJ : 1 ≤ J) :
    ∑ i ∈ range J, Real.log (tJ J (i + 1) / tJ J i) = Real.log ((997 / 3000) / (1 / 10)) := by
  have h : ∀ i ∈ range J, Real.log (tJ J (i + 1) / tJ J i) =
      Real.log (tJ J (i + 1)) - Real.log (tJ J i) := fun i _ =>
    Real.log_div (tJ_pos J _).ne' (tJ_pos J _).ne'
  rw [sum_congr rfl h, sum_range_sub (fun i => Real.log (tJ J i)), tJ_self hJ, tJ_zero,
    ← Real.log_div (by norm_num) (by norm_num)]

theorem log_ratio_pos : 0 < Real.log ((997 / 3000 : ℝ) / (1 / 10)) :=
  Real.log_pos (by norm_num)

/-- **The Riemann sum.** For every `ε > 0` there is a `J ⩾ 1` with
`Σ_{i < J} log(t_{i+1}/t_i)·F₀(4.99 − 10 t_{i+1}) ⩽ ∫_{1/10}^{997/3000} F₀(4.99 − 10t)/t dt + ε`.
Unconditional: uniform continuity of `F₀` on a compact interval. -/
theorem riemann_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, 1 ≤ J ∧
      ∑ i ∈ range J, Real.log (tJ J (i + 1) / tJ J i) * Fu (tJ J (i + 1)) ≤
        (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.chenG t) + ε := by
  set Lr := Real.log ((997 / 3000 : ℝ) / (1 / 10))
  have hLr := log_ratio_pos
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous Fu_continuousOn
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp huc (ε / Lr) (div_pos hε hLr)
  set J := ⌈(997 / 3000 - 1 / 10) / δ⌉₊ + 1
  have hJ : 1 ≤ J := by omega
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hmesh : (997 / 3000 - 1 / 10) / (J : ℝ) ≤ δ := by
    rw [div_le_iff₀ hJ0]
    have h1 : (997 / 3000 - 1 / 10) / δ ≤ ⌈(997 / 3000 - 1 / 10) / δ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(997 / 3000 - 1 / 10) / δ⌉₊ : ℕ) : ℝ) ≤ J := by
      exact_mod_cast (by omega : ⌈(997 / 3000 - 1 / 10) / δ⌉₊ ≤ J)
    rw [div_le_iff₀ hδ0] at h1
    nlinarith
  refine ⟨J, hJ, ?_⟩
  have hint : ∀ k < J, IntervalIntegrable ChenMargin.chenG MeasureTheory.volume
      (tJ J k) (tJ J (k + 1)) := fun k hk =>
    ChenMargin.chenG_intervalIntegrable (tJ_ge J k) (tJ_lt_succ hJ k).le (tJ_le hJ (by omega))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [tJ_zero, tJ_self hJ] at hsum
  calc ∑ i ∈ range J, Real.log (tJ J (i + 1) / tJ J i) * Fu (tJ J (i + 1))
      ≤ ∑ i ∈ range J, ((∫ t in (tJ J i)..(tJ J (i + 1)), ChenMargin.chenG t) +
          ε / Lr * Real.log (tJ J (i + 1) / tJ J i)) :=
        sum_le_sum fun i hi => riemann_piece hJ (mem_range.mp hi) hδ hmesh
    _ = (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.chenG t) + ε := by
        rw [sum_add_distrib, hsum, ← mul_sum, sum_log_ratio hJ, div_mul_cancel₀ ε hLr.ne']

/-! ### The pieces -/

/-- The primes of the `i`-th power range `[x^{t_i}, x^{t_{i+1}})`. -/
noncomputable def Rp (J i x : ℕ) : Finset ℕ :=
  primesRange ((x : ℝ) ^ tJ J i) ((x : ℝ) ^ tJ J (i + 1))

/-- The level exponent of the `i`-th piece, `u_i = 10(0.499 − t_{i+1})`. -/
noncomputable def uJ (J i : ℕ) : ℝ := 10 * (499 / 1000 - tJ J (i + 1))

/-- The weighted sequence of the `i`-th piece, `Σ_{q ∈ R_i} 1_{q | m} a_m`. -/
noncomputable def seqB (J i x m : ℕ) : ℝ := ∑ q ∈ Rp J i x, if q ∣ m then seqA x m else 0

/-- The main term of the `i`-th piece, `X₁·Σ_{q ∈ R_i} 1/(q − 1)`. -/
noncomputable def XB (J i x : ℕ) : ℝ := msLogWeightSum x * ∑ q ∈ Rp J i x, gInst q

/-- **`S₂`**: `Σ_{x^{1/10} ⩽ q < x^{997/3000}} #{x < p ⩽ 2x : 2p + 1 counted in S₁, q | 2p + 1}`. -/
noncomputable def S2 (x : ℕ) : ℕ :=
  ∑ q ∈ primesRange (zChen x) ((x : ℝ) ^ ((997 : ℝ) / 3000)),
    ((primesIn x).filter fun p => (∀ r ∈ P1 x, ¬ r ∣ 2 * p + 1) ∧ q ∣ 2 * p + 1).card

theorem sum_seqB_filter (J i x : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ m ∈ (Icc 1 (NChen x)).filter Q, seqB J i x m =
      ∑ q ∈ Rp J i x, (((primesIn x).filter fun p => Q (2 * p + 1) ∧ q ∣ 2 * p + 1).card : ℝ) := by
  unfold seqB
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, filter_filter]
  exact sum_seqA_filter x (fun n => Q n ∧ q ∣ n)

theorem siftedSum_seqB (J i x : ℕ) :
    LinearSieve.siftedSum (seqB J i x) (NChen x) (P1 x) =
      ∑ q ∈ Rp J i x, (((primesIn x).filter fun p =>
        (∀ r ∈ P1 x, ¬ r ∣ 2 * p + 1) ∧ q ∣ 2 * p + 1).card : ℝ) := by
  unfold LinearSieve.siftedSum
  exact sum_seqB_filter J i x (fun n => ∀ p ∈ P1 x, ¬ p ∣ n)

theorem zChen_le_of_mem_Rp {J i x q : ℕ} (hx : 1 ≤ x) (hq : q ∈ Rp J i x) :
    zChen x ≤ q := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  refine le_trans ?_ (mem_primesRange.mp hq).2.1
  exact Real.rpow_le_rpow_of_exponent_le hx1 (tJ_ge J i)

/-- **Axiom 1 for a piece**: the remainder at `d = ∏ S` is `Σ_{q ∈ R_i} r_{q d}`. -/
theorem sieveRemainder_seqB {J i x : ℕ} (hx : 1 ≤ x) (S : Finset ℕ) (hS : S ⊆ P1 x) :
    sieveRemainder (seqB J i x) (NChen x) (XB J i x) gInst S =
      ∑ q ∈ Rp J i x, msRemainder x (∏ r ∈ insert q S, r) := by
  unfold sieveRemainder XB divSum
  rw [sum_seqB_filter]
  have hSp : ∀ r ∈ S, r.Prime := fun r hr => (mem_P1.mp (hS hr)).1
  have hterm : ∀ q ∈ Rp J i x, (((primesIn x).filter fun p =>
      (∏ r ∈ S, r) ∣ 2 * p + 1 ∧ q ∣ 2 * p + 1).card : ℝ) =
      msLogWeightSum x * (gInst q * ∏ r ∈ S, gInst r) +
        msRemainder x (∏ r ∈ insert q S, r) := by
    intro q hq
    have hqp : q.Prime := (mem_primesRange.mp hq).1
    have hqS : q ∉ S := fun h => by
      have h1 := (mem_P1.mp (hS h)).2.2
      have h2 := zChen_le_of_mem_Rp hx hq
      linarith
    have hins : ∀ r ∈ insert q S, r.Prime := by
      intro r hr
      rcases mem_insert.mp hr with rfl | h
      · exact hqp
      · exact hSp r h
    have hset : ((primesIn x).filter fun p => (∏ r ∈ S, r) ∣ 2 * p + 1 ∧ q ∣ 2 * p + 1) =
        (primesIn x).filter fun p => ∀ r ∈ insert q S, r ∣ 2 * p + 1 := by
      refine filter_congr fun p _ => ?_
      rw [← forall_dvd_iff_prod_dvd S hSp, forall_mem_insert]
      tauto
    have h : ((((primesIn x).filter fun p => ∀ r ∈ insert q S, r ∣ 2 * p + 1).card : ℕ) : ℝ) =
        msLogWeightSum x * ∏ r ∈ insert q S, gInst r +
          msRemainder x (∏ r ∈ insert q S, r) := by
      convert count_eq x (insert q S) hins
    rw [hset, h, prod_insert hqS]
  rw [sum_congr rfl hterm, sum_add_distrib]
  have hsplit : ∑ q ∈ Rp J i x, msLogWeightSum x * (gInst q * ∏ r ∈ S, gInst r) =
      msLogWeightSum x * (∑ q ∈ Rp J i x, gInst q) * ∏ r ∈ S, gInst r := by
    rw [mul_assoc, sum_mul, mul_sum]
  rw [hsplit]
  ring

/-- **Axiom 3 for a piece**: the pairs `(S, q)` give distinct odd squarefree moduli
`q·∏S < x^{0.499}` (`q` is the largest prime factor). -/
theorem remainder_piece_le {J i x : ℕ} (hx : 1 ≤ x)
    (hz : 3 ≤ zChen x) :
    ∑ S ∈ (P1 x).powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChen x ^ uJ J i),
      |sieveRemainder (seqB J i x) (NChen x) (XB J i x) gInst S| ≤
    ∑ r ∈ (Icc 1 ⌊2 * (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ)⌋₊).filter (fun r => Odd r),
      |msRemainder x r| := by
  set Ds := (P1 x).powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChen x ^ uJ J i)
  have hsub : ∀ S ∈ Ds, S ⊆ P1 x := fun S hS => mem_powerset.mp (mem_filter.mp hS).1
  have hlt : ∀ S ∈ Ds, ∀ q ∈ Rp J i x, ∀ r ∈ S, (r : ℝ) < q := fun S hS q hq r hr =>
    lt_of_lt_of_le (mem_P1.mp (hsub S hS hr)).2.2 (zChen_le_of_mem_Rp hx hq)
  have hinj : Set.InjOn (fun p : Finset ℕ × ℕ => insert p.2 p.1)
      ((Ds ×ˢ Rp J i x : Finset (Finset ℕ × ℕ)) : Set (Finset ℕ × ℕ)) := by
    rintro ⟨S, q⟩ hp ⟨S', q'⟩ hp' he
    obtain ⟨hS, hq⟩ := mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨hS', hq'⟩ := mem_product.mp (Finset.mem_coe.mp hp')
    simp only at he hS hq hS' hq'
    have hqq : q = q' := by
      have h1 : q ∈ insert q' S' := he ▸ mem_insert_self q S
      have h2 : q' ∈ insert q S := he.symm ▸ mem_insert_self q' S'
      rcases mem_insert.mp h1 with h | h
      · exact h
      · rcases mem_insert.mp h2 with h' | h'
        · exact h'.symm
        · have a1 := hlt S' hS' q' hq' q h
          have a2 := hlt S hS q hq q' h'
          linarith
    subst hqq
    have hqS : q ∉ S := fun h => lt_irrefl _ (hlt S hS q hq q h)
    have hqS' : q ∉ S' := fun h => lt_irrefl _ (hlt S' hS' q hq' q h)
    have : S = S' := by
      rw [← erase_insert hqS, ← erase_insert hqS']
      exact congrArg (fun T => T.erase q) he
    rw [this]
  calc ∑ S ∈ Ds, |sieveRemainder (seqB J i x) (NChen x) (XB J i x) gInst S|
      = ∑ S ∈ Ds, |∑ q ∈ Rp J i x, msRemainder x (∏ r ∈ insert q S, r)| :=
        sum_congr rfl fun S hS => by rw [sieveRemainder_seqB hx S (hsub S hS)]
    _ ≤ ∑ S ∈ Ds, ∑ q ∈ Rp J i x, |msRemainder x (∏ r ∈ insert q S, r)| :=
        sum_le_sum fun S _ => abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ Ds ×ˢ Rp J i x, |msRemainder x (∏ r ∈ insert p.2 p.1, r)| :=
        (sum_product Ds (Rp J i x) (fun p => |msRemainder x (∏ r ∈ insert p.2 p.1, r)|)).symm
    _ = ∑ T ∈ (Ds ×ˢ Rp J i x).image (fun p : Finset ℕ × ℕ => insert p.2 p.1),
          |msRemainder x (∏ r ∈ T, r)| :=
        (sum_image (f := fun T => |msRemainder x (∏ r ∈ T, r)|) hinj).symm
    _ ≤ _ := by
        refine sum_abs_remainder_le x _ ?_ ?_
        · intro T hT r hr
          obtain ⟨⟨S, q⟩, hp, rfl⟩ := mem_image.mp hT
          obtain ⟨hS, hq⟩ := mem_product.mp hp
          rcases mem_insert.mp hr with rfl | h
          · refine ⟨(mem_primesRange.mp hq).1, ?_⟩
            rintro rfl
            have := zChen_le_of_mem_Rp hx hq
            norm_num at this
            linarith
          · exact ⟨(mem_P1.mp (hsub S hS h)).1, (mem_P1.mp (hsub S hS h)).2.1⟩
        · intro T hT
          obtain ⟨⟨S, q⟩, hp, rfl⟩ := mem_image.mp hT
          obtain ⟨hS, hq⟩ := mem_product.mp hp
          simp only at hS hq ⊢
          have hqS : q ∉ S := fun h => lt_irrefl _ (hlt S hS q hq q h)
          have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
          rw [prod_insert hqS]
          push_cast
          have h1 : (q : ℝ) ≤ (x : ℝ) ^ tJ J (i + 1) := (mem_primesRange.mp hq).2.2.le
          have h2 := (mem_filter.mp hS).2
          rw [zChen_rpow] at h2
          push_cast at h2
          have h3 : (q : ℝ) * ∏ r ∈ S, (r : ℝ) ≤
              (x : ℝ) ^ tJ J (i + 1) * (x : ℝ) ^ (uJ J i / 10) :=
            mul_le_mul h1 h2 (prod_nonneg fun _ _ => Nat.cast_nonneg _)
              (Real.rpow_nonneg hx0.le _)
          rw [← Real.rpow_add hx0, show tJ J (i + 1) + uJ J i / 10 = 1 / 2 - 1 / 1000 by
            unfold uJ; ring] at h3
          have h4 : (0 : ℝ) ≤ (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ) := Real.rpow_nonneg hx0.le _
          linarith

theorem log_ratio_piece_pos {J : ℕ} (hJ : 1 ≤ J) (i : ℕ) :
    0 < Real.log (tJ J (i + 1) / tJ J i) := by
  apply Real.log_pos
  rw [one_lt_div (tJ_pos J i)]
  exact tJ_lt_succ hJ i

theorem uJ_mem {J i : ℕ} (hJ : 1 ≤ J) (hi : i < J) : 1 ≤ uJ J i ∧ uJ J i ≤ 5 := by
  have h1 := tJ_ge J (i + 1)
  have h2 := tJ_le hJ (show i + 1 ≤ J by omega)
  unfold uJ
  constructor <;> linarith

/-- **Each piece satisfies the hypotheses of the linear sieve** at `u_i`, conditional on
`siegelWalfisz_obligation` (Axiom 3). -/
theorem linearSieveHyp_piece (hSW : siegelWalfisz_obligation) {J i : ℕ} (hJ : 1 ≤ J)
    (hi : i < J) :
    LinearSieveHyp NChen (seqB J i) P1 gInst (XB J i) zChen (uJ J i) dimConst := by
  set L := Real.log (tJ J (i + 1) / tJ J i)
  have hL := log_ratio_piece_pos hJ i
  have hbounds := sum_primesRange_inv_pred_bounds (tJ_pos J i) (tJ_lt_succ hJ i).le
    (show 0 < L / 2 by positivity)
  have hsize : ∀ᶠ x : ℕ in atTop, L / 4 * x / Real.log x ≤ XB J i x ∧
      XB J i x ≤ max 1 (2 * L) * x := by
    filter_upwards [hbounds, eventually_ge_atTop 2] with x hb hx2
    have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hX1 := msLogWeightSum_ge_half x hx2
    have hX2 := msLogWeightSum_le x hx2
    have hX0 : 0 ≤ msLogWeightSum x := le_trans (by positivity) hX1
    have hs1 : L / 2 ≤ ∑ q ∈ Rp J i x, gInst q := by
      have := hb.1; unfold Rp gInst; linarith
    have hs2 : ∑ q ∈ Rp J i x, gInst q ≤ 2 * L := by
      have := hb.2; unfold Rp gInst; linarith
    unfold XB
    constructor
    · calc L / 4 * x / Real.log x = 1 / 2 * x / Real.log x * (L / 2) := by ring
        _ ≤ msLogWeightSum x * ∑ q ∈ Rp J i x, gInst q :=
          mul_le_mul hX1 hs1 (by positivity) hX0
    · calc msLogWeightSum x * ∑ q ∈ Rp J i x, gInst q ≤ x * (2 * L) :=
            mul_le_mul hX2 hs2 (by linarith) (Nat.cast_nonneg x)
        _ ≤ max 1 (2 * L) * x := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg x)
  obtain ⟨hpow, htend, hrem⟩ := size_transfer (by positivity : 0 < L / 4) (le_max_left _ _)
    hsize
  have hztend : Tendsto zChen atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun x m => sum_nonneg fun q _ => ?_, ?_, ?_, dimConst_pos.le, ?_, hztend, htend,
    ?_, ?_⟩
  · split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · intro x p hp
    obtain ⟨hpr, -, hlt⟩ := mem_P1.mp hp
    exact ⟨hpr, hlt.le⟩
  · exact fun x p hp => gInst_mem (three_le_of_mem_P1 hp)
  · intro x y₁ y₂ h1 h12
    exact axiom2_inst (P1 x) (fun q hq => ⟨(mem_P1.mp hq).1, (mem_P1.mp hq).2.1⟩) y₁ y₂ h1 h12
  · have hθ : uJ J i / 10 < 1 := by have := (uJ_mem hJ hi).2; linarith
    filter_upwards [hpow (uJ J i / 10) hθ] with x hx
    rw [zChen_rpow]; exact hx
  · intro A hA
    obtain ⟨x₀, hx₀⟩ :=
      ChenDistribution.chenRemainder_sum_le_of_siegelWalfisz hSW (A + 2) (1 / 1000)
        (by linarith) (by norm_num)
    filter_upwards [hrem A hA, eventually_ge_atTop x₀, eventually_ge_atTop 1,
      hztend.eventually_ge_atTop 3] with x hx hx0 hx1 hz
    exact (remainder_piece_le hx1 hz).trans ((hx₀ x hx0).trans hx)

/-! ### Assembly -/

/-- Every prime of `[x^{1/10}, x^{997/3000})` lies in one of the `J` pieces. -/
theorem exists_piece {J : ℕ} (hJ : 1 ≤ J) {x q : ℕ} (hx : 2 ≤ x)
    (hq : q ∈ primesRange (zChen x) ((x : ℝ) ^ ((997 : ℝ) / 3000))) :
    ∃ i ∈ range J, q ∈ Rp J i x := by
  obtain ⟨hqp, hzq, hqb⟩ := mem_primesRange.mp hq
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hx0 : (0 : ℝ) < x := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  set L := Real.logb x q
  have hxL : (x : ℝ) ^ L = q := Real.rpow_logb hx0 hx1.ne' hq0
  have hLa : 1 / 10 ≤ L := by
    rw [← Real.rpow_le_rpow_left_iff hx1, hxL]; exact hzq
  have hLb : L < 997 / 3000 := by
    rw [← Real.rpow_lt_rpow_left_iff hx1, hxL]; exact hqb
  set h := (997 / 3000 - 1 / 10 : ℝ) / J
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hh : 0 < h := div_pos (by norm_num) hJ0
  set i := ⌊(L - 1 / 10) / h⌋₊
  have hnn : 0 ≤ (L - 1 / 10) / h := div_nonneg (by linarith) hh.le
  have hiJ : i < J := by
    rw [Nat.floor_lt hnn, div_lt_iff₀ hh]
    have : (J : ℝ) * h = 997 / 3000 - 1 / 10 := by
      simp only [h]; field_simp
    linarith
  have hi1 : (i : ℝ) ≤ (L - 1 / 10) / h := Nat.floor_le hnn
  have hi2 : (L - 1 / 10) / h < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hi1
  rw [div_lt_iff₀ hh] at hi2
  refine ⟨i, mem_range.mpr hiJ, mem_primesRange.mpr ⟨hqp, ?_, ?_⟩⟩
  · rw [← hxL]
    refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
    show 1 / 10 + (i : ℝ) * h ≤ L
    linarith
  · rw [← hxL]
    refine Real.rpow_lt_rpow_of_exponent_lt hx1 ?_
    show L < 1 / 10 + ((i + 1 : ℕ) : ℝ) * h
    push_cast
    linarith

/-- `S₂` is at most the sum of the sifted sums of the pieces. -/
theorem S2_le_sum_pieces {J : ℕ} (hJ : 1 ≤ J) {x : ℕ} (hx : 2 ≤ x) :
    (S2 x : ℝ) ≤ ∑ i ∈ range J, LinearSieve.siftedSum (seqB J i x) (NChen x) (P1 x) := by
  simp only [siftedSum_seqB]
  unfold S2
  push_cast
  set f : ℕ → ℝ := fun q => (((primesIn x).filter fun p =>
    (∀ r ∈ P1 x, ¬ r ∣ 2 * p + 1) ∧ q ∣ 2 * p + 1).card : ℝ)
  have hf : ∀ q, 0 ≤ f q := fun q => Nat.cast_nonneg _
  show ∑ q ∈ primesRange (zChen x) ((x : ℝ) ^ ((997 : ℝ) / 3000)), f q ≤
    ∑ i ∈ range J, ∑ q ∈ Rp J i x, f q
  calc ∑ q ∈ primesRange (zChen x) ((x : ℝ) ^ ((997 : ℝ) / 3000)), f q
      ≤ ∑ q ∈ primesRange (zChen x) ((x : ℝ) ^ ((997 : ℝ) / 3000)),
          ∑ i ∈ range J, if q ∈ Rp J i x then f q else 0 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨i, hi, hqi⟩ := exists_piece hJ hx hq
        have := single_le_sum (f := fun i => if q ∈ Rp J i x then f q else 0)
          (fun j _ => by split_ifs; exacts [hf q, le_rfl]) hi
        simp only [hqi, ite_true] at this
        exact this
    _ = ∑ i ∈ range J, ∑ q ∈ (primesRange (zChen x) ((x : ℝ) ^ ((997 : ℝ) / 3000))).filter
          (fun q => q ∈ Rp J i x), f q := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (sum_filter _ _).symm
    _ ≤ ∑ i ∈ range J, ∑ q ∈ Rp J i x, f q :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
          (fun q hq => (mem_filter.mp hq).2) (fun q _ _ => hf q)

/-- **The small-prime correction `S₂`, upper bound**, conditional on
`linearSieve_obligation` and `siegelWalfisz_obligation`. For every `η > 0`, eventually
`S₂(x) ⩽ X₁·V₁(x^{1/10})·(2e^γ ∫_{1/10}^{997/3000} F₀(4.99 − 10t)/t dt + η)`. The upper
linear sieve on `J` power ranges of `q` (each at `u_i ∈ [1.66, 3.99]`), the Riemann sum
`riemann_upper`, and the power-range Mertens sums. A standard textbook step ([MS2017]
p. 31); not a positive Chen-weighted count, and nothing about Sophie Germain primes. -/
theorem chenSmall_upper (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (S2 x : ℝ) ≤ msLogWeightSum x * V1 (zChen x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) +
          η) := by
  intro η hη
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hEdef
  have hE : 0 < E := by positivity
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn Fu_continuousOn
  have hFM : ∀ t ∈ Set.Icc (1 / 10 : ℝ) (997 / 3000), Fu t ≤ M := fun t ht =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM t ht)
  have hM0 : 0 ≤ M := (Fu_pos (by norm_num : (1 / 10 : ℝ) ≤ 997 / 3000)).le.trans
    (hFM (1 / 10) ⟨le_rfl, by norm_num⟩)
  obtain ⟨J, hJ, hR⟩ := riemann_upper (show 0 < η / (3 * E) by positivity)
  set Lr := Real.log ((997 / 3000 : ℝ) / (1 / 10))
  have hLr := log_ratio_pos
  set η₁ := η / (3 * (Lr + 1))
  have hη₁ : 0 < η₁ := by positivity
  set η₂ := η / (3 * (J * (E * M + η₁) + 1))
  have hη₂ : 0 < η₂ := by positivity
  have hpiece : ∀ i ∈ range J, ∀ᶠ x : ℕ in atTop,
      LinearSieve.siftedSum (seqB J i x) (NChen x) (P1 x) ≤
        XB J i x * sieveV gInst (P1 x) * (E * ChenMargin.sieveF0 (uJ J i) + η₁) := by
    intro i hi
    have hi' := mem_range.mp hi
    filter_upwards [hLS _ _ _ _ _ _ _ _ (linearSieveHyp_piece hSW hJ hi') η₁ hη₁] with x hx
    exact hx.2 (uJ_mem hJ hi').1 (uJ_mem hJ hi').2
  have hsum : ∀ i ∈ range J, ∀ᶠ x : ℕ in atTop,
      ∑ q ∈ Rp J i x, gInst q ≤ Real.log (tJ J (i + 1) / tJ J i) + η₂ := by
    intro i _
    filter_upwards [sum_primesRange_inv_pred_bounds (tJ_pos J i) (tJ_lt_succ hJ i).le hη₂]
      with x hx
    unfold Rp gInst; exact hx.2
  filter_upwards [(eventually_all_finset (range J)).mpr hpiece,
    (eventually_all_finset (range J)).mpr hsum, eventually_ge_atTop 2] with x hP hS hx2
  have hX0 : 0 ≤ msLogWeightSum x :=
    le_trans (by have : (2 : ℝ) ≤ x := by exact_mod_cast hx2
                 have : 0 < Real.log x := Real.log_pos (by linarith)
                 positivity) (msLogWeightSum_ge_half x hx2)
  have hV0 : 0 ≤ V1 (zChen x) := (V1_pos _).le
  have hFi : ∀ i, ChenMargin.sieveF0 (uJ J i) = Fu (tJ J (i + 1)) := fun i => by
    unfold Fu uJ; congr 1; ring
  have hFpos : ∀ i ∈ range J, 0 ≤ E * Fu (tJ J (i + 1)) + η₁ := fun i _ => by
    have := Fu_pos (tJ_le hJ (show i + 1 ≤ J by have := mem_range.mp ‹i ∈ range J›; omega))
    positivity
  set Li := fun i : ℕ => Real.log (tJ J (i + 1) / tJ J i)
  have hkey : ∑ i ∈ range J, (Li i + η₂) * (E * Fu (tJ J (i + 1)) + η₁) ≤
      E * (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.chenG t) + η := by
    have hsplit : ∑ i ∈ range J, (Li i + η₂) * (E * Fu (tJ J (i + 1)) + η₁) =
        E * ∑ i ∈ range J, Li i * Fu (tJ J (i + 1)) + η₁ * ∑ i ∈ range J, Li i +
          η₂ * ∑ i ∈ range J, (E * Fu (tJ J (i + 1)) + η₁) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h1 : E * ∑ i ∈ range J, Li i * Fu (tJ J (i + 1)) ≤
        E * (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.chenG t) + η / 3 := by
      have := mul_le_mul_of_nonneg_left hR hE.le
      have he : E * (η / (3 * E)) = η / 3 := by field_simp
      linarith
    have h2 : η₁ * ∑ i ∈ range J, Li i ≤ η / 3 := by
      rw [sum_log_ratio hJ]
      show η / (3 * (Lr + 1)) * Lr ≤ η / 3
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : η₂ * ∑ i ∈ range J, (E * Fu (tJ J (i + 1)) + η₁) ≤ η / 3 := by
      have hb : ∑ i ∈ range J, (E * Fu (tJ J (i + 1)) + η₁) ≤ J * (E * M + η₁) := by
        calc ∑ i ∈ range J, (E * Fu (tJ J (i + 1)) + η₁) ≤ ∑ i ∈ range J, (E * M + η₁) :=
              sum_le_sum fun i hi => by
                have := hFM (tJ J (i + 1)) ⟨tJ_ge J _,
                  tJ_le hJ (by have := mem_range.mp hi; omega)⟩
                nlinarith
          _ = J * (E * M + η₁) := by rw [sum_const, card_range, nsmul_eq_mul]
      have hc : 0 ≤ (J : ℝ) * (E * M + η₁) := by positivity
      calc η₂ * ∑ i ∈ range J, (E * Fu (tJ J (i + 1)) + η₁) ≤ η₂ * (J * (E * M + η₁)) :=
            mul_le_mul_of_nonneg_left hb hη₂.le
        _ ≤ η / 3 := by
            show η / (3 * (J * (E * M + η₁) + 1)) * (J * (E * M + η₁)) ≤ η / 3
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    rw [hsplit]
    linarith
  calc (S2 x : ℝ) ≤ ∑ i ∈ range J, LinearSieve.siftedSum (seqB J i x) (NChen x) (P1 x) :=
        S2_le_sum_pieces hJ hx2
    _ ≤ ∑ i ∈ range J, XB J i x * sieveV gInst (P1 x) * (E * ChenMargin.sieveF0 (uJ J i) + η₁) :=
        sum_le_sum hP
    _ ≤ ∑ i ∈ range J, msLogWeightSum x * (Li i + η₂) * V1 (zChen x) *
          (E * Fu (tJ J (i + 1)) + η₁) := by
        refine sum_le_sum fun i hi => ?_
        rw [hFi, sieveV_P1]
        unfold XB
        refine mul_le_mul_of_nonneg_right ?_ (hFpos i hi)
        refine mul_le_mul_of_nonneg_right ?_ hV0
        exact mul_le_mul_of_nonneg_left (hS i hi) hX0
    _ = msLogWeightSum x * V1 (zChen x) *
          ∑ i ∈ range J, (Li i + η₂) * (E * Fu (tJ J (i + 1)) + η₁) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ msLogWeightSum x * V1 (zChen x) *
          (E * (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.chenG t) + η) :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg hX0 hV0)
    _ = _ := rfl

/-! ### WS5: the main and small terms together -/

/-- `2·M(1/1000)` split into the part bounded here and the switched part:
`2M = 2f₀(4.99) − ∫_{1/10}^{997/3000} F₀(4.99 − 10t)/t dt − (6/5)F₀(2.994)(δ(B₁)/2 + δ(B₂))`.
Unconditional (definitional). -/
theorem two_chenMargin_eq :
    2 * ChenMargin.chenMargin (1 / 1000) =
      2 * ChenMargin.sieveSmallF0 (499 / 100) -
        (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
        6 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
          (1 / 2 * ChenMargin.chenDelta1 (1 / 1000) + ChenMargin.chenDelta2 (1 / 1000)) := by
  unfold ChenMargin.chenMargin
  rw [show (1 : ℝ) / 3 - 1 / 1000 = 997 / 3000 by norm_num,
    show (5 : ℝ) - 10 * (1 / 1000) = 499 / 100 by norm_num,
    show (3 : ℝ) - 6 * (1 / 1000) = 2994 / 1000 by norm_num]
  ring

/-- **The main and small terms of Chen's sum together**, conditional on
`linearSieve_obligation` and `siegelWalfisz_obligation`. For every `η > 0`, eventually
`X₁·V₁(x^{1/10})·2e^γ·(2f₀(4.99) − ∫_{1/10}^{997/3000} F₀(4.99 − 10t)/t dt − η) ⩽ 2S₁ − S₂`.

This is the part of `2·M(1/1000)` (`two_chenMargin_eq`, Brief 73's `chenMargin`) without
the switched terms `(6/5)F₀(2.994)(δ(B₁)/2 + δ(B₂))`: those come from `S₃`, `S₄`, which
are not treated here. So this is **not** a positive Chen-weighted count, not Chen's
theorem, and says nothing about Sophie Germain primes. -/
theorem chenMainSmall_combined (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChen x) * (2 * Real.exp Real.eulerMascheroniConstant) *
        (2 * ChenMargin.sieveSmallF0 (499 / 100) -
          (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
          η) ≤
      2 * (S1 x : ℝ) - (S2 x : ℝ) := by
  intro η hη
  set E := 2 * Real.exp Real.eulerMascheroniConstant
  have hE : 0 < E := by positivity
  have hη' : 0 < E * η / 3 := by positivity
  filter_upwards [chenMain_lower hLS hSW _ hη', chenSmall_upper hLS hSW _ hη',
    eventually_ge_atTop 2] with x h1 h2 hx2
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hX0 : 0 ≤ msLogWeightSum x :=
    le_trans (by have : 0 < Real.log x := Real.log_pos (by linarith)
                 positivity) (msLogWeightSum_ge_half x hx2)
  have hXV : 0 ≤ msLogWeightSum x * V1 (zChen x) := mul_nonneg hX0 (V1_pos _).le
  set I := ∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t
  set XV := msLogWeightSum x * V1 (zChen x)
  nlinarith [h1, h2, mul_nonneg hXV hη'.le]

end PsiQ2.ChenSmallTerm
