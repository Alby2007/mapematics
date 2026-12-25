import PsiQ2.SophieGermain.LowerBound.ChenMainTermsGen
import PsiQ2.SophieGermain.LowerBound.ChenSmallTerm
import PsiQ2.SophieGermain.LowerBound.ChenMargin8

/-!
# Brief 98, WS3–WS4: the small-prime term `S₂` for general exponents, and the combination

**Conditional file.** `chenSmallGen_upper` and `chenMainSmallGen_combined` assume
`linearSieve_obligation` and `siegelWalfisz_obligation`, as the frozen `chenSmall_upper`
and `chenMainSmall_combined` do. The `_proved` instances discharge both with
`linearSieve_proved` and `siegelWalfisz_proved`.

`S2Gen α β x = Σ_{x^α ⩽ q < x^β} #{x < p ⩽ 2x : 2p + 1 free of odd primes below x^α,
q | 2p + 1}`. The range of `q` is cut into `J` power ranges `[x^{t_i}, x^{t_{i+1}})` of
`[α, β]`; each piece is sifted by the upper linear sieve at its own
`u_i = (θ − t_{i+1})/α`, `θ = 499/1000`. The hypotheses
* `0 < α < β`,
* `α + β ⩽ θ` (so `u_i ⩾ 1`, and `F₀((θ − t)/α)` is continuous on `[α, β]`),
* `θ ⩽ 6α` (so `u_i ⩽ 5`)

are those of `ChenAdmissible` (`pieces`) together with the upper sieve range. The proof is
Brief 74's with `1/10` replaced by `α` and `997/3000` by `β`; the instance data are reused
from `ChenMainTerms.lean` and `ChenSmallTerm.lean` unchanged.

`chenSmallGen_tenth` and `chenMainSmallGen_tenth` recover the frozen statements at
`(1/10, 997/3000)`, as checks. `two_chenMarginGen_eq` links the bracket to the general
margin. Not a positive Chen-weighted count; nothing about Sophie Germain primes.
-/

namespace PsiQ2.ChenSmallTermGen

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.ChenPositiveCount
  PsiQ2.MertensTwoSided PsiQ2.ChenMainTerms PsiQ2.ChenParamsGen PsiQ2.ChenMainTermsGen

/-! ### The partition and the Riemann sum -/

/-- The partition points `t_i = α + i·(β − α)/J`. -/
noncomputable def tJG (α β : ℝ) (J i : ℕ) : ℝ := α + i * ((β - α) / J)

/-- `F₀((θ − t)/α)`, `θ = 499/1000`. -/
noncomputable def FuG (α t : ℝ) : ℝ := ChenMargin.sieveF0 ((499 / 1000 - t) / α)

/-- The `S₂` integrand `F₀((θ − t)/α)/t`. -/
noncomputable def gG (α t : ℝ) : ℝ := FuG α t / t

section Mesh

variable {α β : ℝ}

theorem stepG_nonneg (hαβ : α < β) (J : ℕ) : (0 : ℝ) ≤ (β - α) / J :=
  div_nonneg (by linarith) (Nat.cast_nonneg J)

theorem tJG_zero (α β : ℝ) (J : ℕ) : tJG α β J 0 = α := by simp [tJG]

theorem tJG_self {J : ℕ} (hJ : 1 ≤ J) : tJG α β J J = β := by
  unfold tJG
  have : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  field_simp
  ring

theorem tJG_succ (J i : ℕ) : tJG α β J (i + 1) = tJG α β J i + (β - α) / J := by
  unfold tJG; push_cast; ring

theorem tJG_ge (hαβ : α < β) (J i : ℕ) : α ≤ tJG α β J i := by
  unfold tJG
  have := mul_nonneg (Nat.cast_nonneg i) (stepG_nonneg hαβ J)
  linarith

theorem tJG_le (hαβ : α < β) {J i : ℕ} (hJ : 1 ≤ J) (hi : i ≤ J) : tJG α β J i ≤ β := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have h1 : (i : ℝ) * ((β - α) / J) ≤ J * ((β - α) / J) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (stepG_nonneg hαβ J)
  have h2 : (J : ℝ) * ((β - α) / J) = β - α := by field_simp
  unfold tJG
  linarith

theorem tJG_lt_succ (hαβ : α < β) {J : ℕ} (hJ : 1 ≤ J) (i : ℕ) :
    tJG α β J i < tJG α β J (i + 1) := by
  rw [tJG_succ]
  have : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have : (0 : ℝ) < (β - α) / J := div_pos (by linarith) this
  linarith

theorem tJG_pos (hα : 0 < α) (hαβ : α < β) (J i : ℕ) : 0 < tJG α β J i :=
  lt_of_lt_of_le hα (tJG_ge hαβ J i)

theorem FuG_pos (hα : 0 < α) {t : ℝ} (ht : t < 499 / 1000) : 0 < FuG α t :=
  ChenSmallTerm.sieveF0_pos (div_pos (by linarith) hα)

theorem FuG_continuousOn (hα : 0 < α) (hβ : α + β ≤ 499 / 1000) :
    ContinuousOn (FuG α) (Set.Icc α β) := by
  refine ChenMargin.sieveF0_continuousOn.comp
    (((continuous_const.sub continuous_id).div_const α).continuousOn) ?_
  intro t ht
  simp only [Set.mem_Ioi]
  exact div_pos (by linarith [ht.2]) hα

theorem gG_intervalIntegrable (hα : 0 < α) (hβ : α + β ≤ 499 / 1000) {a b : ℝ}
    (ha : α ≤ a) (hab : a ≤ b) (hb : b ≤ β) :
    IntervalIntegrable (gG α) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.div ((FuG_continuousOn hα hβ).mono (Set.Icc_subset_Icc ha hb))
    continuousOn_id fun t ht => ?_
  exact (lt_of_lt_of_le hα (ha.trans ht.1)).ne'

/-- One piece of the Riemann sum, as `ChenSmallTerm.riemann_piece`. -/
theorem riemannG_piece (hα : 0 < α) (hαβ : α < β) (hβ : α + β ≤ 499 / 1000)
    {J i : ℕ} (hJ : 1 ≤ J) (hi : i < J) {ε' δ : ℝ}
    (hδ : ∀ s ∈ Set.Icc α β, ∀ t ∈ Set.Icc α β, dist s t ≤ δ → dist (FuG α s) (FuG α t) ≤ ε')
    (hmesh : (β - α) / (J : ℝ) ≤ δ) :
    Real.log (tJG α β J (i + 1) / tJG α β J i) * FuG α (tJG α β J (i + 1)) ≤
      (∫ t in (tJG α β J i)..(tJG α β J (i + 1)), gG α t) +
        ε' * Real.log (tJG α β J (i + 1) / tJG α β J i) := by
  set a := tJG α β J i
  set b := tJG α β J (i + 1)
  have ha : α ≤ a := tJG_ge hαβ J i
  have ha0 : 0 < a := tJG_pos hα hαβ J i
  have hab : a < b := tJG_lt_succ hαβ hJ i
  have hb : b ≤ β := tJG_le hαβ hJ (by omega)
  have hb0 : 0 < b := by linarith
  have hinv := ChenSmallTerm.inv_intervalIntegrable ha0 hab.le
  have hG := gG_intervalIntegrable hα hβ ha hab.le hb
  have e1 : Real.log (b / a) * FuG α b = ∫ t in a..b, FuG α b * t⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0]; ring
  have e2 : (∫ t in a..b, gG α t + ε' * t⁻¹) =
      (∫ t in a..b, gG α t) + ε' * Real.log (b / a) := by
    rw [intervalIntegral.integral_add hG (hinv.const_mul ε'),
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0]
  rw [e1, ← e2]
  refine intervalIntegral.integral_mono_on hab.le (hinv.const_mul _)
    (hG.add (hinv.const_mul ε')) fun t ht => ?_
  have ht0 : 0 < t := by linarith [ht.1]
  have hdist : dist b t ≤ δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.2])]
    have : b - a = (β - α) / (J : ℝ) := by
      show tJG α β J (i + 1) - tJG α β J i = _; rw [tJG_succ]; ring
    linarith [ht.1]
  have hF := hδ b ⟨by linarith, hb⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hdist
  rw [Real.dist_eq, abs_le] at hF
  have hinv0 : 0 ≤ t⁻¹ := (inv_pos.mpr ht0).le
  have := mul_le_mul_of_nonneg_right (show FuG α b ≤ FuG α t + ε' by linarith [hF.2]) hinv0
  show FuG α b * t⁻¹ ≤ FuG α t / t + ε' * t⁻¹
  rw [div_eq_mul_inv]
  linarith

theorem sum_log_ratioG (hα : 0 < α) (hαβ : α < β) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ i ∈ range J, Real.log (tJG α β J (i + 1) / tJG α β J i) = Real.log (β / α) := by
  have h : ∀ i ∈ range J, Real.log (tJG α β J (i + 1) / tJG α β J i) =
      Real.log (tJG α β J (i + 1)) - Real.log (tJG α β J i) := fun i _ =>
    Real.log_div (tJG_pos hα hαβ J _).ne' (tJG_pos hα hαβ J _).ne'
  rw [sum_congr rfl h, sum_range_sub (fun i => Real.log (tJG α β J i)), tJG_self hJ, tJG_zero,
    ← Real.log_div (by linarith) hα.ne']

theorem log_ratioG_pos (hα : 0 < α) (hαβ : α < β) : 0 < Real.log (β / α) :=
  Real.log_pos (by rw [one_lt_div hα]; exact hαβ)

/-- **The Riemann sum**, as `ChenSmallTerm.riemann_upper`, on `[α, β]`. -/
theorem riemannG_upper (hα : 0 < α) (hαβ : α < β) (hβ : α + β ≤ 499 / 1000) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ J : ℕ, 1 ≤ J ∧
      ∑ i ∈ range J, Real.log (tJG α β J (i + 1) / tJG α β J i) * FuG α (tJG α β J (i + 1)) ≤
        (∫ t in α..β, gG α t) + ε := by
  set Lr := Real.log (β / α)
  have hLr := log_ratioG_pos hα hαβ
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (FuG_continuousOn hα hβ)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp huc (ε / Lr) (div_pos hε hLr)
  set J := ⌈(β - α) / δ⌉₊ + 1
  have hJ : 1 ≤ J := by omega
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hmesh : (β - α) / (J : ℝ) ≤ δ := by
    rw [div_le_iff₀ hJ0]
    have h1 : (β - α) / δ ≤ ⌈(β - α) / δ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(β - α) / δ⌉₊ : ℕ) : ℝ) ≤ J := by
      exact_mod_cast (by omega : ⌈(β - α) / δ⌉₊ ≤ J)
    rw [div_le_iff₀ hδ0] at h1
    nlinarith
  refine ⟨J, hJ, ?_⟩
  have hint : ∀ k < J, IntervalIntegrable (gG α) MeasureTheory.volume
      (tJG α β J k) (tJG α β J (k + 1)) := fun k hk =>
    gG_intervalIntegrable hα hβ (tJG_ge hαβ J k) (tJG_lt_succ hαβ hJ k).le
      (tJG_le hαβ hJ (by omega))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [tJG_zero, tJG_self hJ] at hsum
  calc ∑ i ∈ range J, Real.log (tJG α β J (i + 1) / tJG α β J i) * FuG α (tJG α β J (i + 1))
      ≤ ∑ i ∈ range J, ((∫ t in (tJG α β J i)..(tJG α β J (i + 1)), gG α t) +
          ε / Lr * Real.log (tJG α β J (i + 1) / tJG α β J i)) :=
        sum_le_sum fun i hi => riemannG_piece hα hαβ hβ hJ (mem_range.mp hi) hδ hmesh
    _ = (∫ t in α..β, gG α t) + ε := by
        rw [sum_add_distrib, hsum, ← mul_sum, sum_log_ratioG hα hαβ hJ,
          div_mul_cancel₀ ε hLr.ne']

end Mesh

/-! ### The pieces -/

/-- The primes of the `i`-th power range `[x^{t_i}, x^{t_{i+1}})`. -/
noncomputable def RpG (α β : ℝ) (J i x : ℕ) : Finset ℕ :=
  primesRange ((x : ℝ) ^ tJG α β J i) ((x : ℝ) ^ tJG α β J (i + 1))

/-- The level exponent of the `i`-th piece, `u_i = (θ − t_{i+1})/α`. -/
noncomputable def uJG (α β : ℝ) (J i : ℕ) : ℝ := (499 / 1000 - tJG α β J (i + 1)) / α

/-- The weighted sequence of the `i`-th piece. -/
noncomputable def seqBG (α β : ℝ) (J i x m : ℕ) : ℝ :=
  ∑ q ∈ RpG α β J i x, if q ∣ m then seqA x m else 0

/-- The main term of the `i`-th piece, `X₁·Σ_{q ∈ R_i} 1/(q − 1)`. -/
noncomputable def XBG (α β : ℝ) (J i x : ℕ) : ℝ := msLogWeightSum x * ∑ q ∈ RpG α β J i x, gInst q

/-- **`S₂` for general exponents**:
`Σ_{x^α ⩽ q < x^β} #{x < p ⩽ 2x : 2p + 1 counted in S1Gen α, q | 2p + 1}`. -/
noncomputable def S2Gen (α β : ℝ) (x : ℕ) : ℕ :=
  ∑ q ∈ primesRange (zChenGen α x) ((x : ℝ) ^ β),
    ((primesIn x).filter fun p => (∀ r ∈ P1Gen α x, ¬ r ∣ 2 * p + 1) ∧ q ∣ 2 * p + 1).card

theorem S2Gen_frozen : S2Gen (1 / 10) (997 / 3000) = ChenSmallTerm.S2 := rfl

theorem sum_seqBG_filter (α β : ℝ) (J i x : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ m ∈ (Icc 1 (NChen x)).filter Q, seqBG α β J i x m =
      ∑ q ∈ RpG α β J i x,
        (((primesIn x).filter fun p => Q (2 * p + 1) ∧ q ∣ 2 * p + 1).card : ℝ) := by
  unfold seqBG
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, filter_filter]
  exact sum_seqA_filter x (fun n => Q n ∧ q ∣ n)

theorem siftedSum_seqBG (α β : ℝ) (J i x : ℕ) :
    LinearSieve.siftedSum (seqBG α β J i x) (NChen x) (P1Gen α x) =
      ∑ q ∈ RpG α β J i x, (((primesIn x).filter fun p =>
        (∀ r ∈ P1Gen α x, ¬ r ∣ 2 * p + 1) ∧ q ∣ 2 * p + 1).card : ℝ) := by
  unfold LinearSieve.siftedSum
  exact sum_seqBG_filter α β J i x (fun n => ∀ p ∈ P1Gen α x, ¬ p ∣ n)

section Pieces

variable {α β : ℝ}

theorem zChenGen_le_of_mem_RpG (hαβ : α < β) {J i x q : ℕ} (hx : 1 ≤ x)
    (hq : q ∈ RpG α β J i x) : zChenGen α x ≤ q := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  refine le_trans ?_ (mem_primesRange.mp hq).2.1
  exact Real.rpow_le_rpow_of_exponent_le hx1 (tJG_ge hαβ J i)

/-- **Axiom 1 for a piece**: the remainder at `d = ∏ S` is `Σ_{q ∈ R_i} r_{q d}`. -/
theorem sieveRemainder_seqBG (hαβ : α < β) {J i x : ℕ} (hx : 1 ≤ x) (S : Finset ℕ)
    (hS : S ⊆ P1Gen α x) :
    sieveRemainder (seqBG α β J i x) (NChen x) (XBG α β J i x) gInst S =
      ∑ q ∈ RpG α β J i x, msRemainder x (∏ r ∈ insert q S, r) := by
  unfold sieveRemainder XBG divSum
  rw [sum_seqBG_filter]
  have hSp : ∀ r ∈ S, r.Prime := fun r hr => (mem_P1Gen.mp (hS hr)).1
  have hterm : ∀ q ∈ RpG α β J i x, (((primesIn x).filter fun p =>
      (∏ r ∈ S, r) ∣ 2 * p + 1 ∧ q ∣ 2 * p + 1).card : ℝ) =
      msLogWeightSum x * (gInst q * ∏ r ∈ S, gInst r) +
        msRemainder x (∏ r ∈ insert q S, r) := by
    intro q hq
    have hqp : q.Prime := (mem_primesRange.mp hq).1
    have hqS : q ∉ S := fun h => by
      have h1 := (mem_P1Gen.mp (hS h)).2.2
      have h2 := zChenGen_le_of_mem_RpG hαβ hx hq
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
  have hsplit : ∑ q ∈ RpG α β J i x, msLogWeightSum x * (gInst q * ∏ r ∈ S, gInst r) =
      msLogWeightSum x * (∑ q ∈ RpG α β J i x, gInst q) * ∏ r ∈ S, gInst r := by
    rw [mul_assoc, sum_mul, mul_sum]
  rw [hsplit]
  ring

/-- **Axiom 3 for a piece**: the pairs `(S, q)` give distinct odd squarefree moduli
`q·∏S ⩽ x^{0.499}`. -/
theorem remainder_pieceG_le (hα : 0 < α) (hαβ : α < β) {J i x : ℕ} (hx : 1 ≤ x)
    (hz : 3 ≤ zChenGen α x) :
    ∑ S ∈ (P1Gen α x).powerset.filter
        (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChenGen α x ^ uJG α β J i),
      |sieveRemainder (seqBG α β J i x) (NChen x) (XBG α β J i x) gInst S| ≤
    ∑ r ∈ (Icc 1 ⌊2 * (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ)⌋₊).filter (fun r => Odd r),
      |msRemainder x r| := by
  set Ds := (P1Gen α x).powerset.filter
    (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ zChenGen α x ^ uJG α β J i)
  have hsub : ∀ S ∈ Ds, S ⊆ P1Gen α x := fun S hS => mem_powerset.mp (mem_filter.mp hS).1
  have hlt : ∀ S ∈ Ds, ∀ q ∈ RpG α β J i x, ∀ r ∈ S, (r : ℝ) < q := fun S hS q hq r hr =>
    lt_of_lt_of_le (mem_P1Gen.mp (hsub S hS hr)).2.2 (zChenGen_le_of_mem_RpG hαβ hx hq)
  have hinj : Set.InjOn (fun p : Finset ℕ × ℕ => insert p.2 p.1)
      ((Ds ×ˢ RpG α β J i x : Finset (Finset ℕ × ℕ)) : Set (Finset ℕ × ℕ)) := by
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
  calc ∑ S ∈ Ds, |sieveRemainder (seqBG α β J i x) (NChen x) (XBG α β J i x) gInst S|
      = ∑ S ∈ Ds, |∑ q ∈ RpG α β J i x, msRemainder x (∏ r ∈ insert q S, r)| :=
        sum_congr rfl fun S hS => by rw [sieveRemainder_seqBG hαβ hx S (hsub S hS)]
    _ ≤ ∑ S ∈ Ds, ∑ q ∈ RpG α β J i x, |msRemainder x (∏ r ∈ insert q S, r)| :=
        sum_le_sum fun S _ => abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ Ds ×ˢ RpG α β J i x, |msRemainder x (∏ r ∈ insert p.2 p.1, r)| :=
        (sum_product Ds (RpG α β J i x) (fun p => |msRemainder x (∏ r ∈ insert p.2 p.1, r)|)).symm
    _ = ∑ T ∈ (Ds ×ˢ RpG α β J i x).image (fun p : Finset ℕ × ℕ => insert p.2 p.1),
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
            have := zChenGen_le_of_mem_RpG hαβ hx hq
            norm_num at this
            linarith
          · exact ⟨(mem_P1Gen.mp (hsub S hS h)).1, (mem_P1Gen.mp (hsub S hS h)).2.1⟩
        · intro T hT
          obtain ⟨⟨S, q⟩, hp, rfl⟩ := mem_image.mp hT
          obtain ⟨hS, hq⟩ := mem_product.mp hp
          simp only at hS hq ⊢
          have hqS : q ∉ S := fun h => lt_irrefl _ (hlt S hS q hq q h)
          have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
          rw [prod_insert hqS]
          push_cast
          have h1 : (q : ℝ) ≤ (x : ℝ) ^ tJG α β J (i + 1) := (mem_primesRange.mp hq).2.2.le
          have h2 := (mem_filter.mp hS).2
          rw [zChenGen_rpow] at h2
          push_cast at h2
          have h3 : (q : ℝ) * ∏ r ∈ S, (r : ℝ) ≤
              (x : ℝ) ^ tJG α β J (i + 1) * (x : ℝ) ^ (α * uJG α β J i) :=
            mul_le_mul h1 h2 (prod_nonneg fun _ _ => Nat.cast_nonneg _)
              (Real.rpow_nonneg hx0.le _)
          rw [← Real.rpow_add hx0, show tJG α β J (i + 1) + α * uJG α β J i = 1 / 2 - 1 / 1000 by
            unfold uJG; field_simp; ring] at h3
          have h4 : (0 : ℝ) ≤ (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ) := Real.rpow_nonneg hx0.le _
          linarith

theorem log_ratio_pieceG_pos (hα : 0 < α) (hαβ : α < β) {J : ℕ} (hJ : 1 ≤ J) (i : ℕ) :
    0 < Real.log (tJG α β J (i + 1) / tJG α β J i) := by
  apply Real.log_pos
  rw [one_lt_div (tJG_pos hα hαβ J i)]
  exact tJG_lt_succ hαβ hJ i

/-- The piece levels lie in the upper-sieve range: `1 ⩽ u_i ⩽ 5`. -/
theorem uJG_mem (hα : 0 < α) (hαβ : α < β) (hβ : α + β ≤ 499 / 1000)
    (h6 : 499 / 1000 ≤ 6 * α) {J i : ℕ} (hJ : 1 ≤ J) (hi : i < J) :
    1 ≤ uJG α β J i ∧ uJG α β J i ≤ 5 := by
  have h1 := tJG_ge hαβ J (i + 1)
  have h2 := tJG_le hαβ hJ (show i + 1 ≤ J by omega)
  unfold uJG
  constructor
  · rw [le_div_iff₀ hα]; linarith
  · rw [div_le_iff₀ hα]; linarith

/-- **Each piece satisfies the hypotheses of the linear sieve** at `u_i`, conditional on
`siegelWalfisz_obligation` (Axiom 3). -/
theorem linearSieveHyp_pieceG (hSW : siegelWalfisz_obligation) (hα : 0 < α) (hαβ : α < β)
    {J : ℕ} (hJ : 1 ≤ J) (i : ℕ) :
    LinearSieveHyp NChen (seqBG α β J i) (P1Gen α) gInst (XBG α β J i) (zChenGen α)
      (uJG α β J i) dimConst := by
  set L := Real.log (tJG α β J (i + 1) / tJG α β J i)
  have hL := log_ratio_pieceG_pos hα hαβ hJ i
  have hbounds := sum_primesRange_inv_pred_bounds (tJG_pos hα hαβ J i)
    (tJG_lt_succ hαβ hJ i).le (show 0 < L / 2 by positivity)
  have hsize : ∀ᶠ x : ℕ in atTop, L / 4 * x / Real.log x ≤ XBG α β J i x ∧
      XBG α β J i x ≤ max 1 (2 * L) * x := by
    filter_upwards [hbounds, eventually_ge_atTop 2] with x hb hx2
    have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hX1 := msLogWeightSum_ge_half x hx2
    have hX2 := msLogWeightSum_le x hx2
    have hX0 : 0 ≤ msLogWeightSum x := le_trans (by positivity) hX1
    have hs1 : L / 2 ≤ ∑ q ∈ RpG α β J i x, gInst q := by
      have := hb.1; unfold RpG gInst; linarith
    have hs2 : ∑ q ∈ RpG α β J i x, gInst q ≤ 2 * L := by
      have := hb.2; unfold RpG gInst; linarith
    unfold XBG
    constructor
    · calc L / 4 * x / Real.log x = 1 / 2 * x / Real.log x * (L / 2) := by ring
        _ ≤ msLogWeightSum x * ∑ q ∈ RpG α β J i x, gInst q :=
          mul_le_mul hX1 hs1 (by positivity) hX0
    · calc msLogWeightSum x * ∑ q ∈ RpG α β J i x, gInst q ≤ x * (2 * L) :=
            mul_le_mul hX2 hs2 (by linarith) (Nat.cast_nonneg x)
        _ ≤ max 1 (2 * L) * x := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg x)
  obtain ⟨hpow, htend, hrem⟩ := size_transfer (by positivity : 0 < L / 4) (le_max_left _ _)
    hsize
  have hztend : Tendsto (zChenGen α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  refine ⟨fun x m => sum_nonneg fun q _ => ?_, ?_, ?_, dimConst_pos.le, ?_, hztend, htend,
    ?_, ?_⟩
  · split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · intro x p hp
    obtain ⟨hpr, -, hlt⟩ := mem_P1Gen.mp hp
    exact ⟨hpr, hlt.le⟩
  · exact fun x p hp => gInst_mem (three_le_of_mem_oddPrimesBelow hp)
  · intro x y₁ y₂ h1 h12
    exact axiom2_inst (P1Gen α x) (fun q hq => ⟨(mem_P1Gen.mp hq).1, (mem_P1Gen.mp hq).2.1⟩)
      y₁ y₂ h1 h12
  · have hθ : α * uJG α β J i < 1 := by
      have e : α * uJG α β J i = 499 / 1000 - tJG α β J (i + 1) := by
        unfold uJG; field_simp
      rw [e]; have := tJG_pos hα hαβ J (i + 1); linarith
    filter_upwards [hpow (α * uJG α β J i) hθ] with x hx
    rw [zChenGen_rpow]; exact hx
  · intro A hA
    obtain ⟨x₀, hx₀⟩ :=
      ChenDistribution.chenRemainder_sum_le_of_siegelWalfisz hSW (A + 2) (1 / 1000)
        (by linarith) (by norm_num)
    filter_upwards [hrem A hA, eventually_ge_atTop x₀, eventually_ge_atTop 1,
      hztend.eventually_ge_atTop 3] with x hx hx0 hx1 hz
    exact (remainder_pieceG_le hα hαβ hx1 hz).trans ((hx₀ x hx0).trans hx)

/-! ### Assembly -/

/-- Every prime of `[x^α, x^β)` lies in one of the `J` pieces. -/
theorem exists_pieceG (hαβ : α < β) {J : ℕ} (hJ : 1 ≤ J) {x q : ℕ} (hx : 2 ≤ x)
    (hq : q ∈ primesRange (zChenGen α x) ((x : ℝ) ^ β)) :
    ∃ i ∈ range J, q ∈ RpG α β J i x := by
  obtain ⟨hqp, hzq, hqb⟩ := mem_primesRange.mp hq
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hx0 : (0 : ℝ) < x := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  set L := Real.logb x q
  have hxL : (x : ℝ) ^ L = q := Real.rpow_logb hx0 hx1.ne' hq0
  have hLa : α ≤ L := by
    rw [← Real.rpow_le_rpow_left_iff hx1, hxL]; exact hzq
  have hLb : L < β := by
    rw [← Real.rpow_lt_rpow_left_iff hx1, hxL]; exact hqb
  set h := (β - α : ℝ) / J
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hh : 0 < h := div_pos (by linarith) hJ0
  set i := ⌊(L - α) / h⌋₊
  have hnn : 0 ≤ (L - α) / h := div_nonneg (by linarith) hh.le
  have hiJ : i < J := by
    rw [Nat.floor_lt hnn, div_lt_iff₀ hh]
    have : (J : ℝ) * h = β - α := by
      simp only [h]; field_simp
    linarith
  have hi1 : (i : ℝ) ≤ (L - α) / h := Nat.floor_le hnn
  have hi2 : (L - α) / h < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hi1
  rw [div_lt_iff₀ hh] at hi2
  refine ⟨i, mem_range.mpr hiJ, mem_primesRange.mpr ⟨hqp, ?_, ?_⟩⟩
  · rw [← hxL]
    refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
    show α + (i : ℝ) * h ≤ L
    linarith
  · rw [← hxL]
    refine Real.rpow_lt_rpow_of_exponent_lt hx1 ?_
    show L < α + ((i + 1 : ℕ) : ℝ) * h
    push_cast
    linarith

/-- `S₂` is at most the sum of the sifted sums of the pieces. -/
theorem S2Gen_le_sum_pieces (hαβ : α < β) {J : ℕ} (hJ : 1 ≤ J) {x : ℕ}
    (hx : 2 ≤ x) :
    (S2Gen α β x : ℝ) ≤
      ∑ i ∈ range J, LinearSieve.siftedSum (seqBG α β J i x) (NChen x) (P1Gen α x) := by
  simp only [siftedSum_seqBG]
  unfold S2Gen
  push_cast
  set f : ℕ → ℝ := fun q => (((primesIn x).filter fun p =>
    (∀ r ∈ P1Gen α x, ¬ r ∣ 2 * p + 1) ∧ q ∣ 2 * p + 1).card : ℝ)
  have hf : ∀ q, 0 ≤ f q := fun q => Nat.cast_nonneg _
  show ∑ q ∈ primesRange (zChenGen α x) ((x : ℝ) ^ β), f q ≤
    ∑ i ∈ range J, ∑ q ∈ RpG α β J i x, f q
  calc ∑ q ∈ primesRange (zChenGen α x) ((x : ℝ) ^ β), f q
      ≤ ∑ q ∈ primesRange (zChenGen α x) ((x : ℝ) ^ β),
          ∑ i ∈ range J, if q ∈ RpG α β J i x then f q else 0 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨i, hi, hqi⟩ := exists_pieceG hαβ hJ hx hq
        have := single_le_sum (f := fun i => if q ∈ RpG α β J i x then f q else 0)
          (fun j _ => by split_ifs; exacts [hf q, le_rfl]) hi
        simp only [hqi, ite_true] at this
        exact this
    _ = ∑ i ∈ range J, ∑ q ∈ (primesRange (zChenGen α x) ((x : ℝ) ^ β)).filter
          (fun q => q ∈ RpG α β J i x), f q := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (sum_filter _ _).symm
    _ ≤ ∑ i ∈ range J, ∑ q ∈ RpG α β J i x, f q :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
          (fun q hq => (mem_filter.mp hq).2) (fun q _ _ => hf q)

end Pieces

/-! ### WS3: the upper bound for `S₂` -/

/-- **The small-prime term `S₂` for general exponents, upper bound**, conditional on
`linearSieve_obligation` and `siegelWalfisz_obligation`. For `0 < α < β`, `α + β ⩽ θ` and
`θ ⩽ 6α` (`θ = 499/1000`), and every `η > 0`, eventually
`S2Gen α β x ⩽ X₁·V₁(x^α)·(2e^γ ∫_α^β F₀((θ − t)/α)/t dt + η)`. Brief 74's argument on
`[α, β]`. Not a positive Chen-weighted count. -/
theorem chenSmallGen_upper (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : α + β ≤ 499 / 1000) (h6 : 499 / 1000 ≤ 6 * α) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (S2Gen α β x : ℝ) ≤ msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t) + η) := by
  intro η hη
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hEdef
  have hE : 0 < E := by positivity
  have hβθ : β < 499 / 1000 := by linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (FuG_continuousOn hα hβ)
  have hFM : ∀ t ∈ Set.Icc α β, FuG α t ≤ M := fun t ht =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM t ht)
  have hM0 : 0 ≤ M := (FuG_pos hα (by linarith : α < 499 / 1000)).le.trans
    (hFM α ⟨le_rfl, hαβ.le⟩)
  obtain ⟨J, hJ, hR⟩ := riemannG_upper hα hαβ hβ (show 0 < η / (3 * E) by positivity)
  set Lr := Real.log (β / α)
  have hLr := log_ratioG_pos hα hαβ
  set η₁ := η / (3 * (Lr + 1))
  have hη₁ : 0 < η₁ := by positivity
  set η₂ := η / (3 * (J * (E * M + η₁) + 1))
  have hη₂ : 0 < η₂ := by positivity
  have hpiece : ∀ i ∈ range J, ∀ᶠ x : ℕ in atTop,
      LinearSieve.siftedSum (seqBG α β J i x) (NChen x) (P1Gen α x) ≤
        XBG α β J i x * sieveV gInst (P1Gen α x) * (E * ChenMargin.sieveF0 (uJG α β J i) + η₁) := by
    intro i hi
    have hi' := mem_range.mp hi
    filter_upwards [hLS _ _ _ _ _ _ _ _ (linearSieveHyp_pieceG hSW hα hαβ hJ i) η₁ hη₁] with x hx
    exact hx.2 (uJG_mem hα hαβ hβ h6 hJ hi').1 (uJG_mem hα hαβ hβ h6 hJ hi').2
  have hsum : ∀ i ∈ range J, ∀ᶠ x : ℕ in atTop,
      ∑ q ∈ RpG α β J i x, gInst q ≤ Real.log (tJG α β J (i + 1) / tJG α β J i) + η₂ := by
    intro i _
    filter_upwards [sum_primesRange_inv_pred_bounds (tJG_pos hα hαβ J i)
      (tJG_lt_succ hαβ hJ i).le hη₂] with x hx
    unfold RpG gInst; exact hx.2
  filter_upwards [(eventually_all_finset (range J)).mpr hpiece,
    (eventually_all_finset (range J)).mpr hsum, eventually_ge_atTop 2] with x hP hS hx2
  have hX0 : 0 ≤ msLogWeightSum x :=
    le_trans (by have : (2 : ℝ) ≤ x := by exact_mod_cast hx2
                 have : 0 < Real.log x := Real.log_pos (by linarith)
                 positivity) (msLogWeightSum_ge_half x hx2)
  have hV0 : 0 ≤ V1 (zChenGen α x) := (V1_pos _).le
  have hFi : ∀ i, ChenMargin.sieveF0 (uJG α β J i) = FuG α (tJG α β J (i + 1)) := fun i => rfl
  have hFpos : ∀ i ∈ range J, 0 ≤ E * FuG α (tJG α β J (i + 1)) + η₁ := fun i hi => by
    have := FuG_pos hα (lt_of_le_of_lt
      (tJG_le hαβ hJ (show i + 1 ≤ J by have := mem_range.mp hi; omega)) hβθ)
    positivity
  set Li := fun i : ℕ => Real.log (tJG α β J (i + 1) / tJG α β J i)
  have hkey : ∑ i ∈ range J, (Li i + η₂) * (E * FuG α (tJG α β J (i + 1)) + η₁) ≤
      E * (∫ t in α..β, gG α t) + η := by
    have hsplit : ∑ i ∈ range J, (Li i + η₂) * (E * FuG α (tJG α β J (i + 1)) + η₁) =
        E * ∑ i ∈ range J, Li i * FuG α (tJG α β J (i + 1)) + η₁ * ∑ i ∈ range J, Li i +
          η₂ * ∑ i ∈ range J, (E * FuG α (tJG α β J (i + 1)) + η₁) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h1 : E * ∑ i ∈ range J, Li i * FuG α (tJG α β J (i + 1)) ≤
        E * (∫ t in α..β, gG α t) + η / 3 := by
      have := mul_le_mul_of_nonneg_left hR hE.le
      have he : E * (η / (3 * E)) = η / 3 := by field_simp
      linarith
    have h2 : η₁ * ∑ i ∈ range J, Li i ≤ η / 3 := by
      rw [sum_log_ratioG hα hαβ hJ]
      show η / (3 * (Lr + 1)) * Lr ≤ η / 3
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : η₂ * ∑ i ∈ range J, (E * FuG α (tJG α β J (i + 1)) + η₁) ≤ η / 3 := by
      have hb : ∑ i ∈ range J, (E * FuG α (tJG α β J (i + 1)) + η₁) ≤ J * (E * M + η₁) := by
        calc ∑ i ∈ range J, (E * FuG α (tJG α β J (i + 1)) + η₁)
            ≤ ∑ i ∈ range J, (E * M + η₁) :=
              sum_le_sum fun i hi => by
                have := hFM (tJG α β J (i + 1)) ⟨tJG_ge hαβ J _,
                  tJG_le hαβ hJ (by have := mem_range.mp hi; omega)⟩
                nlinarith
          _ = J * (E * M + η₁) := by rw [sum_const, card_range, nsmul_eq_mul]
      have hc : 0 ≤ (J : ℝ) * (E * M + η₁) := by positivity
      calc η₂ * ∑ i ∈ range J, (E * FuG α (tJG α β J (i + 1)) + η₁)
          ≤ η₂ * (J * (E * M + η₁)) := mul_le_mul_of_nonneg_left hb hη₂.le
        _ ≤ η / 3 := by
            show η / (3 * (J * (E * M + η₁) + 1)) * (J * (E * M + η₁)) ≤ η / 3
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    rw [hsplit]
    linarith
  calc (S2Gen α β x : ℝ)
      ≤ ∑ i ∈ range J, LinearSieve.siftedSum (seqBG α β J i x) (NChen x) (P1Gen α x) :=
        S2Gen_le_sum_pieces hαβ hJ hx2
    _ ≤ ∑ i ∈ range J, XBG α β J i x * sieveV gInst (P1Gen α x) *
          (E * ChenMargin.sieveF0 (uJG α β J i) + η₁) := sum_le_sum hP
    _ ≤ ∑ i ∈ range J, msLogWeightSum x * (Li i + η₂) * V1 (zChenGen α x) *
          (E * FuG α (tJG α β J (i + 1)) + η₁) := by
        refine sum_le_sum fun i hi => ?_
        rw [hFi, sieveV_P1Gen]
        unfold XBG
        refine mul_le_mul_of_nonneg_right ?_ (hFpos i hi)
        refine mul_le_mul_of_nonneg_right ?_ hV0
        exact mul_le_mul_of_nonneg_left (hS i hi) hX0
    _ = msLogWeightSum x * V1 (zChenGen α x) *
          ∑ i ∈ range J, (Li i + η₂) * (E * FuG α (tJG α β J (i + 1)) + η₁) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ msLogWeightSum x * V1 (zChenGen α x) * (E * (∫ t in α..β, gG α t) + η) :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg hX0 hV0)
    _ = _ := rfl

/-- `chenSmallGen_upper` with both obligations discharged. Unconditional. -/
theorem chenSmallGen_upper_proved {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hβ : α + β ≤ 499 / 1000) (h6 : 499 / 1000 ≤ 6 * α) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (S2Gen α β x : ℝ) ≤ msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t) + η) :=
  chenSmallGen_upper linearSieve_proved siegelWalfisz_proved hα hαβ hβ h6

/-- **The instance at `(1/8, 3/10)`**, conditional on the obligations. -/
theorem chenSmall8_upper (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (S2Gen (1 / 8) (3 / 10) x : ℝ) ≤ msLogWeightSum x * V1 (zChenGen (1 / 8) x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (∫ t in (1 / 8 : ℝ)..(3 / 10), ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t) +
          η) :=
  chenSmallGen_upper hLS hSW (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `chenSmall8_upper` with both obligations discharged. Unconditional. -/
theorem chenSmall8_upper_proved :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (S2Gen (1 / 8) (3 / 10) x : ℝ) ≤ msLogWeightSum x * V1 (zChenGen (1 / 8) x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (∫ t in (1 / 8 : ℝ)..(3 / 10), ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t) +
          η) :=
  chenSmall8_upper linearSieve_proved siegelWalfisz_proved

/-- The `S₂` integrand at `α = 1/10` is the frozen one. -/
theorem integrand_tenth :
    (fun t : ℝ => ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 10)) / t) =
      fun t : ℝ => ChenMargin.sieveF0 (499 / 100 - 10 * t) / t :=
  funext fun t => by congr 2; ring

/-- **Consistency**: the frozen `chenSmall_upper` statement, derived from
`chenSmallGen_upper` at `(1/10, 997/3000)`. A check, not a replacement. -/
theorem chenSmallGen_tenth (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (ChenSmallTerm.S2 x : ℝ) ≤ msLogWeightSum x * V1 (zChen x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) +
          η) := by
  have h := chenSmallGen_upper hLS hSW (α := 1 / 10) (β := 997 / 3000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rwa [integrand_tenth] at h

/-! ### WS4: the main and small terms together -/

/-- **The main and small terms together, general exponents**, conditional on
`linearSieve_obligation` and `siegelWalfisz_obligation`. For `0 < α < β`, `α + β ⩽ θ`,
`θ ⩽ 6α` and every `η > 0`, eventually
`X₁·V₁(x^α)·2e^γ·(2f₀(θ/α) − ∫_α^β F₀((θ − t)/α)/t dt − η) ⩽ 2·S1Gen − S2Gen`.
The switched terms are not treated here, so this is **not** a positive Chen-weighted
count and says nothing about Sophie Germain primes. -/
theorem chenMainSmallGen_combined (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hβ : α + β ≤ 499 / 1000) (h6 : 499 / 1000 ≤ 6 * α) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) * (2 * Real.exp Real.eulerMascheroniConstant) *
        (2 * ChenMargin.sieveSmallF0 ((499 / 1000) / α) -
          (∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t) - η) ≤
      2 * (S1Gen α x : ℝ) - (S2Gen α β x : ℝ) := by
  intro η hη
  have h2 : 2 ≤ (499 / 1000) / α := by rw [le_div_iff₀ hα]; linarith
  have h6' : (499 / 1000) / α ≤ 6 := by rw [div_le_iff₀ hα]; linarith
  set E := 2 * Real.exp Real.eulerMascheroniConstant
  have hE : 0 < E := by positivity
  have hη' : 0 < E * η / 3 := by positivity
  filter_upwards [chenMainGen_lower hLS hSW hα h2 h6' _ hη',
    chenSmallGen_upper hLS hSW hα hαβ hβ h6 _ hη', eventually_ge_atTop 2] with x h1 h2 hx2
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hX0 : 0 ≤ msLogWeightSum x :=
    le_trans (by have : 0 < Real.log x := Real.log_pos (by linarith)
                 positivity) (msLogWeightSum_ge_half x hx2)
  have hXV : 0 ≤ msLogWeightSum x * V1 (zChenGen α x) := mul_nonneg hX0 (V1_pos _).le
  set I := ∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t
  set XV := msLogWeightSum x * V1 (zChenGen α x)
  nlinarith [h1, h2, mul_nonneg hXV hη'.le]

/-- `chenMainSmallGen_combined` with both obligations discharged. Unconditional. -/
theorem chenMainSmallGen_combined_proved {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hβ : α + β ≤ 499 / 1000) (h6 : 499 / 1000 ≤ 6 * α) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) * (2 * Real.exp Real.eulerMascheroniConstant) *
        (2 * ChenMargin.sieveSmallF0 ((499 / 1000) / α) -
          (∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t) - η) ≤
      2 * (S1Gen α x : ℝ) - (S2Gen α β x : ℝ) :=
  chenMainSmallGen_combined linearSieve_proved siegelWalfisz_proved hα hαβ hβ h6

/-- **The bracket and the general margin** (definitional), generalising
`two_chenMargin_eq`: `2·M(α, β, 1/1000) = 2f₀(θ/α) − ∫_α^β F₀((θ − t)/α)/t dt − 2·S`,
where `S = 6α·F₀(6θ)·(δ₁/2 + δ₂)` is the switched part, not treated here. -/
theorem two_chenMarginGen_eq (α β : ℝ) :
    2 * ChenMarginGeneral.chenMarginGen α β (1 / 1000) =
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / α) -
        (∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t) -
        2 * (6 * α * ChenMargin.sieveF0 (6 * (499 / 1000)) *
          (1 / 2 * ChenMarginGeneral.chenDelta1Gen α β + ChenMarginGeneral.chenDelta2Gen β)) := by
  unfold ChenMarginGeneral.chenMarginGen
  rw [show (1 : ℝ) / 2 - 1 / 1000 = 499 / 1000 by norm_num]
  ring

/-- At `(1/8, 3/10)` the bracket exceeds the switched part by at least `1/100`
(`chenMargin8_ge`). Unconditional; a constant comparison, not a count. -/
theorem bracket8_ge :
    1 / 100 + 2 * (6 * (1 / 8) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
        (1 / 2 * ChenMarginGeneral.chenDelta1Gen (1 / 8) (3 / 10) +
          ChenMarginGeneral.chenDelta2Gen (3 / 10))) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (1 / 8)) -
        (∫ t in (1 / 8 : ℝ)..(3 / 10), ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t) := by
  have h := ChenMargin8.chenMargin8_ge
  have e := two_chenMarginGen_eq (1 / 8) (3 / 10)
  linarith

/-- **The instance at `(1/8, 3/10)`**, conditional on the obligations. Not a positive
Chen-weighted count: the switched terms remain (Brief 99). -/
theorem chenMainSmall8_combined (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen (1 / 8) x) * (2 * Real.exp Real.eulerMascheroniConstant) *
        (2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (1 / 8)) -
          (∫ t in (1 / 8 : ℝ)..(3 / 10), ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t) -
          η) ≤
      2 * (S1Gen (1 / 8) x : ℝ) - (S2Gen (1 / 8) (3 / 10) x : ℝ) :=
  chenMainSmallGen_combined hLS hSW (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `chenMainSmall8_combined` with both obligations discharged. Unconditional. -/
theorem chenMainSmall8_combined_proved :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen (1 / 8) x) * (2 * Real.exp Real.eulerMascheroniConstant) *
        (2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (1 / 8)) -
          (∫ t in (1 / 8 : ℝ)..(3 / 10), ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t) -
          η) ≤
      2 * (S1Gen (1 / 8) x : ℝ) - (S2Gen (1 / 8) (3 / 10) x : ℝ) :=
  chenMainSmall8_combined linearSieve_proved siegelWalfisz_proved

/-- **Consistency**: the frozen `chenMainSmall_combined` statement, derived at
`(1/10, 997/3000)`. A check, not a replacement. -/
theorem chenMainSmallGen_tenth (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChen x) * (2 * Real.exp Real.eulerMascheroniConstant) *
        (2 * ChenMargin.sieveSmallF0 (499 / 100) -
          (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
          η) ≤
      2 * (S1 x : ℝ) - (ChenSmallTerm.S2 x : ℝ) := by
  have h := chenMainSmallGen_combined hLS hSW (α := 1 / 10) (β := 997 / 3000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rwa [integrand_tenth, show (499 / 1000 : ℝ) / (1 / 10) = 499 / 100 by norm_num] at h

end PsiQ2.ChenSmallTermGen
