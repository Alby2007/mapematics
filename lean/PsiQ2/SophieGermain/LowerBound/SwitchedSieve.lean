import PsiQ2.SophieGermain.LowerBound.SwitchedMass
import PsiQ2.SophieGermain.LowerBound.ChenMainTerms

/-!
# The switched sieve (Brief 75, WS3–WS4)

**Conditional file.** The endpoints assume `linearSieve_obligation` (GSM 203 p. 202, not
proved), `siegelWalfisz_obligation` (not proved, ineffective) and
`switchedDistribution_obligation` (registered in Brief 75, not proved; to be derived from
Siegel–Walfisz in Brief 76).

The instance is the one of [MS2017] p. 33 (§32.1 of the large-sieve notes): the sequence
`b_k = a_j(x, 2k + 1)` on `k ∈ [x + 1, 2x]` (`k = n + 1`, `m = 2n + 3 = 2k + 1`), sifted by
**all** primes `p < x^{1/6}`, `2` included, with the density `δ(2) = 1/2`,
`δ(p) = 1/(p − 1)` (so `∏_{p | d} δ(p) = 1/φ(2d)` for squarefree `d`), main `X = W_j`
(`SwitchedDistribution.lean`), level `D = (x^{1/6})^{2.994} = x^{0.499}`. Then:
* Axiom 2 from Brief 72's product bound, the factor `2` at `p = 2` absorbed into the
  constant `2·dimConst + 1`;
* Axiom 3 from `switchedDistribution_obligation` plus the correction `W^{(d)} → W`: the
  `m` that share a prime `q` with `d` have `q ⩾ x^{1/10}` (every prime factor of a counted
  `m` is), so the correction is `≪ x^{1 − 1/30} log x`;
* `D ⩽ X` and `X → ∞` from `x/log x ≪ W_j ≪ x` (`switchedW_ge`, `switchedMass_le`).

The switched sum `T_j(x) = Σ_{x < p ⩽ 2x} a_j(x, 2p + 1)` is at most the sifted sum, since a
prime `k > x^{1/6}` has no prime factor below `x^{1/6}`.
-/

namespace PsiQ2.SwitchedSieve

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.ChenPositiveCount PsiQ2.ChenMainTerms

/-! ### The instance -/

/-- The sifting limit `y = x^{1/6}`. -/
noncomputable def ySw (x : ℕ) : ℝ := (x : ℝ) ^ ((1 : ℝ) / 6)

/-- All primes below `z`. -/
noncomputable def primesBelow (z : ℝ) : Finset ℕ := (range ⌈z⌉₊).filter Nat.Prime

theorem mem_primesBelow {z : ℝ} {p : ℕ} : p ∈ primesBelow z ↔ p.Prime ∧ (p : ℝ) < z := by
  unfold primesBelow
  rw [mem_filter, mem_range, Nat.lt_ceil]
  tauto

/-- The sifting set: all primes `p < x^{1/6}`, `2` included. -/
noncomputable def P2 (x : ℕ) : Finset ℕ := primesBelow (ySw x)

/-- The density `δ(2) = 1/2`, `δ(p) = 1/(p − 1)` for `p ≠ 2`. -/
noncomputable def deltaSw (p : ℕ) : ℝ := if p = 2 then 1 / 2 else 1 / ((p : ℝ) - 1)

/-- The support bound `N = 2x`. -/
def NSw (x : ℕ) : ℕ := 2 * x

/-- The switched sequence `b_k = a_j(x, 2k + 1)` for `k ∈ [x + 1, 2x]`, `0` otherwise. -/
noncomputable def seqB (j : Fin 2) (x k : ℕ) : ℝ :=
  if x + 1 ≤ k ∧ k ≤ 2 * x then (switchedA j x (2 * k + 1) : ℝ) else 0

/-- **The switched sum** `T_j(x) = Σ_{x < p ⩽ 2x} a_j(x, 2p + 1)`. -/
noncomputable def switchedT (j : Fin 2) (x : ℕ) : ℝ :=
  ∑ p ∈ primesIn x, (switchedA j x (2 * p + 1) : ℝ)

theorem deltaSw_mem {p : ℕ} (hp : p.Prime) : 0 ≤ deltaSw p ∧ deltaSw p < 1 := by
  unfold deltaSw
  split_ifs with h
  · norm_num
  · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hp.two_le.lt_of_ne (Ne.symm h))
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]; linarith

/-! ### `∏_{p ∈ S} δ(p) = 1/φ(2∏S)` -/

theorem prod_deltaSw (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, deltaSw p = 1 / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hqS ih =>
    have hq := hS q (mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    rw [prod_insert hqS, prod_insert hqS, ih hS']
    have hrearr : 2 * (q * ∏ p ∈ S, p) = q * (2 * ∏ p ∈ S, p) := by ring
    rw [hrearr]
    by_cases h2 : q = 2
    · subst h2
      rw [Nat.totient_mul_of_dvd (dvd_mul_right 2 _)]
      simp only [deltaSw, ite_true]
      push_cast
      have : (0 : ℝ) < (Nat.totient (2 * ∏ p ∈ S, p) : ℝ) := by
        have : 0 < 2 * ∏ p ∈ S, p := Nat.mul_pos two_pos (prod_pos fun p hp => (hS' p hp).pos)
        exact_mod_cast Nat.totient_pos.mpr this
      field_simp
    · have hndvd : ¬ q ∣ 2 * ∏ p ∈ S, p := by
        intro hd
        rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
        · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
        · obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd h
          have := (Nat.prime_dvd_prime_iff_eq hq (hS' p hp)).mp hqp
          exact hqS (this ▸ hp)
      rw [Nat.totient_mul_of_prime_of_not_dvd hq hndvd]
      simp only [deltaSw, h2, ite_false]
      have hq1 : 1 ≤ q := hq.one_lt.le
      push_cast [hq1]
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      have : (0 : ℝ) < (Nat.totient (2 * ∏ p ∈ S, p) : ℝ) := by
        have : 0 < 2 * ∏ p ∈ S, p := Nat.mul_pos two_pos (prod_pos fun p hp => (hS' p hp).pos)
        exact_mod_cast Nat.totient_pos.mpr this
      have hq1' : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp

/-! ### Axiom 2, with the factor at `2` -/

/-- The Axiom 2 constant of the switched instance. -/
noncomputable def cSw : ℝ := 2 * dimConst + 1

theorem cSw_pos : 0 < cSw := by unfold cSw; linarith [dimConst_pos]

theorem axiom2_sw (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (y₁ y₂ : ℝ) (h1 : 3 / 2 ≤ y₁)
    (h12 : y₁ ≤ y₂) :
    ∏ p ∈ P.filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂), (1 - deltaSw p)⁻¹ ≤
      (1 + cSw / Real.log y₁) * (Real.log y₂ / Real.log y₁) := by
  set F := P.filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂) with hF
  have hL : 0 < Real.log y₁ := Real.log_pos (by linarith)
  have hR : 0 ≤ Real.log y₂ / Real.log y₁ :=
    div_nonneg (Real.log_nonneg (by linarith)) hL.le
  rw [← prod_filter_mul_prod_filter_not F (fun p => p = 2)]
  -- the odd part
  have hodd : ∏ p ∈ F.filter (fun p => ¬ p = 2), (1 - deltaSw p)⁻¹ ≤
      (1 + dimConst / Real.log y₁) * (Real.log y₂ / Real.log y₁) := by
    have e : ∏ p ∈ F.filter (fun p => ¬ p = 2), (1 - deltaSw p)⁻¹ =
        ∏ p ∈ (P.filter (fun p => p ≠ 2)).filter
          (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂), (1 - gInst p)⁻¹ := by
      rw [hF, filter_filter, filter_filter]
      refine prod_congr (filter_congr fun p _ => by tauto) fun p hp => ?_
      have : p ≠ 2 := by simp only [mem_filter] at hp; tauto
      simp only [deltaSw, this, ite_false, gInst]
    rw [e]
    exact axiom2_inst _ (fun q hq => ⟨hP q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩) y₁ y₂ h1 h12
  have hodd0 : 0 ≤ ∏ p ∈ F.filter (fun p => ¬ p = 2), (1 - deltaSw p)⁻¹ :=
    prod_nonneg fun p hp => by
      have := deltaSw_mem (hP p (mem_filter.mp (mem_filter.mp hp).1).1)
      exact inv_nonneg.mpr (by linarith)
  -- the part at `2`
  have htwo : ∏ p ∈ F.filter (fun p => p = 2), (1 - deltaSw p)⁻¹ ≤ if y₁ < 2 then 2 else 1 := by
    have hsub : F.filter (fun p => p = 2) ⊆ {2} := fun p hp => by
      rw [mem_singleton]; exact (mem_filter.mp hp).2
    split_ifs with hy
    · rcases Finset.subset_singleton_iff.mp hsub with h | h
      · rw [h, prod_empty]; norm_num
      · rw [h, prod_singleton]; simp [deltaSw]; norm_num
    · have : F.filter (fun p => p = 2) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨hpF, rfl⟩ := mem_filter.mp hp
        have := (mem_filter.mp hpF).2.1
        push_cast at this
        exact hy this
      rw [this, prod_empty]
  have hD := dimConst_pos
  split_ifs at htwo with hy
  · -- `log y₁ < 1`
    have hL1 : Real.log y₁ < 1 := by
      have : Real.log y₁ < Real.log 2 := Real.log_lt_log (by linarith) hy
      have : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    calc (∏ p ∈ F.filter (fun p => p = 2), (1 - deltaSw p)⁻¹) *
          ∏ p ∈ F.filter (fun p => ¬ p = 2), (1 - deltaSw p)⁻¹
        ≤ 2 * ((1 + dimConst / Real.log y₁) * (Real.log y₂ / Real.log y₁)) :=
          mul_le_mul htwo hodd hodd0 (by norm_num)
      _ ≤ (1 + cSw / Real.log y₁) * (Real.log y₂ / Real.log y₁) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hR
          unfold cSw
          rw [show 1 + (2 * dimConst + 1) / Real.log y₁ =
            1 + 2 * (dimConst / Real.log y₁) + 1 / Real.log y₁ by ring]
          have : 1 ≤ 1 / Real.log y₁ := by rw [le_div_iff₀ hL]; linarith
          linarith
  · calc (∏ p ∈ F.filter (fun p => p = 2), (1 - deltaSw p)⁻¹) *
          ∏ p ∈ F.filter (fun p => ¬ p = 2), (1 - deltaSw p)⁻¹
        ≤ 1 * ((1 + dimConst / Real.log y₁) * (Real.log y₂ / Real.log y₁)) :=
          mul_le_mul htwo hodd hodd0 (by norm_num)
      _ ≤ (1 + cSw / Real.log y₁) * (Real.log y₂ / Real.log y₁) := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ hR
          have : dimConst / Real.log y₁ ≤ cSw / Real.log y₁ :=
            div_le_div_of_nonneg_right (by unfold cSw; linarith) hL.le
          linarith

/-! ### The shift `k = n + 1`: divisor sums are class sums -/

/-- The sums of `b` over a filter of `[1, 2x]` are sums of `a_j(x, 2n + 3)` over `n ∈ [x, 2x)`. -/
theorem sum_seqB_filter (j : Fin 2) (x : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ k ∈ (Icc 1 (NSw x)).filter Q, seqB j x k =
      ∑ n ∈ (Ico x (2 * x)).filter (fun n => Q (n + 1)), (switchedA j x (2 * n + 3) : ℝ) := by
  have hsub : (Icc (x + 1) (2 * x)).filter Q ⊆ (Icc 1 (NSw x)).filter Q := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_filter.mp hk
    rw [mem_Icc] at h1
    exact mem_filter.mpr ⟨by unfold NSw; rw [mem_Icc]; omega, h2⟩
  rw [← sum_subset hsub (fun k hk hk' => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hk
    have : ¬ (x + 1 ≤ k ∧ k ≤ 2 * x) := fun h =>
      hk' (mem_filter.mpr ⟨mem_Icc.mpr h, h2⟩)
    simp only [seqB, this, ite_false])]
  refine sum_nbij' (fun k => k - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨h1, h2⟩ := mem_filter.mp hk
    rw [mem_Icc] at h1
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [Nat.sub_add_cancel (by omega)]
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    rw [mem_Ico] at h1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩
  · intro k hk
    have := (mem_Icc.mp (mem_filter.mp hk).1).1
    omega
  · intro n _; simp
  · intro k hk
    have h1 := mem_Icc.mp (mem_filter.mp hk).1
    simp only [seqB, h1, and_self, ite_true]
    congr 2; omega

/-- The class sum, indexed by `n`: `Σ_{m ≡ 1 (2d)} a_j(m) = Σ_{n ∈ [x, 2x), d | n + 1} a_j(2n + 3)`. -/
theorem switchedClass_eq (j : Fin 2) (x d : ℕ) :
    (switchedClass j x d : ℝ) =
      ∑ n ∈ (Ico x (2 * x)).filter (fun n => d ∣ n + 1), (switchedA j x (2 * n + 3) : ℝ) := by
  unfold switchedClass
  push_cast
  symm
  refine sum_nbij' (fun n => 2 * n + 3) (fun m => (m - 3) / 2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    rw [mem_Ico] at h1
    exact mem_filter.mpr ⟨by unfold switchedValues; rw [mem_Ico]; omega,
      (modEq_one_iff_dvd n d).mpr h2⟩
  · intro m hm
    obtain ⟨h1, h2⟩ := mem_filter.mp hm
    unfold switchedValues at h1
    rw [mem_Ico] at h1
    have hodd : m % 2 = 1 := by
      have := Nat.ModEq.of_mul_right d h2
      exact this
    have hm' : 2 * ((m - 3) / 2) + 3 = m := by omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← modEq_one_iff_dvd, hm']
    exact h2
  · intro n _; omega
  · intro m hm
    obtain ⟨h1, h2⟩ := mem_filter.mp hm
    unfold switchedValues at h1
    rw [mem_Ico] at h1
    have hodd : m % 2 = 1 := Nat.ModEq.of_mul_right d h2
    omega
  · intro n _; rfl

/-- **Axiom 1**: `A_d = Σ_{k ⩽ 2x, d | k} b_k` is the class sum of `SwitchedDistribution`. -/
theorem divSum_seqB (j : Fin 2) (x d : ℕ) :
    divSum (seqB j x) (NSw x) d = (switchedClass j x d : ℝ) := by
  unfold divSum
  rw [sum_seqB_filter j x (fun k => d ∣ k), switchedClass_eq j x d]

/-- `T_j(x) ⩽ S(b, P)`: a prime `k ∈ (x, 2x]` has no prime factor below `x^{1/6}`. -/
theorem switchedT_le_siftedSum (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) :
    switchedT j x ≤ LinearSieve.siftedSum (seqB j x) (NSw x) (P2 x) := by
  unfold LinearSieve.siftedSum switchedT
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hyx : ySw x ≤ x := by
    have := rpow_le_of_le_exp hx (show (1 : ℝ) / 6 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hsub : primesIn x ⊆ (Icc 1 (NSw x)).filter (fun n => ∀ p ∈ P2 x, ¬ p ∣ n) := by
    intro k hk
    obtain ⟨h1, hkp⟩ := mem_filter.mp hk
    rw [mem_Ico] at h1
    refine mem_filter.mpr ⟨by unfold NSw; rw [mem_Icc]; omega, fun p hp hpk => ?_⟩
    obtain ⟨hpp, hpy⟩ := mem_primesBelow.mp hp
    have := (Nat.prime_dvd_prime_iff_eq hpp hkp).mp hpk
    subst this
    have : (x : ℝ) + 1 ≤ p := by exact_mod_cast h1.1
    linarith
  refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_))
    (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_)
  · have h1 := mem_Ico.mp (mem_filter.mp hk).1
    simp only [seqB, show x + 1 ≤ k ∧ k ≤ 2 * x by omega, and_self, ite_true]
  · unfold seqB; split_ifs <;> positivity

/-! ### The correction `W^{(d)} → W` -/

theorem primes_of_mem {j : Fin 2} {x m : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ switchedTriples j x m) :
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 * t.2.1 * t.2.2 = m := by
  obtain ⟨p₁, p₂, p₃⟩ := t
  fin_cases j
  · obtain ⟨h1, h2, h3, h4, -⟩ := mem_switchedTriples_zero.mp ht; exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := mem_switchedTriples_one.mp ht; exact ⟨h1, h2, h3, h4⟩

/-- **`a_j(x, m) ⩽ 9`**: a triple is determined by `(p₁, p₂)`, two of the at most three
prime factors of `m`. -/
theorem switchedA_le_nine (j : Fin 2) (x m : ℕ) : switchedA j x m ≤ 9 := by
  unfold switchedA
  rcases (switchedTriples j x m).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · rw [h, card_empty]; norm_num
  obtain ⟨h1, h2, h3, h4⟩ := primes_of_mem ht₀
  have hm0 : m ≠ 0 := by
    rw [← h4]; exact Nat.mul_ne_zero (Nat.mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero
  have hpf : m.primeFactors ⊆ {t₀.1, t₀.2.1, t₀.2.2} := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    rw [← h4] at hqm
    simp only [mem_insert, mem_singleton]
    rcases (Nat.Prime.dvd_mul hqp).mp hqm with h | h
    · rcases (Nat.Prime.dvd_mul hqp).mp h with h' | h'
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp h1).mp h')
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp h2).mp h'))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hqp h3).mp h))
  have hcard3 : m.primeFactors.card ≤ 3 :=
    (card_le_card hpf).trans ((card_insert_le _ _).trans (by
      have := card_insert_le t₀.2.1 {t₀.2.2}; rw [card_singleton] at this; omega))
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1)) (switchedTriples j x m : Set _) := by
    intro t ht s hs hts
    simp only [Prod.mk.injEq] at hts
    obtain ⟨t1, t2, t3, t4⟩ := primes_of_mem ht
    obtain ⟨s1, s2, s3, s4⟩ := primes_of_mem hs
    have hpos : 0 < t.1 * t.2.1 := Nat.mul_pos t1.pos t2.pos
    have : t.2.2 = s.2.2 := by
      rw [hts.1, hts.2] at t4 hpos
      exact Nat.eq_of_mul_eq_mul_left hpos (t4.trans s4.symm)
    exact Prod.ext hts.1 (Prod.ext hts.2 this)
  rw [← card_image_of_injOn hinj]
  have himg : (switchedTriples j x m).image (fun t => (t.1, t.2.1)) ⊆
      m.primeFactors ×ˢ m.primeFactors := by
    intro pr hpr
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hpr
    obtain ⟨t1, t2, -, t4⟩ := primes_of_mem ht
    refine mem_product.mpr ⟨?_, ?_⟩
    · exact Nat.mem_primeFactors.mpr ⟨t1, ⟨t.2.1 * t.2.2, by rw [← t4]; ring⟩, hm0⟩
    · exact Nat.mem_primeFactors.mpr ⟨t2, ⟨t.1 * t.2.2, by rw [← t4]; ring⟩, hm0⟩
  refine (card_le_card himg).trans ?_
  rw [card_product]
  nlinarith

/-- `yN ⩾ zN`. -/
theorem zN_le_yN (x : ℕ) (hx : 1 ≤ x) : zN x ≤ yN x :=
  Nat.ceil_mono (rpow_le_of_le_exp hx (by norm_num))

/-- Every prime factor of a counted `m` is at least `zN x`. -/
theorem zN_le_of_dvd {j : Fin 2} {x m q : ℕ} (hx : 1 ≤ x) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ switchedTriples j x m) (hq : q.Prime) (hqm : q ∣ m) : zN x ≤ q := by
  obtain ⟨p₁, p₂, p₃⟩ := t
  have hzy := zN_le_yN x hx
  fin_cases j
  · obtain ⟨h1, h2, h3, h4, h5, -, h7, -, h9, -⟩ := mem_switchedTriples_zero.mp ht
    rw [← h4] at hqm
    rcases (Nat.Prime.dvd_mul hq).mp hqm with h | h
    · rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
      · rw [(Nat.prime_dvd_prime_iff_eq hq h1).mp h']; exact h5
      · rw [(Nat.prime_dvd_prime_iff_eq hq h2).mp h']; omega
    · rw [(Nat.prime_dvd_prime_iff_eq hq h3).mp h]; exact h9
  · obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -⟩ := mem_switchedTriples_one.mp ht
    rw [← h4] at hqm
    rcases (Nat.Prime.dvd_mul hq).mp hqm with h | h
    · rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
      · rw [(Nat.prime_dvd_prime_iff_eq hq h1).mp h']; omega
      · rw [(Nat.prime_dvd_prime_iff_eq hq h2).mp h']; omega
    · rw [(Nat.prime_dvd_prime_iff_eq hq h3).mp h]; exact h8

/-- The multiples of `q` among the values number at most `(4x + 3)/q`. -/
theorem card_values_dvd_le (x q : ℕ) :
    ((switchedValues x).filter (fun m => q ∣ m)).card ≤ (4 * x + 3) / q := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  refine card_le_card (filter_subset_filter _ fun m hm => ?_)
  unfold switchedValues at hm
  rw [mem_Ico] at hm
  rw [mem_Ioc]; omega

/-- **The correction, one modulus**: `W − W^{(d)} ⩽ Σ_{q ∈ S, q ⩾ zN} 9(4x + 3)/q`, `d = ∏ S`. -/
theorem switchedW_sub_le (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (switchedW j x : ℝ) - switchedWCoprime j x (∏ p ∈ S, p) ≤
      ∑ q ∈ S.filter (fun q => zN x ≤ q), 9 * ((4 * (x : ℝ) + 3) / q) := by
  set d := ∏ p ∈ S, p with hd
  set S' := S.filter (fun q => zN x ≤ q) with hS'
  have hsplit : switchedW j x = switchedWCoprime j x d +
      ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d), switchedA j x m :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d), switchedA j x m ≤
      ∑ q ∈ S', 9 * ((4 * x + 3) / q) := by
    calc ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d), switchedA j x m
        ≤ ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d),
            ∑ q ∈ S', if q ∣ m then switchedA j x m else 0 := by
          refine sum_le_sum fun m hm => ?_
          rcases Nat.eq_zero_or_pos (switchedA j x m) with h0 | hpos
          · rw [h0]; exact Nat.zero_le _
          obtain ⟨t, ht⟩ := card_pos.mp hpos
          obtain ⟨q, hq, hqm, hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hm).2
          obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hqd
          have hqS : q ∈ S := ((Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp hqp) ▸ hp
          have hqS' : q ∈ S' := mem_filter.mpr ⟨hqS, zN_le_of_dvd hx ht hq hqm⟩
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun q =>
            if q ∣ m then switchedA j x m else 0) (fun _ _ => Nat.zero_le _) hqS')
          simp [hqm]
      _ = ∑ q ∈ S', ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d),
            if q ∣ m then switchedA j x m else 0 := sum_comm
      _ ≤ ∑ q ∈ S', ∑ m ∈ switchedValues x, if q ∣ m then switchedA j x m else 0 :=
          sum_le_sum fun q _ => sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ q ∈ S', ∑ m ∈ (switchedValues x).filter (fun m => q ∣ m), switchedA j x m := by
          refine sum_congr rfl fun q _ => ?_
          rw [sum_filter]
      _ ≤ ∑ q ∈ S', 9 * ((4 * x + 3) / q) := by
          refine sum_le_sum fun q _ => ?_
          calc ∑ m ∈ (switchedValues x).filter (fun m => q ∣ m), switchedA j x m
              ≤ ∑ m ∈ (switchedValues x).filter (fun m => q ∣ m), 9 :=
                sum_le_sum fun m _ => switchedA_le_nine j x m
            _ = 9 * ((switchedValues x).filter (fun m => q ∣ m)).card := by
                rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 9 * ((4 * x + 3) / q) := Nat.mul_le_mul_left 9 (card_values_dvd_le x q)
  have h1 : (switchedW j x : ℝ) ≤ switchedWCoprime j x d + ∑ q ∈ S', ((9 * ((4 * x + 3) / q) : ℕ) : ℝ) := by
    rw [hsplit]; push_cast
    have : ((∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d), switchedA j x m : ℕ) : ℝ)
        ≤ ((∑ q ∈ S', 9 * ((4 * x + 3) / q) : ℕ) : ℝ) := by exact_mod_cast hbad
    push_cast at this ⊢
    linarith
  have h2 : ∑ q ∈ S', ((9 * ((4 * x + 3) / q) : ℕ) : ℝ) ≤ ∑ q ∈ S', 9 * ((4 * (x : ℝ) + 3) / q) := by
    refine sum_le_sum fun q _ => ?_
    push_cast
    have := Nat.cast_div_le (m := 4 * x + 3) (n := q) (α := ℝ)
    push_cast at this
    linarith
  linarith

/-! ### The remainders -/

/-- **The remainder at `d = ∏ S`**: `r_d = A_d − W·∏δ = Σ_{m ≡ 1 (2d)} a − W/φ(2d)`. -/
theorem sieveRemainder_seqB (j : Fin 2) (x : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    sieveRemainder (seqB j x) (NSw x) (switchedW j x) deltaSw S =
      (switchedClass j x (∏ p ∈ S, p) : ℝ) -
        (switchedW j x : ℝ) / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ) := by
  unfold sieveRemainder
  rw [divSum_seqB, prod_deltaSw S hS]
  ring

/-- `|r_d| ⩽ |Σ_{m ≡ 1 (2d)} a − W^{(d)}/φ(2d)| + (W − W^{(d)})·∏δ`. -/
theorem abs_sieveRemainder_le (j : Fin 2) (x : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    |sieveRemainder (seqB j x) (NSw x) (switchedW j x) deltaSw S| ≤
      |(switchedClass j x (∏ p ∈ S, p) : ℝ) - (switchedWCoprime j x (∏ p ∈ S, p) : ℝ) /
          (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)| +
        ((switchedW j x : ℝ) - switchedWCoprime j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p := by
  rw [sieveRemainder_seqB j x S hS, prod_deltaSw S hS]
  have hWC : (switchedWCoprime j x (∏ p ∈ S, p) : ℝ) ≤ switchedW j x := by
    exact_mod_cast sum_le_sum_of_subset (filter_subset _ _)
  have hφ : (0 : ℝ) ≤ 1 / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ) := by positivity
  have e : (switchedClass j x (∏ p ∈ S, p) : ℝ) - (switchedW j x : ℝ) /
        (Nat.totient (2 * ∏ p ∈ S, p) : ℝ) =
      ((switchedClass j x (∏ p ∈ S, p) : ℝ) - (switchedWCoprime j x (∏ p ∈ S, p) : ℝ) /
        (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)) -
      ((switchedW j x : ℝ) - switchedWCoprime j x (∏ p ∈ S, p)) *
        (1 / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)) := by ring
  rw [e]
  refine (abs_sub _ _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (mul_nonneg (by linarith) hφ)]

/-- The squarefree products of the sets of primes below the level inject into the moduli of
`switchedRemSum`. -/
theorem sum_le_switchedRemSum (j : Fin 2) (x : ℕ) (Ds : Finset (Finset ℕ))
    (hprime : ∀ S ∈ Ds, ∀ q ∈ S, q.Prime)
    (hsupp : ∀ S ∈ Ds, ((∏ q ∈ S, q : ℕ) : ℝ) ≤ switchedLevel x) :
    ∑ S ∈ Ds, |(switchedClass j x (∏ p ∈ S, p) : ℝ) - (switchedWCoprime j x (∏ p ∈ S, p) : ℝ) /
        (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)| ≤ switchedRemSum j x := by
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) Ds := by
    intro S hS S' hS' hSS'
    have h1 := Nat.primeFactors_prod fun q hq => hprime S hS q hq
    have h2 := Nat.primeFactors_prod fun q hq => hprime S' hS' q hq
    simp only at hSS'
    rw [← h1, ← h2, hSS']
  unfold switchedRemSum
  rw [← sum_image (f := fun r => |(switchedClass j x r : ℝ) - (switchedWCoprime j x r : ℝ) /
      (Nat.totient (2 * r) : ℝ)|) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro r hr
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hr
  rw [mem_filter, mem_Icc]
  have hpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hprime S hS q hq).pos
  refine ⟨⟨hpos, Nat.le_floor (hsupp S hS)⟩, ?_⟩
  refine squarefree_prod_of_pairwise_isCoprime (f := fun q => q) ?_ fun q hq =>
    (hprime S hS q hq).prime.squarefree
  intro p hp q hq hpq
  exact Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (hprime S hS p hp) (hprime S hS q hq)).mpr hpq)

/-! ### The correction sum -/

/-- `Σ_{S ⊆ P, q ∈ S} ∏_S δ ⩽ δ(q)·∏_P (1 + δ)`. -/
theorem sum_powerset_mem_le (P : Finset ℕ) (q : ℕ) (hq : q ∈ P) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∑ S ∈ P.powerset.filter (fun S => q ∈ S), ∏ p ∈ S, f p ≤ f q * ∏ p ∈ P, (1 + f p) := by
  have e1 : ∑ S ∈ P.powerset.filter (fun S => q ∈ S), ∏ p ∈ S, f p =
      f q * ∑ S ∈ P.powerset.filter (fun S => q ∈ S), ∏ p ∈ S.erase q, f p := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    exact (mul_prod_erase S f (mem_filter.mp hS).2).symm
  have hinj : Set.InjOn (fun S : Finset ℕ => S.erase q)
      (P.powerset.filter (fun S => q ∈ S) : Set (Finset ℕ)) := by
    intro S hS S' hS' h
    have h1 := (mem_filter.mp hS).2
    have h2 := (mem_filter.mp hS').2
    simp only at h
    rw [← insert_erase h1, ← insert_erase h2, h]
  rw [e1, prod_one_add, ← sum_image (f := fun T => ∏ p ∈ T, f p) hinj]
  have hfq : 0 ≤ f q := hf q hq
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun T hT _ => ?_) hfq
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    exact mem_powerset.mpr ((erase_subset q S).trans (mem_powerset.mp (mem_filter.mp hS).1))
  · exact prod_nonneg fun p hp => hf p (mem_powerset.mp hT hp)

/-- `∏_{p ∈ P} (1 + δ(p)) ⩽ (1 + cSw/log(3/2))·log y/log(3/2)` for `P` the primes below
`y ⩾ 3/2`. -/
theorem prod_one_add_le (y : ℝ) (hy : 3 / 2 ≤ y) :
    ∏ p ∈ primesBelow y, (1 + deltaSw p) ≤
      (1 + cSw / Real.log (3 / 2)) * (Real.log y / Real.log (3 / 2)) := by
  have hP : ∀ p ∈ primesBelow y, p.Prime := fun p hp => (mem_primesBelow.mp hp).1
  refine le_trans ?_ (axiom2_sw (primesBelow y) hP (3 / 2) y le_rfl hy)
  have hfilt : (primesBelow y).filter (fun p : ℕ => (3 / 2 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ y) =
      primesBelow y := by
    refine filter_true_of_mem fun p hp => ?_
    obtain ⟨hpp, hpy⟩ := mem_primesBelow.mp hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    exact ⟨by linarith, hpy.le⟩
  rw [hfilt]
  refine Finset.prod_le_prod₀ (fun p hp => by
    have := deltaSw_mem (hP p hp); linarith) fun p hp => ?_
  obtain ⟨h0, h1⟩ := deltaSw_mem (hP p hp)
  rw [le_inv_comm₀ (by linarith) (by linarith)]
  rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **The correction sum**: summed over all `S ⊆ P2`, the corrections are at most
`Σ_{q ∈ P2, q ⩾ zN} 9(4x + 3)/q · δ(q) · ∏(1 + δ)`. -/
theorem correction_sum_le (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) (Ds : Finset (Finset ℕ))
    (hDs : Ds ⊆ (P2 x).powerset) :
    ∑ S ∈ Ds, ((switchedW j x : ℝ) - switchedWCoprime j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p ≤
      ∑ q ∈ (P2 x).filter (fun q => zN x ≤ q),
        9 * ((4 * (x : ℝ) + 3) / q) * (deltaSw q * ∏ p ∈ P2 x, (1 + deltaSw p)) := by
  have hP : ∀ p ∈ P2 x, p.Prime := fun p hp => (mem_primesBelow.mp hp).1
  have hδ : ∀ p ∈ P2 x, 0 ≤ deltaSw p := fun p hp => (deltaSw_mem (hP p hp)).1
  have hprodnn : ∀ S ∈ (P2 x).powerset, 0 ≤ ∏ p ∈ S, deltaSw p := fun S hS =>
    prod_nonneg fun p hp => hδ p (mem_powerset.mp hS hp)
  have hWC : ∀ S : Finset ℕ, (switchedWCoprime j x (∏ p ∈ S, p) : ℝ) ≤ switchedW j x := fun S => by
    exact_mod_cast sum_le_sum_of_subset (filter_subset _ _)
  calc ∑ S ∈ Ds, ((switchedW j x : ℝ) - switchedWCoprime j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p
      ≤ ∑ S ∈ (P2 x).powerset,
          ((switchedW j x : ℝ) - switchedWCoprime j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p :=
        sum_le_sum_of_subset_of_nonneg hDs fun S hS _ =>
          mul_nonneg (by linarith [hWC S]) (hprodnn S hS)
    _ ≤ ∑ S ∈ (P2 x).powerset, ∑ q ∈ S.filter (fun q => zN x ≤ q),
          9 * ((4 * (x : ℝ) + 3) / q) * ∏ p ∈ S, deltaSw p := by
        refine sum_le_sum fun S hS => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (switchedW_sub_le j x hx S fun p hp => hP p (mem_powerset.mp hS hp)) (hprodnn S hS)
    _ = ∑ q ∈ (P2 x).filter (fun q => zN x ≤ q), ∑ S ∈ (P2 x).powerset.filter (fun S => q ∈ S),
          9 * ((4 * (x : ℝ) + 3) / q) * ∏ p ∈ S, deltaSw p := by
        refine sum_comm' fun S q => ?_
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨hS, hqS, hq⟩; exact ⟨⟨hS, hqS⟩, hS hqS, hq⟩
        · rintro ⟨⟨hS, hqS⟩, -, hq⟩; exact ⟨hS, hqS, hq⟩
    _ ≤ _ := by
        refine sum_le_sum fun q hq => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left
          (sum_powerset_mem_le (P2 x) q (mem_filter.mp hq).1 deltaSw hδ) ?_
        positivity

/-- The constant of the product bound, `(1 + cSw/log(3/2))/log(3/2)`. -/
noncomputable def kSw : ℝ := (1 + cSw / Real.log (3 / 2)) / Real.log (3 / 2)

theorem kSw_pos : 0 < kSw := by
  have h : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  unfold kSw; have := cSw_pos; positivity

/-- **The correction, eventually**: for every `A`, the correction sum is at most
`x/(2 (log x)^{A+2})`; it is `≪ x^{29/30} log x`. -/
theorem correction_eventually (A : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∑ q ∈ (P2 x).filter (fun q => zN x ≤ q),
        9 * ((4 * (x : ℝ) + 3) / q) * (deltaSw q * ∏ p ∈ P2 x, (1 + deltaSw p)) ≤
      x / (2 * Real.log x ^ (A + 2)) := by
  have hK := kSw_pos
  have hlo := (isLittleO_log_rpow_rpow_atTop (A + 3) (by norm_num : (0 : ℝ) < 1 / 30)).bound
    (by positivity : (0 : ℝ) < 1 / (504 * kSw))
  have hlo' : ∀ᶠ x : ℕ in atTop, Real.log x ^ (A + 3) ≤ 1 / (504 * kSw) * (x : ℝ) ^ ((1 : ℝ) / 30) := by
    refine (tendsto_natCast_atTop_atTop.eventually (hlo.and (eventually_ge_atTop 1))).mono ?_
    intro x ⟨hx, hx1⟩
    have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hx
  have hz : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun x : ℕ => ySw x) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlo', hz.eventually_ge_atTop 3, hy.eventually_ge_atTop (3 / 2),
    hy.eventually_ge_atTop 1, hlog.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with x hxl hxz hy32 hy1 hl1 hx1
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  set L := Real.log x with hL
  set PP := ∏ p ∈ P2 x, (1 + deltaSw p) with hPPdef
  have hP : ∀ p ∈ P2 x, p.Prime := fun p hp => (mem_primesBelow.mp hp).1
  have hPP0 : 0 ≤ PP := prod_nonneg fun p hp => by have := deltaSw_mem (hP p hp); linarith
  -- `PP ⩽ kSw·L`
  have hPPle : PP ≤ kSw * L := by
    have h := prod_one_add_le (ySw x) hy32
    have hly : Real.log (ySw x) ≤ L := by
      unfold ySw; rw [Real.log_rpow hx0]; nlinarith [hl1]
    have hl32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    refine h.trans ?_
    unfold kSw
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hly hl32.le)
      (by have := cSw_pos; positivity)
  -- one term
  have hterm : ∀ q ∈ (P2 x).filter (fun q => zN x ≤ q),
      9 * ((4 * (x : ℝ) + 3) / q) * (deltaSw q * PP) ≤
        18 * (7 * x) / (x : ℝ) ^ ((1 : ℝ) / 5) * PP := by
    intro q hq
    obtain ⟨hqP, hzq⟩ := mem_filter.mp hq
    have hqz : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ q := le_zN_iff.mp hzq
    have hq3 : (3 : ℝ) ≤ q := hxz.trans hqz
    have hq0 : (0 : ℝ) < q := by linarith
    have hq2 : q ≠ 2 := by intro h; rw [h] at hq3; norm_num at hq3
    have hδ : deltaSw q ≤ 2 / q := by
      simp only [deltaSw, hq2, ite_false]
      rw [div_le_div_iff₀ (by linarith) hq0]; linarith
    have hsq : (x : ℝ) ^ ((1 : ℝ) / 5) ≤ (q : ℝ) * q := by
      have : (x : ℝ) ^ ((1 : ℝ) / 5) = (x : ℝ) ^ ((1 : ℝ) / 10) * (x : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_add hx0]; norm_num
      rw [this]
      exact mul_le_mul hqz hqz (by positivity) hq0.le
    have hx15 : (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 5) := by positivity
    calc 9 * ((4 * (x : ℝ) + 3) / q) * (deltaSw q * PP)
        ≤ 9 * ((4 * (x : ℝ) + 3) / q) * (2 / q * PP) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ hPP0) ?_
          positivity
      _ = 18 * (4 * (x : ℝ) + 3) / ((q : ℝ) * q) * PP := by field_simp; ring
      _ ≤ 18 * (7 * x) / (x : ℝ) ^ ((1 : ℝ) / 5) * PP := by
          refine mul_le_mul_of_nonneg_right ?_ hPP0
          exact div_le_div₀ (by positivity) (by linarith) hx15 hsq
  -- the count
  have hcard : (((P2 x).filter (fun q => zN x ≤ q)).card : ℝ) ≤ 2 * ySw x := by
    have h1 : ((P2 x).filter (fun q => zN x ≤ q)).card ≤ ⌈ySw x⌉₊ :=
      (card_filter_le _ _).trans ((card_filter_le _ _).trans (by rw [card_range]))
    have h2 : (⌈ySw x⌉₊ : ℝ) < ySw x + 1 := Nat.ceil_lt_add_one (by linarith)
    have : (((P2 x).filter (fun q => zN x ≤ q)).card : ℝ) ≤ ⌈ySw x⌉₊ := by exact_mod_cast h1
    linarith
  -- the exponent `1/6 − 1/5 = −1/30`
  have hexp : ySw x / (x : ℝ) ^ ((1 : ℝ) / 5) * (x : ℝ) ^ ((1 : ℝ) / 30) = 1 := by
    unfold ySw
    rw [div_mul_eq_mul_div, ← Real.rpow_add hx0, div_eq_one_iff_eq (by positivity)]
    norm_num
  have hLA : 0 < L ^ (A + 2) := Real.rpow_pos_of_pos (by linarith) _
  have hL3 : L ^ (A + 3) = L ^ (A + 2) * L := by
    rw [show A + 3 = (A + 2) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
  have hx30 : (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 30) := by positivity
  calc ∑ q ∈ (P2 x).filter (fun q => zN x ≤ q),
        9 * ((4 * (x : ℝ) + 3) / q) * (deltaSw q * PP)
      ≤ ((P2 x).filter (fun q => zN x ≤ q)).card • (18 * (7 * x) / (x : ℝ) ^ ((1 : ℝ) / 5) * PP) :=
        sum_le_card_nsmul _ _ _ hterm
    _ ≤ 2 * ySw x * (18 * (7 * x) / (x : ℝ) ^ ((1 : ℝ) / 5) * (kSw * L)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul hcard (mul_le_mul_of_nonneg_left hPPle (by positivity))
          (by positivity) (by unfold ySw; positivity)
    _ = 252 * kSw * x * L * (ySw x / (x : ℝ) ^ ((1 : ℝ) / 5)) := by ring
    _ = 252 * kSw * x * L / (x : ℝ) ^ ((1 : ℝ) / 30) := by
        rw [eq_div_iff hx30.ne', mul_assoc, hexp, mul_one]
    _ ≤ x / (2 * L ^ (A + 2)) := by
        rw [div_le_div_iff₀ hx30 (by positivity)]
        have h := mul_le_mul_of_nonneg_left hxl (by positivity : (0 : ℝ) ≤ 504 * kSw * x)
        rw [hL3] at h
        have e : 504 * kSw * x * (1 / (504 * kSw) * (x : ℝ) ^ ((1 : ℝ) / 30)) =
            x * (x : ℝ) ^ ((1 : ℝ) / 30) := by field_simp
        rw [e] at h
        nlinarith

/-! ### The hypotheses of the linear sieve -/

/-- The level: `(x^{1/6})^{2.994} = x^{0.499}`. -/
theorem ySw_rpow_level (x : ℕ) : ySw x ^ ((2994 : ℝ) / 1000) = switchedLevel x := by
  unfold ySw switchedLevel
  rw [← Real.rpow_mul (Nat.cast_nonneg x)]
  norm_num

/-- The size of `W_j`: `c·x/log x ⩽ W_j ⩽ 4x`, eventually. -/
theorem switchedW_size (hSW : siegelWalfisz_obligation) (j : Fin 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c * x / Real.log x ≤ (switchedW j x : ℝ) ∧ (switchedW j x : ℝ) ≤ 4 * x := by
  obtain ⟨c, hc, hlow⟩ := switchedW_ge hSW j
  refine ⟨c, hc, ?_⟩
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlow, switchedMass_le hSW j one_pos, hlog.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with x hl hu hl1 hx1
  refine ⟨hl, hu.trans ?_⟩
  have hD : switchedDensityBound j ≤ 1 := by
    unfold switchedDensityBound; split_ifs <;> norm_num
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have h2x : 2 * (x : ℝ) / Real.log x ≤ 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hD0 : 0 ≤ switchedDensityBound j + 1 := by
    unfold switchedDensityBound; split_ifs <;> norm_num
  calc (switchedDensityBound j + 1) * (2 * x / Real.log x) ≤ 2 * (2 * x) :=
        mul_le_mul (by linarith) h2x (by positivity) (by norm_num)
    _ = 4 * x := by ring

/-- **The switched family satisfies the hypotheses of the linear sieve** at `u = 2.994`,
`C = 2·dimConst + 1`, conditional on `siegelWalfisz_obligation` (sizes) and
`switchedDistribution_obligation` (Axiom 3). -/
theorem linearSieveHyp_switched (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) (j : Fin 2) :
    LinearSieveHyp NSw (seqB j) P2 deltaSw (fun x => (switchedW j x : ℝ)) ySw (2994 / 1000)
      cSw := by
  obtain ⟨c, hc, hsize⟩ := switchedW_size hSW j
  obtain ⟨hpow, htend, hrem⟩ := size_transfer hc (by norm_num : (1 : ℝ) ≤ 4) hsize
  refine ⟨fun x k => ?_, fun x p hp => ?_, fun x p hp => deltaSw_mem (mem_primesBelow.mp hp).1,
    cSw_pos.le, fun x y₁ y₂ h1 h12 => axiom2_sw (P2 x) (fun p hp => (mem_primesBelow.mp hp).1)
      y₁ y₂ h1 h12, (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop,
    htend, ?_, ?_⟩
  · unfold seqB; split_ifs <;> positivity
  · obtain ⟨hpp, hpy⟩ := mem_primesBelow.mp hp; exact ⟨hpp, hpy.le⟩
  · filter_upwards [hpow (499 / 1000) (by norm_num)] with x hx
    rw [ySw_rpow_level]; exact hx
  · intro A hA
    have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hSD j (A + 3) (by linarith), correction_eventually A, hrem A hA,
      hlog.eventually_ge_atTop 2, eventually_ge_atTop 1] with x hSDx hcorr hsz hl2 hx1
    set Ds := (P2 x).powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ ySw x ^ ((2994 : ℝ) / 1000))
      with hDs
    have hprime : ∀ S ∈ Ds, ∀ q ∈ S, q.Prime := fun S hS q hq =>
      (mem_primesBelow.mp ((mem_powerset.mp (mem_filter.mp hS).1) hq)).1
    have hsupp : ∀ S ∈ Ds, ((∏ q ∈ S, q : ℕ) : ℝ) ≤ switchedLevel x := fun S hS => by
      rw [← ySw_rpow_level]; exact (mem_filter.mp hS).2
    have hL0 : 0 < Real.log x := by linarith
    have hLA : 0 < Real.log x ^ (A + 2) := Real.rpow_pos_of_pos hL0 _
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hrem3 : (x : ℝ) / Real.log x ^ (A + 3) ≤ x / (2 * Real.log x ^ (A + 2)) := by
      have e : Real.log x ^ (A + 3) = Real.log x ^ (A + 2) * Real.log x := by
        rw [show A + 3 = (A + 2) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
      rw [e]
      exact div_le_div_of_nonneg_left hx0 (by positivity) (by nlinarith)
    calc ∑ S ∈ Ds, |sieveRemainder (seqB j x) (NSw x) (switchedW j x) deltaSw S|
        ≤ ∑ S ∈ Ds, (|(switchedClass j x (∏ p ∈ S, p) : ℝ) -
              (switchedWCoprime j x (∏ p ∈ S, p) : ℝ) / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)| +
            ((switchedW j x : ℝ) - switchedWCoprime j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p) :=
          sum_le_sum fun S hS => abs_sieveRemainder_le j x S (hprime S hS)
      _ = ∑ S ∈ Ds, |(switchedClass j x (∏ p ∈ S, p) : ℝ) -
              (switchedWCoprime j x (∏ p ∈ S, p) : ℝ) / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)| +
            ∑ S ∈ Ds, ((switchedW j x : ℝ) - switchedWCoprime j x (∏ p ∈ S, p)) *
              ∏ p ∈ S, deltaSw p := sum_add_distrib
      _ ≤ switchedRemSum j x + x / (2 * Real.log x ^ (A + 2)) :=
          add_le_add (sum_le_switchedRemSum j x Ds hprime hsupp)
            ((correction_sum_le j x hx1 Ds (filter_subset _ _)).trans hcorr)
      _ ≤ x / (2 * Real.log x ^ (A + 2)) + x / (2 * Real.log x ^ (A + 2)) := by
          linarith
      _ = x / Real.log x ^ (A + 2) := by field_simp; ring
      _ ≤ _ := hsz

/-! ### WS3: the upper bound for the switched sums -/

/-- **The switched sums, upper bound** (WS3), conditional on `linearSieve_obligation`,
`siegelWalfisz_obligation` and `switchedDistribution_obligation`: for `j = 0, 1` and every
`η > 0`, eventually
`T_j(x) ⩽ W_j(x)·V₂(x^{1/6})·(2e^γ F₀(2.994) + η)`, with
`V₂ = ∏_{p < x^{1/6}} (1 − δ(p))` (`δ(2) = 1/2`). The upper linear sieve at `u = 2.994`
(level `x^{0.499}`) on the switched sequence ([MS2017] p. 33). Not a positive count, and
nothing about Sophie Germain primes. -/
theorem switched_upper (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) (j : Fin 2) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      switchedT j x ≤ (switchedW j x : ℝ) * sieveV deltaSw (P2 x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 (2994 / 1000) + η) := by
  intro η hη
  filter_upwards [hLS _ _ _ _ _ _ _ _ (linearSieveHyp_switched hSW hSD j) η hη,
    eventually_ge_atTop 1] with x hx hx1
  exact (switchedT_le_siftedSum j x hx1).trans (hx.2 (by norm_num) (by norm_num))

/-! ### WS4: the normalisation -/

/-- For `y > 2`, the primes below `y` are `2` and the odd primes below `y`. -/
theorem primesBelow_eq_insert {y : ℝ} (hy : 2 < y) : primesBelow y = insert 2 (oddPrimesBelow y) := by
  ext p
  rw [mem_insert, mem_primesBelow, mem_oddPrimesBelow]
  constructor
  · rintro ⟨hp, hpy⟩
    by_cases h : p = 2
    · exact Or.inl h
    · exact Or.inr ⟨hp, h, hpy⟩
  · rintro (rfl | ⟨hp, -, hpy⟩)
    · exact ⟨Nat.prime_two, by push_cast; exact hy⟩
    · exact ⟨hp, hpy⟩

/-- **`V₂ = ½·V₁`**: for `y > 2`, `∏_{p < y} (1 − δ(p)) = ½·∏_{2 < p < y} (1 − 1/(p − 1))`. -/
theorem sieveV_P2 (x : ℕ) (hy : 2 < ySw x) : sieveV deltaSw (P2 x) = 1 / 2 * V1 (ySw x) := by
  unfold sieveV P2 V1
  rw [primesBelow_eq_insert hy, prod_insert (fun h => (mem_oddPrimesBelow.mp h).2.1 rfl)]
  congr 1
  · simp [deltaSw]; norm_num
  · refine prod_congr rfl fun p hp => ?_
    simp [deltaSw, (mem_oddPrimesBelow.mp hp).2.1]

theorem two_exp_sieveF0_pos : 0 < 2 * Real.exp Real.eulerMascheroniConstant *
    ChenMargin.sieveF0 (2994 / 1000) := by
  rw [ChenMargin.sieveF0_of_le (by norm_num)]
  positivity

/-- `x/log x ⩽ (1 + ε)·X₁` eventually. -/
theorem div_log_le_msLogWeightSum {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) / Real.log x ≤ (1 + ε) * msLogWeightSum x := by
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (Real.log 2 / ε + 1), eventually_ge_atTop 2]
    with x hl hx2
  have hx : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL0 : 0 < Real.log x := by have : 0 ≤ Real.log 2 / ε := by positivity
                                  linarith
  have hge := msLogWeightSum_ge x (by omega)
  have hlog2x : Real.log (2 * x) ≤ (1 + ε) * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ ε * Real.log x := by
      have h := (div_le_iff₀ hε).mp (by linarith : Real.log 2 / ε ≤ Real.log x)
      linarith
    linarith
  have hl2x : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  calc (x : ℝ) / Real.log x = (1 + ε) * (x / ((1 + ε) * Real.log x)) := by
        field_simp
    _ ≤ (1 + ε) * (x / Real.log (2 * x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact div_le_div_of_nonneg_left (by linarith) hl2x hlog2x
    _ ≤ (1 + ε) * msLogWeightSum x := mul_le_mul_of_nonneg_left hge (by linarith)

/-- **The switched sums, normalised** (WS4), conditional on `linearSieve_obligation`,
`siegelWalfisz_obligation` and `switchedDistribution_obligation`: for `j = 0, 1` and every
`η > 0`, eventually
`T_j(x) ⩽ X₁·V₁(x^{1/10})·(2e^γ·(3/5)·F₀(2.994)·D_j + η)`, with `X₁ = msLogWeightSum`,
`D₀ = 23/40`, `D₁ = 7/5000` (`switchedDensityBound`, upper Riemann sums for `δ(B_j)`): the
normalisation `W_j V₂(x^{1/6}) ⩽ D_j·(3/5)·X₁V₁(x^{1/10})·(1 + o(1))` of [MS2017] p. 33, from
`V₂ = ½V₁(x^{1/6})`, `V₁(x^{1/6})/V₁(x^{1/10}) → 3/5` (Brief 74) and `X₁ ~ x/log x`. This
is the `T`-part of `chenMargin` with `D_j` in place of `δ(B_j)`. Not a positive count. -/
theorem switched_upper_normalised (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) (j : Fin 2) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      switchedT j x ≤ msLogWeightSum x * V1 (zChen x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) * switchedDensityBound j) + η) := by
  intro η hη
  set F := 2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 (2994 / 1000) with hF
  set D := switchedDensityBound j with hD
  have hF0 : 0 < F := two_exp_sieveF0_pos
  have hD0 : 0 ≤ D := by rw [hD]; unfold switchedDensityBound; split_ifs <;> norm_num
  -- the choice of `ε`
  set g : ℝ → ℝ := fun ε => (D + ε) * (1 + ε) * (3 / 5 + ε) * (F + ε) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hlim : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hgε, hε⟩ := ((hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (g 0) hη))).and
    self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hε
  have hg0 : g 0 = 2 * Real.exp Real.eulerMascheroniConstant *
      (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) * D) := by rw [hg, hF]; ring
  have hy : Tendsto (fun x : ℕ => ySw x) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hratio := V1_ratio_tendsto_chen.eventually (gt_mem_nhds (lt_add_of_pos_right (3 / 5 : ℝ) hε))
  filter_upwards [switched_upper hLS hSW hSD j ε hε, switchedMass_le hSW j hε,
    div_log_le_msLogWeightSum hε, hratio, hy.eventually_gt_atTop 2, eventually_ge_atTop 2]
    with x hT hW hX hV hy2 hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hVz : 0 < V1 (zChen x) := V1_pos _
  have hVy : 0 < V1 (ySw x) := V1_pos _
  have hVy' : V1 (ySw x) ≤ (3 / 5 + ε) * V1 (zChen x) := by
    have : V1 (ySw x) / V1 (zChen x) < 3 / 5 + ε := hV
    rw [div_lt_iff₀ hVz] at this; exact this.le
  have hX0 : 0 ≤ msLogWeightSum x := by
    unfold msLogWeightSum
    refine sum_nonneg fun n hn => div_nonneg zero_le_one (Real.log_nonneg ?_)
    have := (mem_Ico.mp hn).1; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  rw [sieveV_P2 x hy2] at hT
  calc switchedT j x ≤ (switchedW j x : ℝ) * (1 / 2 * V1 (ySw x)) * (F + ε) := hT
    _ ≤ ((D + ε) * (2 * x / Real.log x)) * (1 / 2 * V1 (ySw x)) * (F + ε) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (by positivity)) ?_
        linarith
    _ = (D + ε) * ((x : ℝ) / Real.log x) * V1 (ySw x) * (F + ε) := by ring
    _ ≤ (D + ε) * ((1 + ε) * msLogWeightSum x) * ((3 / 5 + ε) * V1 (zChen x)) * (F + ε) := by
        have h1 : 0 ≤ D + ε := by linarith
        have h2 : 0 ≤ F + ε := by linarith
        have h3 : 0 ≤ (x : ℝ) / Real.log x := by positivity
        gcongr
    _ = msLogWeightSum x * V1 (zChen x) * g ε := by rw [hg]; ring
    _ ≤ msLogWeightSum x * V1 (zChen x) * (g 0 + η) :=
        mul_le_mul_of_nonneg_left hgε.le (mul_nonneg hX0 hVz.le)
    _ = _ := by rw [hg0]

end PsiQ2.SwitchedSieve
