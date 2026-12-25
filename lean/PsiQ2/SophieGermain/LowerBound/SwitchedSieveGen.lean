import PsiQ2.SophieGermain.LowerBound.SwitchedSieve
import PsiQ2.SophieGermain.LowerBound.SwitchedGrid8
import PsiQ2.SophieGermain.LowerBound.SwitchedBVGen
import PsiQ2.SophieGermain.LowerBound.ChenSmallTermGen

/-!
# Brief 99, WS4: the switched upper sieve for general exponents

**Conditional file.** The general endpoints assume `linearSieve_obligation` (GSM 203
p. 202), `siegelWalfisz_obligation` and `switchedDistributionGen_obligation α β`; the
instance at `(1/8, 3/10)` discharges the third by `switchedDistribution8_of_siegelWalfisz`
(WS3), and its `_proved` forms discharge all three (Briefs 87 and 90). Siegel–Walfisz is
ineffective.

Brief 75's switched sieve (`SwitchedSieve.lean`, frozen) on the triples of
`switchedTriplesGen α β`: the sequence `b_k = a_j(x, 2k + 1)` on `k ∈ [x + 1, 2x]`, sifted
by all primes `p < x^{1/6}` with `δ(2) = 1/2`, `δ(p) = 1/(p − 1)`, level
`(x^{1/6})^{2.994} = x^{0.499}`, unchanged. The parameter-free lemmas of that file are
used unchanged; the dependent ones are restated with suffix `Gen`. The exponents enter
through
* `α ⩽ β` (`z ⩽ y`) and `1/10 ⩽ α` (every prime factor of a counted value is
  `⩾ x^{1/10}`, which keeps the correction `W^{(d)} → W` at `≪ x^{29/30} log x`);
* the size of `W_j`: `W_j ⩽ 18x` always (`switchedWGen_le_eighteen`), and a lower bound
  `c·x/log x ⩽ W_j`, which the general theorems take as a hypothesis and the instance
  proves from one box per region (`switchedW8_ge`);
* the normalisation: `V₁(x^{1/6})/V₁(x^α) → 6α` (`V1_ratio_tendsto_gen`, needs
  `α ⩽ 1/6`), with a density bound `D_j` for `W_j` as a hypothesis.

At `(1/8, 3/10)`: `6α = 3/4`, `D₀⁸ = 578443/1000000`, `D₁⁸ = 27763/1000000` (WS2). This is
the switched part of Chen's comparison, not a count; nothing about Sophie Germain primes.
-/

namespace PsiQ2.SwitchedSieveGen

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.ChenPositiveCount PsiQ2.ChenMainTerms
  PsiQ2.SwitchedSieve PsiQ2.SwitchedDistributionGen PsiQ2.SwitchedMassGen PsiQ2.ChenParamsGen
  PsiQ2.SwitchedBVGen PsiQ2.SwitchedGrid8

variable {α β : ℝ}

/-- The switched sequence `b_k = a_j(x, 2k + 1)` for `k ∈ [x + 1, 2x]`, `0` otherwise. -/
noncomputable def seqBGen (α β : ℝ) (j : Fin 2) (x k : ℕ) : ℝ :=
  if x + 1 ≤ k ∧ k ≤ 2 * x then (switchedAGen α β j x (2 * k + 1) : ℝ) else 0


/-- **The switched sum** `T_j(x) = Σ_{x < p ⩽ 2x} a_j(x, 2p + 1)`. -/
noncomputable def switchedTGen (α β : ℝ) (j : Fin 2) (x : ℕ) : ℝ :=
  ∑ p ∈ primesIn x, (switchedAGen α β j x (2 * p + 1) : ℝ)


/-- The sums of `b` over a filter of `[1, 2x]` are sums of `a_j(x, 2n + 3)` over `n ∈ [x, 2x)`. -/
theorem sum_seqB_filterGen (j : Fin 2) (x : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ k ∈ (Icc 1 (NSw x)).filter Q, seqBGen α β j x k =
      ∑ n ∈ (Ico x (2 * x)).filter (fun n => Q (n + 1)), (switchedAGen α β j x (2 * n + 3) : ℝ) := by
  have hsub : (Icc (x + 1) (2 * x)).filter Q ⊆ (Icc 1 (NSw x)).filter Q := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_filter.mp hk
    rw [mem_Icc] at h1
    exact mem_filter.mpr ⟨by unfold NSw; rw [mem_Icc]; omega, h2⟩
  rw [← sum_subset hsub (fun k hk hk' => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hk
    have : ¬ (x + 1 ≤ k ∧ k ≤ 2 * x) := fun h =>
      hk' (mem_filter.mpr ⟨mem_Icc.mpr h, h2⟩)
    simp only [seqBGen, this, ite_false])]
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
    simp only [seqBGen, h1, and_self, ite_true]
    congr 2; omega


/-- The class sum, indexed by `n`: `Σ_{m ≡ 1 (2d)} a_j(m) = Σ_{n ∈ [x, 2x), d | n + 1} a_j(2n + 3)`. -/
theorem switchedClass_eqGen (j : Fin 2) (x d : ℕ) :
    (switchedClassGen α β j x d : ℝ) =
      ∑ n ∈ (Ico x (2 * x)).filter (fun n => d ∣ n + 1), (switchedAGen α β j x (2 * n + 3) : ℝ) := by
  unfold switchedClassGen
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
theorem divSum_seqBGen (j : Fin 2) (x d : ℕ) :
    divSum (seqBGen α β j x) (NSw x) d = (switchedClassGen α β j x d : ℝ) := by
  unfold divSum
  rw [sum_seqB_filterGen j x (fun k => d ∣ k), switchedClass_eqGen j x d]


/-- `T_j(x) ⩽ S(b, P)`: a prime `k ∈ (x, 2x]` has no prime factor below `x^{1/6}`. -/
theorem switchedT_le_siftedSumGen (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) :
    switchedTGen α β j x ≤ LinearSieve.siftedSum (seqBGen α β j x) (NSw x) (P2 x) := by
  unfold LinearSieve.siftedSum switchedTGen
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
    simp only [seqBGen, show x + 1 ≤ k ∧ k ≤ 2 * x by omega, and_self, ite_true]
  · unfold seqBGen; split_ifs <;> positivity


theorem primes_of_memGen {j : Fin 2} {x m : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ switchedTriplesGen α β j x m) :
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 * t.2.1 * t.2.2 = m := by
  obtain ⟨p₁, p₂, p₃⟩ := t
  fin_cases j
  · obtain ⟨h1, h2, h3, h4, -⟩ := mem_switchedTriplesGen_zero.mp ht; exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := mem_switchedTriplesGen_one.mp ht; exact ⟨h1, h2, h3, h4⟩


/-- **`a_j(x, m) ⩽ 9`**: a triple is determined by `(p₁, p₂)`, two of the at most three
prime factors of `m`. -/
theorem switchedA_le_nineGen (j : Fin 2) (x m : ℕ) : switchedAGen α β j x m ≤ 9 := by
  unfold switchedAGen
  rcases (switchedTriplesGen α β j x m).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · rw [h, card_empty]; norm_num
  obtain ⟨h1, h2, h3, h4⟩ := primes_of_memGen ht₀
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
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1)) (switchedTriplesGen α β j x m : Set _) := by
    intro t ht s hs hts
    simp only [Prod.mk.injEq] at hts
    obtain ⟨t1, t2, t3, t4⟩ := primes_of_memGen ht
    obtain ⟨s1, s2, s3, s4⟩ := primes_of_memGen hs
    have hpos : 0 < t.1 * t.2.1 := Nat.mul_pos t1.pos t2.pos
    have : t.2.2 = s.2.2 := by
      rw [hts.1, hts.2] at t4 hpos
      exact Nat.eq_of_mul_eq_mul_left hpos (t4.trans s4.symm)
    exact Prod.ext hts.1 (Prod.ext hts.2 this)
  rw [← card_image_of_injOn hinj]
  have himg : (switchedTriplesGen α β j x m).image (fun t => (t.1, t.2.1)) ⊆
      m.primeFactors ×ˢ m.primeFactors := by
    intro pr hpr
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hpr
    obtain ⟨t1, t2, -, t4⟩ := primes_of_memGen ht
    refine mem_product.mpr ⟨?_, ?_⟩
    · exact Nat.mem_primeFactors.mpr ⟨t1, ⟨t.2.1 * t.2.2, by rw [← t4]; ring⟩, hm0⟩
    · exact Nat.mem_primeFactors.mpr ⟨t2, ⟨t.1 * t.2.2, by rw [← t4]; ring⟩, hm0⟩
  refine (card_le_card himg).trans ?_
  rw [card_product]
  nlinarith


/-- Every prime factor of a counted `m` is at least `zGen α x`. -/
theorem zGen_le_of_dvd (hαβ : α ≤ β) {j : Fin 2} {x m q : ℕ} (hx : 1 ≤ x) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ switchedTriplesGen α β j x m) (hq : q.Prime) (hqm : q ∣ m) : zGen α x ≤ q := by
  obtain ⟨p₁, p₂, p₃⟩ := t
  have hzy := zGen_le_yGen hαβ hx
  fin_cases j
  · obtain ⟨h1, h2, h3, h4, h5, -, h7, -, h9, -⟩ := mem_switchedTriplesGen_zero.mp ht
    rw [← h4] at hqm
    rcases (Nat.Prime.dvd_mul hq).mp hqm with h | h
    · rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
      · rw [(Nat.prime_dvd_prime_iff_eq hq h1).mp h']; exact h5
      · rw [(Nat.prime_dvd_prime_iff_eq hq h2).mp h']; omega
    · rw [(Nat.prime_dvd_prime_iff_eq hq h3).mp h]; exact h9
  · obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -⟩ := mem_switchedTriplesGen_one.mp ht
    rw [← h4] at hqm
    rcases (Nat.Prime.dvd_mul hq).mp hqm with h | h
    · rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
      · rw [(Nat.prime_dvd_prime_iff_eq hq h1).mp h']; omega
      · rw [(Nat.prime_dvd_prime_iff_eq hq h2).mp h']; omega
    · rw [(Nat.prime_dvd_prime_iff_eq hq h3).mp h]; exact h8


/-- **The correction, one modulus**: `W − W^{(d)} ⩽ Σ_{q ∈ S, q ⩾ zN} 9(4x + 3)/q`, `d = ∏ S`. -/
theorem switchedW_sub_leGen (hαβ : α ≤ β) (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (switchedWGen α β j x : ℝ) - switchedWCoprimeGen α β j x (∏ p ∈ S, p) ≤
      ∑ q ∈ S.filter (fun q => zGen α x ≤ q), 9 * ((4 * (x : ℝ) + 3) / q) := by
  set d := ∏ p ∈ S, p with hd
  set S' := S.filter (fun q => zGen α x ≤ q) with hS'
  have hsplit : switchedWGen α β j x = switchedWCoprimeGen α β j x d +
      ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d), switchedAGen α β j x m :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d), switchedAGen α β j x m ≤
      ∑ q ∈ S', 9 * ((4 * x + 3) / q) := by
    calc ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d), switchedAGen α β j x m
        ≤ ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d),
            ∑ q ∈ S', if q ∣ m then switchedAGen α β j x m else 0 := by
          refine sum_le_sum fun m hm => ?_
          rcases Nat.eq_zero_or_pos (switchedAGen α β j x m) with h0 | hpos
          · rw [h0]; exact Nat.zero_le _
          obtain ⟨t, ht⟩ := card_pos.mp hpos
          obtain ⟨q, hq, hqm, hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hm).2
          obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hqd
          have hqS : q ∈ S := ((Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp hqp) ▸ hp
          have hqS' : q ∈ S' := mem_filter.mpr ⟨hqS, zGen_le_of_dvd hαβ hx ht hq hqm⟩
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun q =>
            if q ∣ m then switchedAGen α β j x m else 0) (fun _ _ => Nat.zero_le _) hqS')
          simp [hqm]
      _ = ∑ q ∈ S', ∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d),
            if q ∣ m then switchedAGen α β j x m else 0 := sum_comm
      _ ≤ ∑ q ∈ S', ∑ m ∈ switchedValues x, if q ∣ m then switchedAGen α β j x m else 0 :=
          sum_le_sum fun q _ => sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ q ∈ S', ∑ m ∈ (switchedValues x).filter (fun m => q ∣ m), switchedAGen α β j x m := by
          refine sum_congr rfl fun q _ => ?_
          rw [sum_filter]
      _ ≤ ∑ q ∈ S', 9 * ((4 * x + 3) / q) := by
          refine sum_le_sum fun q _ => ?_
          calc ∑ m ∈ (switchedValues x).filter (fun m => q ∣ m), switchedAGen α β j x m
              ≤ ∑ m ∈ (switchedValues x).filter (fun m => q ∣ m), 9 :=
                sum_le_sum fun m _ => switchedA_le_nineGen j x m
            _ = 9 * ((switchedValues x).filter (fun m => q ∣ m)).card := by
                rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 9 * ((4 * x + 3) / q) := Nat.mul_le_mul_left 9 (card_values_dvd_le x q)
  have h1 : (switchedWGen α β j x : ℝ) ≤ switchedWCoprimeGen α β j x d + ∑ q ∈ S', ((9 * ((4 * x + 3) / q) : ℕ) : ℝ) := by
    rw [hsplit]; push_cast
    have : ((∑ m ∈ (switchedValues x).filter (fun m => ¬ Nat.Coprime m d), switchedAGen α β j x m : ℕ) : ℝ)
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


/-- **The remainder at `d = ∏ S`**: `r_d = A_d − W·∏δ = Σ_{m ≡ 1 (2d)} a − W/φ(2d)`. -/
theorem sieveRemainder_seqBGen (j : Fin 2) (x : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    sieveRemainder (seqBGen α β j x) (NSw x) (switchedWGen α β j x) deltaSw S =
      (switchedClassGen α β j x (∏ p ∈ S, p) : ℝ) -
        (switchedWGen α β j x : ℝ) / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ) := by
  unfold sieveRemainder
  rw [divSum_seqBGen, prod_deltaSw S hS]
  ring


/-- `|r_d| ⩽ |Σ_{m ≡ 1 (2d)} a − W^{(d)}/φ(2d)| + (W − W^{(d)})·∏δ`. -/
theorem abs_sieveRemainder_leGen (j : Fin 2) (x : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    |sieveRemainder (seqBGen α β j x) (NSw x) (switchedWGen α β j x) deltaSw S| ≤
      |(switchedClassGen α β j x (∏ p ∈ S, p) : ℝ) - (switchedWCoprimeGen α β j x (∏ p ∈ S, p) : ℝ) /
          (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)| +
        ((switchedWGen α β j x : ℝ) - switchedWCoprimeGen α β j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p := by
  rw [sieveRemainder_seqBGen j x S hS, prod_deltaSw S hS]
  have hWC : (switchedWCoprimeGen α β j x (∏ p ∈ S, p) : ℝ) ≤ switchedWGen α β j x := by
    exact_mod_cast sum_le_sum_of_subset (filter_subset _ _)
  have hφ : (0 : ℝ) ≤ 1 / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ) := by positivity
  have e : (switchedClassGen α β j x (∏ p ∈ S, p) : ℝ) - (switchedWGen α β j x : ℝ) /
        (Nat.totient (2 * ∏ p ∈ S, p) : ℝ) =
      ((switchedClassGen α β j x (∏ p ∈ S, p) : ℝ) - (switchedWCoprimeGen α β j x (∏ p ∈ S, p) : ℝ) /
        (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)) -
      ((switchedWGen α β j x : ℝ) - switchedWCoprimeGen α β j x (∏ p ∈ S, p)) *
        (1 / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)) := by ring
  rw [e]
  refine (abs_sub _ _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (mul_nonneg (by linarith) hφ)]


/-- The squarefree products of the sets of primes below the level inject into the moduli of
`switchedRemSum`. -/
theorem sum_le_switchedRemSumGen (j : Fin 2) (x : ℕ) (Ds : Finset (Finset ℕ))
    (hprime : ∀ S ∈ Ds, ∀ q ∈ S, q.Prime)
    (hsupp : ∀ S ∈ Ds, ((∏ q ∈ S, q : ℕ) : ℝ) ≤ switchedLevel x) :
    ∑ S ∈ Ds, |(switchedClassGen α β j x (∏ p ∈ S, p) : ℝ) - (switchedWCoprimeGen α β j x (∏ p ∈ S, p) : ℝ) /
        (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)| ≤ switchedRemSumGen α β j x := by
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) Ds := by
    intro S hS S' hS' hSS'
    have h1 := Nat.primeFactors_prod fun q hq => hprime S hS q hq
    have h2 := Nat.primeFactors_prod fun q hq => hprime S' hS' q hq
    simp only at hSS'
    rw [← h1, ← h2, hSS']
  unfold switchedRemSumGen
  rw [← sum_image (f := fun r => |(switchedClassGen α β j x r : ℝ) - (switchedWCoprimeGen α β j x r : ℝ) /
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


/-- **The correction sum**: summed over all `S ⊆ P2`, the corrections are at most
`Σ_{q ∈ P2, q ⩾ zN} 9(4x + 3)/q · δ(q) · ∏(1 + δ)`. -/
theorem correction_sum_leGen (hαβ : α ≤ β) (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) (Ds : Finset (Finset ℕ))
    (hDs : Ds ⊆ (P2 x).powerset) :
    ∑ S ∈ Ds, ((switchedWGen α β j x : ℝ) - switchedWCoprimeGen α β j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p ≤
      ∑ q ∈ (P2 x).filter (fun q => zGen α x ≤ q),
        9 * ((4 * (x : ℝ) + 3) / q) * (deltaSw q * ∏ p ∈ P2 x, (1 + deltaSw p)) := by
  have hP : ∀ p ∈ P2 x, p.Prime := fun p hp => (mem_primesBelow.mp hp).1
  have hδ : ∀ p ∈ P2 x, 0 ≤ deltaSw p := fun p hp => (deltaSw_mem (hP p hp)).1
  have hprodnn : ∀ S ∈ (P2 x).powerset, 0 ≤ ∏ p ∈ S, deltaSw p := fun S hS =>
    prod_nonneg fun p hp => hδ p (mem_powerset.mp hS hp)
  have hWC : ∀ S : Finset ℕ, (switchedWCoprimeGen α β j x (∏ p ∈ S, p) : ℝ) ≤ switchedWGen α β j x := fun S => by
    exact_mod_cast sum_le_sum_of_subset (filter_subset _ _)
  calc ∑ S ∈ Ds, ((switchedWGen α β j x : ℝ) - switchedWCoprimeGen α β j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p
      ≤ ∑ S ∈ (P2 x).powerset,
          ((switchedWGen α β j x : ℝ) - switchedWCoprimeGen α β j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p :=
        sum_le_sum_of_subset_of_nonneg hDs fun S hS _ =>
          mul_nonneg (by linarith [hWC S]) (hprodnn S hS)
    _ ≤ ∑ S ∈ (P2 x).powerset, ∑ q ∈ S.filter (fun q => zGen α x ≤ q),
          9 * ((4 * (x : ℝ) + 3) / q) * ∏ p ∈ S, deltaSw p := by
        refine sum_le_sum fun S hS => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (switchedW_sub_leGen hαβ j x hx S fun p hp => hP p (mem_powerset.mp hS hp)) (hprodnn S hS)
    _ = ∑ q ∈ (P2 x).filter (fun q => zGen α x ≤ q), ∑ S ∈ (P2 x).powerset.filter (fun S => q ∈ S),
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


/-- **The correction, eventually**: for every `A`, the correction sum is at most
`x/(2 (log x)^{A+2})`; it is `≪ x^{29/30} log x`. -/
theorem correction_eventuallyGen (hα : 1 / 10 ≤ α) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∑ q ∈ (P2 x).filter (fun q => zGen α x ≤ q),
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
  have hterm : ∀ q ∈ (P2 x).filter (fun q => zGen α x ≤ q),
      9 * ((4 * (x : ℝ) + 3) / q) * (deltaSw q * PP) ≤
        18 * (7 * x) / (x : ℝ) ^ ((1 : ℝ) / 5) * PP := by
    intro q hq
    obtain ⟨hqP, hzq⟩ := mem_filter.mp hq
    have hqz : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ q :=
      (rpow_le_of_le_exp hx1 hα).trans (le_zGen_iff.mp hzq)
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
  have hcard : (((P2 x).filter (fun q => zGen α x ≤ q)).card : ℝ) ≤ 2 * ySw x := by
    have h1 : ((P2 x).filter (fun q => zGen α x ≤ q)).card ≤ ⌈ySw x⌉₊ :=
      (card_filter_le _ _).trans ((card_filter_le _ _).trans (by rw [card_range]))
    have h2 : (⌈ySw x⌉₊ : ℝ) < ySw x + 1 := Nat.ceil_lt_add_one (by linarith)
    have : (((P2 x).filter (fun q => zGen α x ≤ q)).card : ℝ) ≤ ⌈ySw x⌉₊ := by exact_mod_cast h1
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
  calc ∑ q ∈ (P2 x).filter (fun q => zGen α x ≤ q),
        9 * ((4 * (x : ℝ) + 3) / q) * (deltaSw q * PP)
      ≤ ((P2 x).filter (fun q => zGen α x ≤ q)).card • (18 * (7 * x) / (x : ℝ) ^ ((1 : ℝ) / 5) * PP) :=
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


/-- `W_j ⩽ 18x`: `2x` values, each with at most `9` triples. -/
theorem switchedWGen_le_eighteen (j : Fin 2) (x : ℕ) : (switchedWGen α β j x : ℝ) ≤ 18 * x := by
  have h : switchedWGen α β j x ≤ 18 * x := by
    unfold switchedWGen
    calc ∑ m ∈ switchedValues x, switchedAGen α β j x m ≤ ∑ m ∈ switchedValues x, 9 :=
          sum_le_sum fun m _ => switchedA_le_nineGen j x m
      _ = 18 * x := by
          rw [sum_const, smul_eq_mul, switchedValues, Nat.card_Ico]
          omega
  exact_mod_cast h

/-- The size of `W_j`: from a lower bound `c·x/log x ⩽ W_j`, eventually
`c·x/log x ⩽ W_j ⩽ 18x`. -/
theorem switchedW_sizeGen (j : Fin 2)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedWGen α β j x : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c * x / Real.log x ≤ (switchedWGen α β j x : ℝ) ∧ (switchedWGen α β j x : ℝ) ≤ 18 * x := by
  obtain ⟨c, hc, hl⟩ := hlow
  exact ⟨c, hc, hl.mono fun x hx => ⟨hx, switchedWGen_le_eighteen j x⟩⟩

/-- **The switched family satisfies the hypotheses of the linear sieve** at `u = 2.994`,
`C = 2·dimConst + 1`, conditional on `switchedDistributionGen_obligation α β` (Axiom 3),
for `1/10 ⩽ α ⩽ β`, given a lower bound `c·x/log x ⩽ W_j` (`hlow`, for the sizes). -/
theorem linearSieveHyp_switchedGen (hα : 1 / 10 ≤ α) (hαβ : α ≤ β)
    (hSD : switchedDistributionGen_obligation α β) (j : Fin 2)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedWGen α β j x : ℝ)) :
    LinearSieveHyp NSw (seqBGen α β j) P2 deltaSw (fun x => (switchedWGen α β j x : ℝ)) ySw (2994 / 1000)
      cSw := by
  obtain ⟨c, hc, hsize⟩ := switchedW_sizeGen j hlow
  obtain ⟨hpow, htend, hrem⟩ := size_transfer hc (by norm_num : (1 : ℝ) ≤ 18) hsize
  refine ⟨fun x k => ?_, fun x p hp => ?_, fun x p hp => deltaSw_mem (mem_primesBelow.mp hp).1,
    cSw_pos.le, fun x y₁ y₂ h1 h12 => axiom2_sw (P2 x) (fun p hp => (mem_primesBelow.mp hp).1)
      y₁ y₂ h1 h12, (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop,
    htend, ?_, ?_⟩
  · unfold seqBGen; split_ifs <;> positivity
  · obtain ⟨hpp, hpy⟩ := mem_primesBelow.mp hp; exact ⟨hpp, hpy.le⟩
  · filter_upwards [hpow (499 / 1000) (by norm_num)] with x hx
    rw [ySw_rpow_level]; exact hx
  · intro A hA
    have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hSD j (A + 3) (by linarith), correction_eventuallyGen hα A, hrem A hA,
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
    calc ∑ S ∈ Ds, |sieveRemainder (seqBGen α β j x) (NSw x) (switchedWGen α β j x) deltaSw S|
        ≤ ∑ S ∈ Ds, (|(switchedClassGen α β j x (∏ p ∈ S, p) : ℝ) -
              (switchedWCoprimeGen α β j x (∏ p ∈ S, p) : ℝ) / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)| +
            ((switchedWGen α β j x : ℝ) - switchedWCoprimeGen α β j x (∏ p ∈ S, p)) * ∏ p ∈ S, deltaSw p) :=
          sum_le_sum fun S hS => abs_sieveRemainder_leGen j x S (hprime S hS)
      _ = ∑ S ∈ Ds, |(switchedClassGen α β j x (∏ p ∈ S, p) : ℝ) -
              (switchedWCoprimeGen α β j x (∏ p ∈ S, p) : ℝ) / (Nat.totient (2 * ∏ p ∈ S, p) : ℝ)| +
            ∑ S ∈ Ds, ((switchedWGen α β j x : ℝ) - switchedWCoprimeGen α β j x (∏ p ∈ S, p)) *
              ∏ p ∈ S, deltaSw p := sum_add_distrib
      _ ≤ switchedRemSumGen α β j x + x / (2 * Real.log x ^ (A + 2)) :=
          add_le_add (sum_le_switchedRemSumGen j x Ds hprime hsupp)
            ((correction_sum_leGen hαβ j x hx1 Ds (filter_subset _ _)).trans hcorr)
      _ ≤ x / (2 * Real.log x ^ (A + 2)) + x / (2 * Real.log x ^ (A + 2)) := by
          linarith
      _ = x / Real.log x ^ (A + 2) := by field_simp; ring
      _ ≤ _ := hsz


/-- **The switched sums, upper bound**, conditional on `linearSieve_obligation` and
`switchedDistributionGen_obligation α β`, given a lower bound for `W_j` (`hlow`): for `j = 0, 1` and every
`η > 0`, eventually
`T_j(x) ⩽ W_j(x)·V₂(x^{1/6})·(2e^γ F₀(2.994) + η)`, with
`V₂ = ∏_{p < x^{1/6}} (1 − δ(p))` (`δ(2) = 1/2`). The upper linear sieve at `u = 2.994`
(level `x^{0.499}`) on the switched sequence ([MS2017] p. 33). Not a positive count, and
nothing about Sophie Germain primes. -/
theorem switched_upperGen (hLS : linearSieve_obligation) (hα : 1 / 10 ≤ α) (hαβ : α ≤ β)
    (hSD : switchedDistributionGen_obligation α β) (j : Fin 2)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedWGen α β j x : ℝ)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      switchedTGen α β j x ≤ (switchedWGen α β j x : ℝ) * sieveV deltaSw (P2 x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 (2994 / 1000) + η) := by
  intro η hη
  filter_upwards [hLS _ _ _ _ _ _ _ _ (linearSieveHyp_switchedGen hα hαβ hSD j hlow) η hη,
    eventually_ge_atTop 1] with x hx hx1
  exact (switchedT_le_siftedSumGen j x hx1).trans (hx.2 (by norm_num) (by norm_num))


/-- **`V₁(x^{1/6})/V₁(x^α) → 6α`** for `0 < α ⩽ 1/6`, generalising `V1_ratio_tendsto_chen`
(`3/5` at `α = 1/10`; `3/4` at `α = 1/8`). Unconditional. -/
theorem V1_ratio_tendsto_gen (hα0 : 0 < α) (hα6 : α ≤ 1 / 6) :
    Tendsto (fun x : ℕ => V1 (ySw x) / V1 (zChenGen α x)) atTop (nhds (6 * α)) := by
  have h := V1_ratio_tendsto (a := α) (b := 1 / 6) hα0 hα6
  have e : α / (1 / 6) = 6 * α := by ring
  rw [e] at h
  exact h

/-- `V1_ratio_tendsto_gen` at `α = 1/8`: the limit `3/4`. -/
theorem V1_ratio_tendsto_eight :
    Tendsto (fun x : ℕ => V1 (ySw x) / V1 (zChenGen (1 / 8) x)) atTop (nhds (3 / 4)) := by
  have h := V1_ratio_tendsto_gen (α := 1 / 8) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- **The switched sums, normalised, general exponents**, conditional on
`linearSieve_obligation` and `switchedDistributionGen_obligation α β`, for
`1/10 ⩽ α ⩽ β`, `α ⩽ 1/6`, given a lower bound for `W_j` (`hlow`) and a density bound
`W_j ⩽ (D + η)·2x/log x` (`hmass`): for every `η > 0`, eventually
`T_j(x) ⩽ X₁·V₁(x^α)·(2e^γ·6α·F₀(2.994)·D + η)`, with `X₁ = msLogWeightSum`. Brief 75's
normalisation with `V₁(x^{1/6})/V₁(x^α) → 6α` (`V1_ratio_tendsto_gen`) in place of `3/5`.
Not a positive count. -/
theorem switched_upper_normalisedGen (hLS : linearSieve_obligation) (hα : 1 / 10 ≤ α)
    (hαβ : α ≤ β) (hα6 : α ≤ 1 / 6) (hSD : switchedDistributionGen_obligation α β) (j : Fin 2)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedWGen α β j x : ℝ))
    (D : ℝ) (hD0 : 0 ≤ D)
    (hmass : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D + η) * (2 * x / Real.log x)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      switchedTGen α β j x ≤ msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (6 * α * ChenMargin.sieveF0 (2994 / 1000) * D) + η) := by
  intro η hη
  set F := 2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 (2994 / 1000) with hF
  have hF0 : 0 < F := two_exp_sieveF0_pos
  -- the choice of `ε`
  set g : ℝ → ℝ := fun ε => (D + ε) * (1 + ε) * (6 * α + ε) * (F + ε) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hlim : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hgε, hε⟩ := ((hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (g 0) hη))).and
    self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hε
  have hg0 : g 0 = 2 * Real.exp Real.eulerMascheroniConstant *
      (6 * α * ChenMargin.sieveF0 (2994 / 1000) * D) := by rw [hg, hF]; ring
  have hy : Tendsto (fun x : ℕ => ySw x) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hratio := (V1_ratio_tendsto_gen (by linarith) hα6).eventually
    (gt_mem_nhds (lt_add_of_pos_right (6 * α) hε))
  filter_upwards [switched_upperGen hLS hα hαβ hSD j hlow ε hε, hmass ε hε,
    div_log_le_msLogWeightSum hε, hratio, hy.eventually_gt_atTop 2, eventually_ge_atTop 2]
    with x hT hW hX hV hy2 hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hVz : 0 < V1 (zChenGen α x) := V1_pos _
  have hVy : 0 < V1 (ySw x) := V1_pos _
  have hVy' : V1 (ySw x) ≤ (6 * α + ε) * V1 (zChenGen α x) := by
    have : V1 (ySw x) / V1 (zChenGen α x) < 6 * α + ε := hV
    rw [div_lt_iff₀ hVz] at this; exact this.le
  have hX0 : 0 ≤ msLogWeightSum x := by
    unfold msLogWeightSum
    refine sum_nonneg fun n hn => div_nonneg zero_le_one (Real.log_nonneg ?_)
    have := (mem_Ico.mp hn).1; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  rw [sieveV_P2 x hy2] at hT
  calc switchedTGen α β j x ≤ (switchedWGen α β j x : ℝ) * (1 / 2 * V1 (ySw x)) * (F + ε) := hT
    _ ≤ ((D + ε) * (2 * x / Real.log x)) * (1 / 2 * V1 (ySw x)) * (F + ε) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (by positivity)) ?_
        linarith
    _ = (D + ε) * ((x : ℝ) / Real.log x) * V1 (ySw x) * (F + ε) := by ring
    _ ≤ (D + ε) * ((1 + ε) * msLogWeightSum x) * ((6 * α + ε) * V1 (zChenGen α x)) * (F + ε) := by
        have h1 : 0 ≤ D + ε := by linarith
        have h2 : 0 ≤ F + ε := by linarith
        have h3 : 0 ≤ (x : ℝ) / Real.log x := by positivity
        gcongr
    _ = msLogWeightSum x * V1 (zChenGen α x) * g ε := by rw [hg]; ring
    _ ≤ msLogWeightSum x * V1 (zChenGen α x) * (g 0 + η) :=
        mul_le_mul_of_nonneg_left hgε.le (mul_nonneg hX0 hVz.le)
    _ = _ := by rw [hg0]


/-! ### The instance at `(1/8, 3/10)` -/

/-- **The box lower bound**: if one box `[x^a, x^{a'}) × [x^b, x^{b'})`, `b' + a' ⩽ 7/10`, lies
in the triples of `T_j` with any `p₃` of the fibre, then `W_j ⩾ c·x/log x` eventually, for some
`c > 0`. -/
theorem switchedWGen_ge_of_box (hSW : siegelWalfisz_obligation) (α β : ℝ) (j : Fin 2) (a b : ℕ → ℝ)
    (ha0 : 0 < a 0) (ha : a 0 < a 1) (hb0 : 0 < b 0) (hb : b 0 < b 1) (hab : a 1 + b 1 ≤ 7 / 10)
    (hmem : ∀ᶠ x : ℕ in atTop, ∀ p₁ ∈ piece a x 0, ∀ p₂ ∈ piece b x 0,
      ∀ p₃ ∈ fiberPrimes x (p₁ * p₂), (p₁, p₂, p₃) ∈ switchedTriplesGen α β j x (p₁ * p₂ * p₃)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedWGen α β j x : ℝ) := by
  set La := Real.log (a 1 / a 0) with hLa
  set Lb := Real.log (b 1 / b 0) with hLb
  have hLa0 : 0 < La := Real.log_pos (by rw [one_lt_div ha0]; exact ha)
  have hLb0 : 0 < Lb := Real.log_pos (by rw [one_lt_div hb0]; exact hb)
  refine ⟨La * Lb / 32, by positivity, ?_⟩
  filter_upwards [hmem, fiberCount_ge hSW, sum_piece_ge a 0 ha0 ha.le (half_pos hLa0),
    sum_piece_ge b 0 hb0 hb.le (half_pos hLb0), eventually_ge_atTop 2] with x hm hfib hsa hsb hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  -- the box triples
  set Bx := (piece a x 0 ×ˢ piece b x 0).biUnion
    (fun pr => (fiberPrimes x (pr.1 * pr.2)).image fun p₃ => (pr.1, pr.2, p₃)) with hBx
  have hsub : Bx ⊆ tripleSetGen α β j x := by
    intro t ht
    simp only [hBx, Finset.mem_biUnion, Finset.mem_product, Finset.mem_image] at ht
    obtain ⟨⟨p₁, p₂⟩, ⟨h1, h2⟩, p₃, h3, rfl⟩ := ht
    have htm := hm p₁ h1 p₂ h2 p₃ h3
    refine Finset.mem_biUnion.mpr ⟨p₁ * p₂ * p₃, ?_, htm⟩
    have hq : 0 < p₁ * p₂ := Nat.mul_pos (mem_primesRange.mp h1).1.pos (mem_primesRange.mp h2).1.pos
    obtain ⟨⟨hl, hu⟩, -⟩ := Finset.mem_filter.mp h3 |>.imp_left Finset.mem_Ioc.mp
    rw [switchedValues, Finset.mem_Ico]
    rw [Nat.div_lt_iff_lt_mul hq] at hl
    rw [Nat.le_div_iff_mul_le hq] at hu
    constructor <;> nlinarith
  have hcardB : (Bx.card : ℝ) = ∑ p₁ ∈ piece a x 0, ∑ p₂ ∈ piece b x 0,
      ((fiberPrimes x (p₁ * p₂)).card : ℝ) := by
    rw [hBx, Finset.card_biUnion]
    · push_cast
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.card_image_of_injective _ (fun u v h => by simpa using h)]
    · intro pr _ pr' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht ht'
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp ht'
      apply hne
      simp only [Prod.mk.injEq] at hv
      exact Prod.ext hv.1.symm hv.2.1.symm
  -- each fibre
  have hfib' : ∀ p₁ ∈ piece a x 0, ∀ p₂ ∈ piece b x 0,
      (x : ℝ) / (2 * Real.log x) * ((1 / (p₁ : ℝ)) * (1 / p₂)) ≤
        ((fiberPrimes x (p₁ * p₂)).card : ℝ) := by
    intro p₁ h1 p₂ h2
    obtain ⟨hp1, -, hp1b⟩ := mem_primesRange.mp h1
    obtain ⟨hp2, -, hp2b⟩ := mem_primesRange.mp h2
    have hq : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
    have hqlt : ((p₁ * p₂ : ℕ) : ℝ) < (x : ℝ) ^ (a 1 + b 1) := by
      push_cast; rw [Real.rpow_add hx0]
      exact mul_lt_mul'' hp1b hp2b (by positivity) (by positivity)
    have hqx : ((p₁ * p₂ : ℕ) : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 10) :=
      hqlt.le.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hab)
    refine le_trans (le_of_eq ?_) (hfib (p₁ * p₂) hq hqx)
    push_cast
    have : (0 : ℝ) < p₁ := by exact_mod_cast hp1.pos
    have : (0 : ℝ) < p₂ := by exact_mod_cast hp2.pos
    field_simp
  have hsum : (x : ℝ) / (2 * Real.log x) * ((La / 4) * (Lb / 4)) ≤ (switchedWGen α β j x : ℝ) := by
    rw [switchedWGen_eq_card]
    refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub))
    rw [hcardB]
    have hA : La / 4 ≤ ∑ p₁ ∈ piece a x 0, (1 : ℝ) / p₁ := by linarith [hsa]
    have hB : Lb / 4 ≤ ∑ p₂ ∈ piece b x 0, (1 : ℝ) / p₂ := by linarith [hsb]
    calc (x : ℝ) / (2 * Real.log x) * ((La / 4) * (Lb / 4))
        ≤ (x : ℝ) / (2 * Real.log x) * ((∑ p₁ ∈ piece a x 0, (1 : ℝ) / p₁) *
            ∑ p₂ ∈ piece b x 0, (1 : ℝ) / p₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hA hB (by positivity) (by linarith))
            (by positivity)
      _ = ∑ p₁ ∈ piece a x 0, ∑ p₂ ∈ piece b x 0,
            (x : ℝ) / (2 * Real.log x) * ((1 / (p₁ : ℝ)) * (1 / p₂)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun p₁ h1 => Finset.sum_le_sum fun p₂ h2 => hfib' p₁ h1 p₂ h2
  refine le_trans (le_of_eq ?_) hsum
  field_simp
  ring

/-- The real-threshold reading of `T₁`'s triples at `(α, β)`. -/
theorem mem_switchedTriplesGen_zero_real {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriplesGen α β 0 x m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      (x : ℝ) ^ α ≤ p₁ ∧ (p₁ : ℝ) < (x : ℝ) ^ β ∧
      (x : ℝ) ^ β ≤ p₂ ∧ ((p₂ : ℝ) ^ 2 * p₁ ≤ 4 * x + 3) ∧ (x : ℝ) ^ α ≤ p₃ := by
  rw [mem_switchedTriplesGen_zero, le_zGen_iff, lt_yGen_iff, le_yGen_iff, le_zGen_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast h8
    push_cast [NS] at this
    linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hp1 := h1.pos
    have hp2 := h2.pos
    have hp3 := h3.pos
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, ?_, ?_, ?_⟩
    · have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by push_cast [NS]; linarith
      exact_mod_cast this
    · rw [← h4, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp2 hp3)
    · rw [← h4]; exact (Nat.le_mul_of_pos_left _ hp1).trans (Nat.le_mul_of_pos_right _ hp3)
    · rw [← h4]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2)

/-- The real-threshold reading of `T₂`'s triples at `(α, β)`. -/
theorem mem_switchedTriplesGen_one_real {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriplesGen α β 1 x m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      (x : ℝ) ^ β ≤ p₁ ∧ p₁ ≤ p₂ ∧ ((p₂ : ℝ) ^ 2 * p₁ ≤ 4 * x + 3) ∧ (x : ℝ) ^ α ≤ p₃ := by
  rw [mem_switchedTriplesGen_one, le_yGen_iff, le_zGen_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast h7
    push_cast [NS] at this
    linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hp1 := h1.pos
    have hp2 := h2.pos
    have hp3 := h3.pos
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, ?_, ?_, ?_⟩
    · have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by push_cast [NS]; linarith
      exact_mod_cast this
    · rw [← h4, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp2 hp3)
    · rw [← h4]; exact (Nat.le_mul_of_pos_left _ hp1).trans (Nat.le_mul_of_pos_right _ hp3)
    · rw [← h4]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2)

/-- Brief 75's `T₁` box `[x^{1/5}, x^{1/4}) × [x^{17/50}, x^{9/25})` lies in `T₁` at
`(1/8, 3/10)`. -/
theorem box8_mem_zero : ∀ᶠ x : ℕ in atTop, ∀ p₁ ∈ piece box0a x 0, ∀ p₂ ∈ piece box0b x 0,
    ∀ p₃ ∈ fiberPrimes x (p₁ * p₂),
      (p₁, p₂, p₃) ∈ switchedTriplesGen (1 / 8) (3 / 10) 0 x (p₁ * p₂ * p₃) := by
  filter_upwards [eventually_ge_atTop 1] with x hx p₁ h1 p₂ h2 p₃ h3
  obtain ⟨hp1, hl1, hu1⟩ := mem_primesRange.mp h1
  obtain ⟨hp2, hl2, hu2⟩ := mem_primesRange.mp h2
  simp only [box0a, box0b, ite_true] at hl1 hu1 hl2 hu2
  have hq : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
  have hqs := prod_le_rpow_of_piece hx h1 h2
  simp only [box0a, box0b, one_ne_zero, ite_false] at hqs
  have hp3 := rpow_le_of_mem_fiber hx hq h3 hqs
  rw [mem_switchedTriplesGen_zero_real]
  refine ⟨hp1, hp2, (Finset.mem_filter.mp h3).2, rfl,
    (rpow_le_of_le_exp hx (by norm_num)).trans hl1,
    hu1.trans_le (rpow_le_of_le_exp hx (by norm_num)),
    (rpow_le_of_le_exp hx (by norm_num)).trans hl2, ?_,
    (rpow_le_of_le_exp hx (by norm_num)).trans hp3⟩
  exact (sq_mul_lt_rpow hx hu1 hu2).le.trans (rpow_le_four_mul_add_three hx (by norm_num))

/-- Brief 75's `T₂` box `[x^{1995/6000}, x^{1996/6000}) × [x^{1997/6000}, x^{2002/6000})`
lies in `T₂` at `(1/8, 3/10)`. -/
theorem box8_mem_one : ∀ᶠ x : ℕ in atTop, ∀ p₁ ∈ piece box1a x 0, ∀ p₂ ∈ piece box1b x 0,
    ∀ p₃ ∈ fiberPrimes x (p₁ * p₂),
      (p₁, p₂, p₃) ∈ switchedTriplesGen (1 / 8) (3 / 10) 1 x (p₁ * p₂ * p₃) := by
  filter_upwards [eventually_ge_atTop 1] with x hx p₁ h1 p₂ h2 p₃ h3
  obtain ⟨hp1, hl1, hu1⟩ := mem_primesRange.mp h1
  obtain ⟨hp2, hl2, hu2⟩ := mem_primesRange.mp h2
  simp only [box1a, box1b, ite_true] at hl1 hu1 hl2 hu2
  have hq : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
  have hqs := prod_le_rpow_of_piece hx h1 h2
  simp only [box1a, box1b, one_ne_zero, ite_false] at hqs
  have hp3 := rpow_le_of_mem_fiber hx hq h3 hqs
  have h12 : (p₁ : ℝ) ≤ p₂ := hu1.le.trans ((rpow_le_of_le_exp hx (by norm_num)).trans hl2)
  rw [mem_switchedTriplesGen_one_real]
  refine ⟨hp1, hp2, (Finset.mem_filter.mp h3).2, rfl,
    (rpow_le_of_le_exp hx (by norm_num)).trans hl1, by exact_mod_cast h12, ?_,
    (rpow_le_of_le_exp hx (by norm_num)).trans hp3⟩
  exact (sq_mul_lt_rpow hx hu1 hu2).le.trans (rpow_le_four_mul_add_three hx (by norm_num))

/-- **The lower bound at `(1/8, 3/10)`**: `W_j ⩾ c·x/log x` (both `j`), conditional on
`siegelWalfisz_obligation`; Brief 75's boxes, which lie in both regions. -/
theorem switchedW8_ge (hSW : siegelWalfisz_obligation) (j : Fin 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c * x / Real.log x ≤ (switchedWGen (1 / 8) (3 / 10) j x : ℝ) := by
  fin_cases j
  · exact switchedWGen_ge_of_box hSW (1 / 8) (3 / 10) 0 box0a box0b (by norm_num [box0a])
      (by norm_num [box0a]) (by norm_num [box0b]) (by norm_num [box0b])
      (by norm_num [box0a, box0b]) box8_mem_zero
  · exact switchedWGen_ge_of_box hSW (1 / 8) (3 / 10) 1 box1a box1b (by norm_num [box1a])
      (by norm_num [box1a]) (by norm_num [box1b]) (by norm_num [box1b])
      (by norm_num [box1a, box1b]) box8_mem_one

/-- **The switched sums at `(1/8, 3/10)`**, conditional on `linearSieve_obligation` and
`siegelWalfisz_obligation` (the switched distribution from WS3, the masses from WS2):
eventually `T_j(x) ⩽ X₁·V₁(x^{1/8})·(2e^γ·(3/4)·F₀(2.994)·D_j⁸ + η)`. Not a positive count. -/
theorem switched_upper8 (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (j : Fin 2) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      switchedTGen (1 / 8) (3 / 10) j x ≤ msLogWeightSum x * V1 (zChenGen (1 / 8) x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (6 * (1 / 8) * ChenMargin.sieveF0 (2994 / 1000) * switchedDensity8 j) + η) :=
  switched_upper_normalisedGen hLS (by norm_num) (by norm_num) (by norm_num)
    (switchedDistribution8_of_siegelWalfisz hSW) j (switchedW8_ge hSW j) (switchedDensity8 j)
    (by unfold switchedDensity8; split_ifs <;> norm_num) (fun η hη => switchedMass8_le hSW j hη)

/-- `switched_upper8` with both obligations discharged. Unconditional. -/
theorem switched_upper8_proved (j : Fin 2) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      switchedTGen (1 / 8) (3 / 10) j x ≤ msLogWeightSum x * V1 (zChenGen (1 / 8) x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (6 * (1 / 8) * ChenMargin.sieveF0 (2994 / 1000) * switchedDensity8 j) + η) :=
  switched_upper8 linearSieve_proved siegelWalfisz_proved j

/-- **The switched part at `(1/8, 3/10)` in the units of `chenMainSmall8_combined`**:
eventually
`½T₀ + T₁ ⩽ X₁·V₁(x^{1/8})·2e^γ·(6·(1/8)·F₀(6·0.499)·(½D₀⁸ + D₁⁸) + η)`.
Conditional on `linearSieve_obligation` and `siegelWalfisz_obligation`. With
`chenMarginD8_ge` (WS2) the bracket of `chenMainSmall8_combined` exceeds twice this
switched coefficient by `1/100`; assembling the count is Brief 100's work. Not a positive
count. -/
theorem switchedSum8_upper (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      1 / 2 * switchedTGen (1 / 8) (3 / 10) 0 x + switchedTGen (1 / 8) (3 / 10) 1 x ≤
        msLogWeightSum x * V1 (zChenGen (1 / 8) x) *
          (2 * Real.exp Real.eulerMascheroniConstant) *
          (6 * (1 / 8) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
            (1 / 2 * switchedDensity8 0 + switchedDensity8 1) + η) := by
  intro η hη
  have hE : 1 ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  filter_upwards [switched_upper8 hLS hSW 0 η hη, switched_upper8 hLS hSW 1 η hη,
    eventually_ge_atTop 2] with x h0 h1 hx2
  have hX0 : 0 ≤ msLogWeightSum x := by
    unfold msLogWeightSum
    refine sum_nonneg fun n hn => div_nonneg zero_le_one (Real.log_nonneg ?_)
    have := (mem_Ico.mp hn).1; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hXV : 0 ≤ msLogWeightSum x * V1 (zChenGen (1 / 8) x) := mul_nonneg hX0 (V1_pos _).le
  rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
  set XV := msLogWeightSum x * V1 (zChenGen (1 / 8) x)
  set E := Real.exp Real.eulerMascheroniConstant
  set c := 6 * (1 / 8 : ℝ) * ChenMargin.sieveF0 (2994 / 1000)
  have key : XV * (3 / 2 * η) ≤ XV * (2 * E * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hXV
  nlinarith [key]

/-- `switchedSum8_upper` with both obligations discharged. Unconditional. -/
theorem switchedSum8_upper_proved :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      1 / 2 * switchedTGen (1 / 8) (3 / 10) 0 x + switchedTGen (1 / 8) (3 / 10) 1 x ≤
        msLogWeightSum x * V1 (zChenGen (1 / 8) x) *
          (2 * Real.exp Real.eulerMascheroniConstant) *
          (6 * (1 / 8) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
            (1 / 2 * switchedDensity8 0 + switchedDensity8 1) + η) :=
  switchedSum8_upper linearSieve_proved siegelWalfisz_proved

end PsiQ2.SwitchedSieveGen
