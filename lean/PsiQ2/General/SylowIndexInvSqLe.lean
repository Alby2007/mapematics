import PsiQ2.General.SylowIndexSharp

/-!
# Cyclic subgroups of small index from `1/q² ≤ ψ′(G)` (GT Brief 16, S2 and S3)

The averaging step with a non-strict hypothesis.  The strictness that the
conclusions need comes from `n² < Π ψ(n)` for `n > 1`, where `Π` is the product
of `(p + 1)/p` over the primes dividing `n`.  Unconditional.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- The strict form of `sq_le_prod_succ_div_mul_psiC`. -/
theorem sq_lt_prod_succ_div_mul_psiC {n : ℕ} (hn : 1 < n) :
    (n : ℚ) ^ 2 < (∏ p ∈ n.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) * psiC n := by
  have hn0 : n ≠ 0 := by omega
  have hfactor : (psiC n : ℚ) =
      ∏ p ∈ n.primeFactors, (psiC (p ^ n.factorization p) : ℚ) := by
    exact_mod_cast psiC_eq_prod_primeFactors hn0
  have hsq : (n : ℚ) ^ 2 =
      ∏ p ∈ n.primeFactors, (p : ℚ) ^ (2 * n.factorization p) := by
    have h : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn0
    rw [h, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hsq, hfactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_lt_prod_of_nonempty₀ (fun p hp => ?_) (fun p hp => ?_)
    (Nat.nonempty_primeFactors.mpr hn)
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hpp.pos
    positivity
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hpp.pos
    have hformula : ((p : ℚ) + 1) * (psiC (p ^ n.factorization p) : ℚ) =
        (p : ℚ) ^ (2 * n.factorization p + 1) + 1 := by
      exact_mod_cast psiC_prime_pow hpp (n.factorization p)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hpQ, hformula, ← pow_succ]
    exact lt_add_one _

/-- The averaging step: some cyclic subgroup has index below `q² Π`. -/
theorem exists_zpowers_index_lt_sq_mul_prod {q : ℕ} (hq : 0 < q)
    {G : Type u} [Group G] [Fintype G] (hn : 1 < Fintype.card G)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) :
    ∃ x : G, ((Subgroup.zpowers x).index : ℚ) <
      (q : ℚ) ^ 2 * ∏ p ∈ (Fintype.card G).primeFactors, ((p : ℚ) + 1) / (p : ℚ) := by
  classical
  let n : ℕ := Fintype.card G
  let Pr : ℚ := ∏ p ∈ n.primeFactors, ((p : ℚ) + 1) / (p : ℚ)
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  have hq2 : (0 : ℚ) < (q : ℚ) ^ 2 := by positivity
  obtain ⟨x, -, hxmax⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (fun g => orderOf g) Finset.univ_nonempty
  refine ⟨x, ?_⟩
  have hpsi : psi G ≤ n * orderOf x := by
    dsimp [psi]
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset G) (fun g => orderOf g)
      (orderOf x) (fun g hg => hxmax g hg)
    simpa [n] using h
  have hcard : orderOf x * (Subgroup.zpowers x).index = n := by
    have hnat := Subgroup.card_mul_index (Subgroup.zpowers x)
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card] at hnat
    exact hnat
  have hpsiC : (0 : ℚ) < psiC n := by exact_mod_cast psiC_pos hn0
  have hbig : (psiC n : ℚ) ≤ (q : ℚ) ^ 2 * ((n : ℚ) * orderOf x) := by
    have h : 1 / (q : ℚ) ^ 2 * psiC n ≤ psi G := (le_div_iff₀ hpsiC).mp hge
    have h' : (psi G : ℚ) ≤ (n : ℚ) * orderOf x := by exact_mod_cast hpsi
    have h'' := h.trans h'
    rwa [one_div, inv_mul_le_iff₀ hq2] at h''
  set i : ℕ := (Subgroup.zpowers x).index with hi
  have hPr : 0 ≤ Pr := Finset.prod_nonneg fun p _ => by positivity
  have hno : (0 : ℚ) < (n : ℚ) * orderOf x := by
    have h1 : 0 < orderOf x := orderOf_pos x
    have h2 : 0 < n := Nat.pos_of_ne_zero hn0
    positivity
  have hnio : (i : ℚ) * ((n : ℚ) * orderOf x) = (n : ℚ) ^ 2 := by
    have h : (orderOf x : ℚ) * i = n := by exact_mod_cast hcard
    rw [← h]
    ring
  have hchain : (i : ℚ) * ((n : ℚ) * orderOf x) <
      ((q : ℚ) ^ 2 * Pr) * ((n : ℚ) * orderOf x) := by
    calc (i : ℚ) * ((n : ℚ) * orderOf x) = (n : ℚ) ^ 2 := hnio
      _ < Pr * psiC n := sq_lt_prod_succ_div_mul_psiC hn
      _ ≤ Pr * ((q : ℚ) ^ 2 * ((n : ℚ) * orderOf x)) := mul_le_mul_of_nonneg_left hbig hPr
      _ = ((q : ℚ) ^ 2 * Pr) * ((n : ℚ) * orderOf x) := by ring
  exact lt_of_mul_lt_mul_right hchain hno.le

/-- **S2.**  `ψ′(G) ≥ 1/q²` forces a cyclic subgroup of index below `qr`. -/
theorem exists_zpowers_index_lt_q_mul_of_inv_sq_le {q r : ℕ} (hq : q.Prime)
    {G : Type u} [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : (Fintype.card G).minFac = q)
    (hmax : (Fintype.card G).maxPrimeFac = r)
    (hqr : q < r) (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < q * r := by
  have hn0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hodd' : ∀ p, p ∣ Fintype.card G → Odd p := by
    intro p hp
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun h2 => hodd (h2.trans hp)
  have hqn : q ∣ Fintype.card G := hmin ▸ Nat.minFac_dvd _
  have hrn : r ∣ Fintype.card G := hmax ▸ Nat.maxPrimeFac_dvd
  have hn1 : 1 < Fintype.card G :=
    lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn)
  have hS : ∀ p ∈ (Fintype.card G).primeFactors, Odd p ∧ q ≤ p ∧ p ≤ r := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ Fintype.card G := Nat.dvd_of_mem_primeFactors hp
    exact ⟨hodd' p hpn, hmin ▸ Nat.minFac_le_of_dvd hpp.two_le hpn,
      hmax ▸ Nat.le_maxPrimeFac hn0 hpp hpn⟩
  have hPr := prod_succ_div_le_div hq.one_lt (hodd' q hqn) (hodd' r hrn) hqr hS
  obtain ⟨x, hx⟩ := exists_zpowers_index_lt_sq_mul_prod hq.pos hn1 hge
  refine ⟨x, ?_⟩
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have h : ((Subgroup.zpowers x).index : ℚ) < (q : ℚ) * r := by
    refine lt_of_lt_of_le hx ?_
    calc (q : ℚ) ^ 2 * _ ≤ (q : ℚ) ^ 2 * ((r : ℚ) / q) :=
          mul_le_mul_of_nonneg_left hPr (by positivity)
      _ = (q : ℚ) * r := by field_simp
  exact_mod_cast h

/-- **S3.**  A finite `q`-group with `ψ′(G) ≥ 1/q²` has a cyclic subgroup of
index at most `q²`. -/
theorem exists_zpowers_index_le_sq_of_isPGroup {q : ℕ} (hq : q.Prime)
    {G : Type u} [Group G] [Fintype G] (hG : IsPGroup q G)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index ≤ q ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  have hm' : Fintype.card G = q ^ m := by rw [← Nat.card_eq_fintype_card, hm]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · refine ⟨1, ?_⟩
    have hdvd := (Subgroup.zpowers (1 : G)).index_dvd_card
    rw [hm, pow_zero, Nat.dvd_one] at hdvd
    rw [hdvd]
    exact Nat.one_le_pow _ _ hq.pos
  · have hn1 : 1 < Fintype.card G := by
      rw [hm']
      exact Nat.one_lt_pow hmpos.ne' hq.one_lt
    obtain ⟨x, hx⟩ := exists_zpowers_index_lt_sq_mul_prod hq.pos hn1 hge
    refine ⟨x, ?_⟩
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hq.pos
    rw [hm', Nat.primeFactors_prime_pow hmpos.ne' hq, Finset.prod_singleton] at hx
    have hlt : (Subgroup.zpowers x).index < q ^ 2 + q := by
      have h : ((Subgroup.zpowers x).index : ℚ) < (q : ℚ) ^ 2 + q := by
        refine lt_of_lt_of_eq hx ?_
        field_simp
      exact_mod_cast h
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hq).mp (hm ▸ (Subgroup.zpowers x).index_dvd_card)
    rw [hj] at hlt ⊢
    refine Nat.pow_le_pow_right hq.pos ?_
    by_contra hj3
    have h3 : q ^ 3 ≤ q ^ j := Nat.pow_le_pow_right hq.pos (by omega)
    have h2 : q ^ 2 + q ≤ q ^ 3 := by nlinarith [hq.two_le, sq_nonneg q]
    omega

end PsiQ2
