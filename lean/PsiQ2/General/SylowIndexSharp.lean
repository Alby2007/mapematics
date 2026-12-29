import PsiQ2.General.ElementOrderSums
import PsiQ2.General.CyclicArithmetic
import Mathlib.Tactic

/-!
# A cyclic subgroup of index below `qr` from `z₀(q) < c` (GT Brief 14, M6)

In an odd-order group with smallest prime divisor `q` and largest prime divisor
`r > q`, a ratio `ψ′(G) ≥ c` with `c > z₀(q) = ψ(q)/ψ(q²)` forces a cyclic
subgroup of index below `qr`.  Unconditional: the only numerical input is
`z₀(q) < c`.  The estimate keeps the product `∏ (p+1)/p` over all prime
divisors of `|G|` and telescopes it over the odd integers in `[q, r]`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- The cyclic ratio `ψ(q)/ψ(q²)` of the two smallest powers of `q`. -/
def z0 (q : ℕ) : ℚ := (psiC q : ℚ) / psiC (q ^ 2)

/-- `1/z₀(q) < q²`. -/
lemma one_lt_z0_mul_sq {q : ℕ} (hq : q.Prime) : 1 < z0 q * (q : ℚ) ^ 2 := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have h1 : ((q : ℚ) + 1) * psiC q = (q : ℚ) ^ 3 + 1 := by
    have h : (q + 1) * psiC q = q ^ 3 + 1 := by simpa using psiC_prime_pow hq 1
    exact_mod_cast h
  have h2 : ((q : ℚ) + 1) * psiC (q ^ 2) = (q : ℚ) ^ 5 + 1 := by
    have h : (q + 1) * psiC (q ^ 2) = q ^ 5 + 1 := by simpa using psiC_prime_pow hq 2
    exact_mod_cast h
  have hpos : (0 : ℚ) < psiC (q ^ 2) := by
    exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
  have hlt : (psiC (q ^ 2) : ℚ) < psiC q * (q : ℚ) ^ 2 := by
    refine lt_of_mul_lt_mul_left (a := (q : ℚ) + 1) ?_ (by positivity)
    have h3 : ((q : ℚ) + 1) * (psiC q * (q : ℚ) ^ 2) = ((q : ℚ) ^ 3 + 1) * (q : ℚ) ^ 2 := by
      rw [← h1]
      ring
    rw [h2, h3]
    have hq21 : (1 : ℚ) < (q : ℚ) ^ 2 := one_lt_pow₀ hq1 two_ne_zero
    nlinarith
  rw [z0, div_mul_eq_mul_div, one_lt_div hpos]
  exact hlt

lemma z0_pos {q : ℕ} (hq : q.Prime) : 0 < z0 q :=
  div_pos (by exact_mod_cast psiC_pos hq.ne_zero)
    (by exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne')

/-- The product of `(k+1)/k` over the odd integers `k = q, q+2, …, q+2m`,
squared, is at most `(q+2m+1)/(q-1)`. -/
lemma sq_prod_odd_succ_div_le {q : ℕ} (hq : 1 < q) (m : ℕ) :
    (∏ i ∈ Finset.range (m + 1), (((q + 2 * i : ℕ) : ℚ) + 1) / ((q + 2 * i : ℕ) : ℚ)) ^ 2 ≤
      (((q + 2 * m : ℕ) : ℚ) + 1) / ((q : ℚ) - 1) := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hq
  have hd : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hqpos : (0 : ℚ) < q := by linarith
  induction m with
  | zero =>
    rw [zero_add, Finset.prod_range_one, mul_zero, add_zero, div_pow,
      div_le_div_iff₀ (by positivity) hd]
    have h : (0 : ℚ) ≤ (q : ℚ) + 1 := by positivity
    have hstep : ((q : ℚ) + 1) * ((q : ℚ) - 1) ≤ (q : ℚ) ^ 2 := by
      nlinarith
    calc ((q : ℚ) + 1) ^ 2 * ((q : ℚ) - 1)
        = ((q : ℚ) + 1) * (((q : ℚ) + 1) * ((q : ℚ) - 1)) := by ring
      _ ≤ ((q : ℚ) + 1) * (q : ℚ) ^ 2 := mul_le_mul_of_nonneg_left hstep h
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_pow]
    set k : ℚ := ((q + 2 * (m + 1) : ℕ) : ℚ) with hk
    have hprev : ((q + 2 * m : ℕ) : ℚ) + 1 = k - 1 := by
      rw [hk]
      push_cast
      ring
    rw [hprev] at ih
    have hkpos : 0 < k := by
      rw [hk]
      exact_mod_cast (show 0 < q + 2 * (m + 1) by omega)
    refine (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans ?_
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (mul_pos hd (pow_pos hkpos 2)) hd]
    have h : (0 : ℚ) ≤ (k + 1) * ((q : ℚ) - 1) := mul_nonneg (by linarith) hd.le
    have hstep : (k - 1) * (k + 1) ≤ k ^ 2 := by
      nlinarith
    calc (k - 1) * (k + 1) ^ 2 * ((q : ℚ) - 1)
        = ((k - 1) * (k + 1)) * ((k + 1) * ((q : ℚ) - 1)) := by ring
      _ ≤ k ^ 2 * ((k + 1) * ((q : ℚ) - 1)) := mul_le_mul_of_nonneg_right hstep h
      _ = (k + 1) * (((q : ℚ) - 1) * k ^ 2) := by ring

/-- For a finite set of odd integers in `[q, r]`, with `q` and `r` odd and
`r ≥ q+2`, the product of `(p+1)/p` is at most `r/q`. -/
lemma prod_succ_div_le_div {q r : ℕ} (hq : 1 < q) (hqodd : Odd q) (hrodd : Odd r)
    (hqr : q < r) {S : Finset ℕ}
    (hS : ∀ p ∈ S, Odd p ∧ q ≤ p ∧ p ≤ r) :
    (∏ p ∈ S, ((p : ℚ) + 1) / (p : ℚ)) ≤ (r : ℚ) / q := by
  obtain ⟨a, ha⟩ := hqodd
  obtain ⟨b, hb⟩ := hrodd
  obtain ⟨m, hm⟩ : ∃ m, r = q + 2 * m := ⟨b - a, by omega⟩
  have hsub : S ⊆ (Finset.range (m + 1)).image (fun i => q + 2 * i) := by
    intro p hp
    obtain ⟨⟨c, hc⟩, hqp, hpr⟩ := hS p hp
    rw [Finset.mem_image]
    exact ⟨c - a, Finset.mem_range.mpr (by omega), by omega⟩
  have hone : ∀ k : ℕ, 0 < k → (1 : ℚ) ≤ ((k : ℚ) + 1) / (k : ℚ) := by
    intro k hk
    rw [one_le_div (by exact_mod_cast hk)]
    exact le_add_of_nonneg_right zero_le_one
  have hle : (∏ p ∈ S, ((p : ℚ) + 1) / (p : ℚ)) ≤
      ∏ i ∈ Finset.range (m + 1), (((q + 2 * i : ℕ) : ℚ) + 1) / ((q + 2 * i : ℕ) : ℚ) := by
    have himage : (∏ p ∈ (Finset.range (m + 1)).image (fun i => q + 2 * i),
          ((p : ℚ) + 1) / (p : ℚ)) =
        ∏ i ∈ Finset.range (m + 1), (((q + 2 * i : ℕ) : ℚ) + 1) / ((q + 2 * i : ℕ) : ℚ) :=
      Finset.prod_image (fun i _ j _ h => by omega)
    rw [← himage, ← Finset.prod_sdiff hsub]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun p _ => by positivity) ?_
    refine Finset.one_le_prod₀ fun p hp => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1
    exact hone _ (by omega)
  refine hle.trans ?_
  have hqQ : (1 : ℚ) < q := by exact_mod_cast hq
  have hqpos : (0 : ℚ) < q := by linarith
  have hm1 : 1 ≤ m := by omega
  rcases eq_or_lt_of_le hm1 with h1 | h2
  · -- `r = q + 2`
    subst h1
    have hr : (r : ℚ) = q + 2 := by exact_mod_cast hm
    rw [Finset.prod_range_succ, Finset.prod_range_one, hr]
    push_cast
    simp only [mul_zero, add_zero, mul_one]
    rw [div_mul_div_comm,
      div_le_div_iff₀ (mul_pos hqpos (by linarith)) hqpos]
    have h : (0 : ℚ) ≤ (q : ℚ) * ((q : ℚ) + 2) := by positivity
    have hstep : ((q : ℚ) + 1) * ((q : ℚ) + 2 + 1) ≤ ((q : ℚ) + 2) ^ 2 := by
      nlinarith
    calc ((q : ℚ) + 1) * ((q : ℚ) + 2 + 1) * q
        ≤ ((q : ℚ) + 2) ^ 2 * q := mul_le_mul_of_nonneg_right hstep hqpos.le
      _ = ((q : ℚ) + 2) * (q * ((q : ℚ) + 2)) := by ring
  · -- `r ≥ q + 4`
    have hrge : q + 4 ≤ r := by omega
    obtain ⟨w, hw⟩ : ∃ w, r = q + 4 + w := ⟨r - (q + 4), by omega⟩
    have hsq := sq_prod_odd_succ_div_le hq m
    rw [← hm] at hsq
    have hd : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
    have hkey : ((r : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((r : ℚ) / q) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hd (pow_pos hqpos 2)]
      have hrQ : (r : ℚ) = q + 4 + w := by exact_mod_cast hw
      have hw0 : (0 : ℚ) ≤ w := Nat.cast_nonneg w
      have hid : (r : ℚ) ^ 2 * ((q : ℚ) - 1) - ((r : ℚ) + 1) * (q : ℚ) ^ 2 =
          ((q : ℚ) - 1) * (w : ℚ) ^ 2 + ((q : ℚ) ^ 2 + 6 * q - 8) * w +
            (2 * (q : ℚ) ^ 2 + 8 * q - 16) := by
        rw [hrQ]
        ring
      have hq9 : (9 : ℚ) ≤ (q : ℚ) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 3) hq3 2
        norm_num at this
        exact this
      have h1 : 0 ≤ ((q : ℚ) - 1) * (w : ℚ) ^ 2 := mul_nonneg hd.le (sq_nonneg _)
      have h2 : 0 ≤ ((q : ℚ) ^ 2 + 6 * q - 8) * w := mul_nonneg (by linarith) hw0
      have h3 : 0 ≤ 2 * (q : ℚ) ^ 2 + 8 * q - 16 := by linarith
      linarith
    exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun i _ => by positivity)
      (by positivity) two_ne_zero).mp (hsq.trans hkey)

/-- `ψ(n) ≥ n² ∏_{p ∣ n} p/(p+1)`, written without division by the product. -/
lemma sq_le_prod_succ_div_mul_psiC {n : ℕ} (hn : n ≠ 0) :
    (n : ℚ) ^ 2 ≤ (∏ p ∈ n.primeFactors, ((p : ℚ) + 1) / (p : ℚ)) * psiC n := by
  have hfactor : (psiC n : ℚ) =
      ∏ p ∈ n.primeFactors, (psiC (p ^ n.factorization p) : ℚ) := by
    exact_mod_cast psiC_eq_prod_primeFactors hn
  have hsq : (n : ℚ) ^ 2 =
      ∏ p ∈ n.primeFactors, (p : ℚ) ^ (2 * n.factorization p) := by
    have h : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    rw [h, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hsq, hfactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hpp.pos
  have h := psiC_prime_pow_lower_ratio hpp (n.factorization p)
  have hmul := mul_le_mul_of_nonneg_left h
    (show (0 : ℚ) ≤ ((p : ℚ) + 1) / p by positivity)
  refine le_trans (le_of_eq ?_) hmul
  field_simp

/-- **M6.**  `ψ′(G) ≥ c > z₀(q)` forces a cyclic subgroup of index below `qr`. -/
theorem exists_zpowers_index_lt_q_mul_of_z0 {q r : ℕ} {c : ℚ} (hq : q.Prime)
    {G : Type u} [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : (Fintype.card G).minFac = q)
    (hmax : (Fintype.card G).maxPrimeFac = r)
    (hqr : q < r) (hz : z0 q < c) (hge : c ≤ psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < q * r := by
  classical
  let n : ℕ := Fintype.card G
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  have hodd' : ∀ p, p ∣ n → Odd p := by
    intro p hp
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun h2 => hodd (h2.trans hp)
  have hqn : q ∣ n := by
    dsimp [n]
    rw [← hmin]
    exact Nat.minFac_dvd _
  have hn1 : 1 < n :=
    lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn)
  have hrn : r ∣ n := by
    dsimp [n]
    rw [← hmax]
    exact Nat.maxPrimeFac_dvd
  have hS : ∀ p ∈ n.primeFactors, Odd p ∧ q ≤ p ∧ p ≤ r := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hodd' p hpn, ?_, ?_⟩
    · have h : n.minFac ≤ p := Nat.minFac_le_of_dvd hpp.two_le hpn
      dsimp [n] at h
      rwa [hmin] at h
    · have h := Nat.le_maxPrimeFac hn0 hpp hpn
      dsimp [n] at h
      rwa [hmax] at h
  let Pr : ℚ := ∏ p ∈ n.primeFactors, ((p : ℚ) + 1) / (p : ℚ)
  have hPr : Pr ≤ (r : ℚ) / q :=
    prod_succ_div_le_div hq.one_lt (hodd' q hqn) (hodd' r hrn) hqr hS
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hrQ : (0 : ℚ) < r := by exact_mod_cast (hq.pos.trans hqr)
  have hzpos : 0 < z0 q := z0_pos hq
  have hPrz : Pr < z0 q * ((q : ℚ) * r) := by
    refine lt_of_le_of_lt hPr ?_
    rw [div_lt_iff₀ hqQ]
    have h := mul_lt_mul_of_pos_right (one_lt_z0_mul_sq hq) hrQ
    calc (r : ℚ) = 1 * r := (one_mul _).symm
      _ < z0 q * (q : ℚ) ^ 2 * r := h
      _ = z0 q * ((q : ℚ) * r) * q := by ring
  -- an element of maximal order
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
  have hbig : c * psiC n ≤ psi G := by
    have h := hge
    dsimp [psiRatio, n] at h
    exact (le_div_iff₀ hpsiC).mp h
  have hstrict : z0 q * psiC n < (n : ℚ) * orderOf x := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hz hpsiC) (hbig.trans ?_)
    exact_mod_cast hpsi
  set i : ℕ := (Subgroup.zpowers x).index with hi
  have hipos : (0 : ℚ) < i := by
    have h : i ≠ 0 := Subgroup.index_ne_zero_of_finite
    exact_mod_cast Nat.pos_of_ne_zero h
  have hPrpos : 0 < Pr := by
    refine Finset.prod_pos fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : (0 : ℚ) < p := by exact_mod_cast hpp.pos
    positivity
  have hnQ : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnio : (i : ℚ) * ((n : ℚ) * orderOf x) = (n : ℚ) ^ 2 := by
    have h : (orderOf x : ℚ) * i = n := by exact_mod_cast hcard
    rw [← h]
    ring
  have hchain : ((i : ℚ) * z0 q) * psiC n < Pr * psiC n := by
    calc ((i : ℚ) * z0 q) * psiC n = (i : ℚ) * (z0 q * psiC n) := by ring
      _ < (i : ℚ) * ((n : ℚ) * orderOf x) := mul_lt_mul_of_pos_left hstrict hipos
      _ = (n : ℚ) ^ 2 := hnio
      _ ≤ Pr * psiC n := sq_le_prod_succ_div_mul_psiC hn0
  have hiz : (i : ℚ) * z0 q < Pr := lt_of_mul_lt_mul_right hchain hpsiC.le
  have hfinal : (i : ℚ) * z0 q < ((q : ℚ) * r) * z0 q := by
    rw [mul_comm ((q : ℚ) * r)]
    exact hiz.trans hPrz
  exact_mod_cast lt_of_mul_lt_mul_right hfinal hzpos.le

end PsiQ2
