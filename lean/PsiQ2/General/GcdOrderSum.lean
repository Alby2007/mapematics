import Mathlib.Tactic.FieldSimp
import PsiQ2.General.CyclicArithmetic
import PsiQ2.General.OrderBijection

/-!
# Truncated order sums (GT Brief 17, used in M5 and M6)

For `r = p ^ b * n` with `p ∤ n` and `o ∣ p ^ a * n`, the truncated order
`o_{p'} * min (o_p, p ^ b)` of the brief is `gcd (o, r)`.  This file evaluates
the sum of `gcd (orderOf y, r)` over a cyclic group and bounds the sums over a
solvable group by those over the cyclic group of the same order.  Unconditional.
-/

namespace PsiQ2

universe u

/-- The sum of `gcd (orderOf y, r)` over the cyclic group of order `n`. -/
def gcdSum (n r : ℕ) : ℕ := ∑ d ∈ n.divisors, d.totient * d.gcd r

/-- `gcdSum` is multiplicative in the group order. -/
lemma gcdSum_mul {m n : ℕ} (hmn : m.Coprime n) (r : ℕ) :
    gcdSum (m * n) r = gcdSum m r * gcdSum n r := by
  let f : ArithmeticFunction ℕ := ⟨fun d => d.totient * d.gcd r, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {a b} hab => ?_⟩
    change (a * b).totient * (a * b).gcd r = a.totient * a.gcd r * (b.totient * b.gcd r)
    rw [Nat.totient_mul hab, Nat.gcd_comm (a * b), hab.gcd_mul, Nat.gcd_comm r a,
      Nat.gcd_comm r b]
    ring
  have h : ∀ k, gcdSum k r = (f * ArithmeticFunction.zeta) k := fun k => by
    rw [ArithmeticFunction.mul_zeta_apply]
    rfl
  rw [h, h, h]
  exact (hf.mul ArithmeticFunction.isMultiplicative_zeta).map_mul_of_coprime hmn

/-- A factor of `r` prime to the group order can be dropped. -/
lemma gcdSum_mul_right {n v : ℕ} (hnv : n.Coprime v) (u : ℕ) : gcdSum n (u * v) = gcdSum n u := by
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.Coprime.gcd_mul_right_cancel_right u
    (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd) hnv).symm]

/-- Without truncation the sum is `ψ` of the cyclic group. -/
lemma gcdSum_of_dvd {n r : ℕ} (h : n ∣ r) : gcdSum n r = psiC n := by
  rw [psiC_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.gcd_eq_left ((Nat.dvd_of_mem_divisors hd).trans h), mul_comm]

lemma gcdSum_le {n r : ℕ} (hr : 0 < r) : gcdSum n r ≤ n * r := by
  calc gcdSum n r ≤ ∑ d ∈ n.divisors, d.totient * r :=
        Finset.sum_le_sum fun d _ => Nat.mul_le_mul_left _ (Nat.gcd_le_right _ hr)
    _ = n * r := by rw [← Finset.sum_mul, Nat.sum_totient]

lemma gcdSum_split {p a c n n' : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (hn' : n' ∣ n) :
    gcdSum (p ^ a * n') (p ^ c * n) = gcdSum (p ^ a) (p ^ c) * psiC n' := by
  have h1 : ∀ i, (p ^ i).Coprime n := fun i =>
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn).pow_left i
  rw [gcdSum_mul ((h1 a).coprime_dvd_right hn'), gcdSum_mul_right (h1 a),
    gcdSum_of_dvd (hn'.mul_left _)]

/-- The truncated sum over a cyclic group of prime power order. -/
lemma gcdSum_prime_pow {p : ℕ} (hp : p.Prime) (b j : ℕ) :
    (gcdSum (p ^ (b + j)) (p ^ b) : ℚ) =
      psiC (p ^ b) + ((p : ℚ) ^ (b + j) - (p : ℚ) ^ b) * (p : ℚ) ^ b := by
  induction j with
  | zero => rw [add_zero, gcdSum_of_dvd dvd_rfl]; ring
  | succ j ih =>
    have h1 : gcdSum (p ^ (b + (j + 1))) (p ^ b) =
        gcdSum (p ^ (b + j)) (p ^ b) + (p ^ (b + j + 1)).totient * p ^ b := by
      unfold gcdSum
      rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp, ← add_assoc,
        Finset.sum_range_succ _ (b + j + 1),
        Nat.gcd_eq_right (pow_dvd_pow p (by omega : b ≤ b + j + 1))]
    have h2 : ((p ^ (b + j + 1)).totient : ℚ) = (p : ℚ) ^ (b + j) * (p - 1) := by
      rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_pred hp.pos]
    rw [h1, Nat.cast_add, ih, Nat.cast_mul, h2]
    push_cast
    ring

/-- `ψ(p ^ a) = (p ^ (2a + 1) + 1) / (p + 1)`, in `ℚ`. -/
lemma psiC_prime_pow_eq_div {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (psiC (p ^ a) : ℚ) = ((p : ℚ) ^ (2 * a + 1) + 1) / (p + 1) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact_mod_cast psiC_prime_pow hp a

/-- The sum of the increments, `S₂` of the brief. -/
lemma gcdSum_succ_sub {p : ℕ} (hp : p.Prime) (b j : ℕ) :
    (gcdSum (p ^ (b + (j + 1))) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ (b + (j + 1))) (p ^ b) =
      ((p : ℚ) ^ (b + (j + 1)) - (p : ℚ) ^ b) * ((p : ℚ) ^ (b + 1) - (p : ℚ) ^ b) := by
  have h1 := gcdSum_prime_pow hp (b + 1) j
  rw [show b + 1 + j = b + (j + 1) by ring] at h1
  rw [h1, gcdSum_prime_pow hp b (j + 1), psiC_prime_pow_eq_div hp, psiC_prime_pow_eq_div hp]
  have : (p : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The crude bound on a truncated sum relative to `ψ` of the cyclic group. -/
lemma gcdSum_prime_pow_div_lt {p : ℕ} (hp : p.Prime) (c j : ℕ) :
    (gcdSum (p ^ (c + j)) (p ^ c) : ℚ) / psiC (p ^ (c + j)) < (p + 1) / (p : ℚ) ^ (j + 1) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have h1 : (gcdSum (p ^ (c + j)) (p ^ c) : ℚ) ≤ (p : ℚ) ^ (c + j) * (p : ℚ) ^ c := by
    exact_mod_cast gcdSum_le (n := p ^ (c + j)) (pow_pos hp.pos c)
  rw [psiC_prime_pow_eq_div hp, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  calc (gcdSum (p ^ (c + j)) (p ^ c) : ℚ) * (p + 1) * (p : ℚ) ^ (j + 1)
      ≤ (p : ℚ) ^ (c + j) * (p : ℚ) ^ c * (p + 1) * (p : ℚ) ^ (j + 1) := by gcongr
    _ = (p + 1) * (p : ℚ) ^ (2 * (c + j) + 1) := by ring
    _ < (p + 1) * ((p : ℚ) ^ (2 * (c + j) + 1) + 1) := by
        have : (0 : ℚ) < p + 1 := by positivity
        nlinarith

variable (X : Type u) [Group X] [Fintype X]

/-- **M1 for truncated orders.** -/
theorem sum_gcd_orderOf_le (hsol : Group.IsSolvable X) {r : ℕ} (hr : 0 < r) :
    ∑ g : X, ((orderOf g).gcd r : ℚ) ≤ gcdSum (Nat.card X) r := by
  have h := sum_orderOf_le_sum_divisors X hsol (fun o => (o.gcd r : ℚ)) (fun a b hab _ => by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hr) (Nat.gcd_dvd_gcd_of_dvd_left r hab))
  refine h.trans_eq ?_
  unfold gcdSum
  push_cast
  rfl

/-- The increment `gcd (o, p ^ (b + 1) * n) - gcd (o, p ^ b * n)` is monotone for
divisibility. -/
lemma gcd_sub_gcd_mono {p b n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (hn0 : n ≠ 0) {o o' : ℕ}
    (h : o ∣ o') :
    (o.gcd (p ^ (b + 1) * n) : ℚ) - o.gcd (p ^ b * n) ≤
      (o'.gcd (p ^ (b + 1) * n) : ℚ) - o'.gcd (p ^ b * n) := by
  have hco : ∀ i, (p ^ i).Coprime n := fun i =>
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn).pow_left i
  have hsame : ∀ d : ℕ, ¬ p ^ (b + 1) ∣ d → d.gcd (p ^ (b + 1)) = d.gcd (p ^ b) := by
    intro d hd
    obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p ^ (b + 1)))
    have hib : i ≤ b := by
      by_contra hcon
      have : i = b + 1 := by omega
      subst this
      exact hd (he ▸ Nat.gcd_dvd_left d _)
    refine Nat.dvd_antisymm ?_ (Nat.gcd_dvd_gcd_of_dvd_right _ (pow_dvd_pow p b.le_succ))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (he ▸ pow_dvd_pow p hib)
  have hpos : ∀ d : ℕ, (0 : ℚ) ≤ (d.gcd (p ^ (b + 1)) : ℚ) - d.gcd (p ^ b) := by
    intro d
    rw [sub_nonneg]
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _))
      (Nat.gcd_dvd_gcd_of_dvd_right d (pow_dvd_pow p b.le_succ))
  have hle : (o.gcd (p ^ (b + 1)) : ℚ) - o.gcd (p ^ b) ≤
      (o'.gcd (p ^ (b + 1)) : ℚ) - o'.gcd (p ^ b) := by
    by_cases hd : p ^ (b + 1) ∣ o
    · have hb := (pow_dvd_pow p b.le_succ)
      rw [Nat.gcd_eq_right hd, Nat.gcd_eq_right (hd.trans h), Nat.gcd_eq_right (hb.trans hd),
        Nat.gcd_eq_right (hb.trans (hd.trans h))]
    · rw [hsame o hd, sub_self]
      exact hpos o'
  have hle' : (o.gcd n : ℚ) ≤ o'.gcd n := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hn0))
      (Nat.gcd_dvd_gcd_of_dvd_left n h)
  rw [(hco _).gcd_mul, (hco _).gcd_mul, (hco _).gcd_mul, (hco _).gcd_mul]
  push_cast
  rw [← sub_mul, ← sub_mul]
  exact mul_le_mul hle hle' (by positivity) (hpos o')

/-- **M1 for the increment**, on a solvable group whose order divides
`p ^ a * n`. -/
theorem sum_gcd_sub_gcd_le (hsol : Group.IsSolvable X) {p a b n n' : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) (hn' : n' ∣ n) (hcard : Nat.card X = p ^ a * n') :
    ∑ g : X, (((orderOf g).gcd (p ^ (b + 1) * n) : ℚ) - (orderOf g).gcd (p ^ b * n)) ≤
      ((gcdSum (p ^ a) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ a) (p ^ b)) * psiC n' := by
  have h := sum_orderOf_le_sum_divisors X hsol
    (fun o => (o.gcd (p ^ (b + 1) * n) : ℚ) - o.gcd (p ^ b * n))
    (fun a b hab _ => gcd_sub_gcd_mono hp hn hn0 hab)
  refine h.trans_eq ?_
  have h1 : ∀ r, (gcdSum (Nat.card X) r : ℚ) =
      ∑ d ∈ (Nat.card X).divisors, (d.totient : ℚ) * (d.gcd r : ℚ) := by
    intro r
    unfold gcdSum
    push_cast
    rfl
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← h1, ← h1, hcard, gcdSum_split hp hn hn', gcdSum_split hp hn hn']
  push_cast
  ring

/-- If every element order divides `r`, then `ψ` is at most the truncated sum. -/
lemma psi_le_gcdSum (hsol : Group.IsSolvable X) {r : ℕ} (hr : 0 < r)
    (h : ∀ g : X, orderOf g ∣ r) : (psi X : ℚ) ≤ gcdSum (Nat.card X) r := by
  refine le_trans (le_of_eq ?_) (sum_gcd_orderOf_le X hsol hr)
  unfold psi
  push_cast
  exact Finset.sum_congr rfl fun g _ => by rw [Nat.gcd_eq_left (h g)]

/-- **Inequality (5) of M5.** If `|X| = p ^ k * (p ^ b * n)` with `p ∤ n`, `k ≥ 1`,
and every element order divides `p * (p ^ b * n)`, then
`ψ′(X) < (p + 1) / p ^ k`. -/
theorem psiRatio_lt_of_orderOf_dvd (hsol : Group.IsSolvable X) {p k b n : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hn0 : n ≠ 0) (hk : 1 ≤ k) (hcard : Nat.card X = p ^ k * (p ^ b * n))
    (h : ∀ g : X, orderOf g ∣ p * (p ^ b * n)) :
    psiRatio X < (p + 1) / (p : ℚ) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hr : p * (p ^ b * n) = p ^ (b + 1) * n := by ring
  have hc : Nat.card X = p ^ (b + 1 + j) * n := by rw [hcard]; ring
  have h1 := psi_le_gcdSum X hsol (r := p ^ (b + 1) * n)
    (Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hn0)) (hr ▸ h)
  rw [hc, gcdSum_split hp hn dvd_rfl] at h1
  have hco : (p ^ (b + 1 + j)).Coprime n :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn).pow_left _
  have hψn : (0 : ℚ) < psiC n := by exact_mod_cast psiC_pos hn0
  have hψp : (0 : ℚ) < psiC (p ^ (b + 1 + j)) := by
    exact_mod_cast psiC_pos (pow_pos hp.pos _).ne'
  refine lt_of_le_of_lt ?_ (gcdSum_prime_pow_div_lt hp (b + 1) j)
  unfold psiRatio
  rw [← Nat.card_eq_fintype_card, hc, psiC_mul_coprime hco]
  push_cast at h1 ⊢
  rw [div_le_div_iff₀ (by positivity) hψp]
  nlinarith

end PsiQ2
