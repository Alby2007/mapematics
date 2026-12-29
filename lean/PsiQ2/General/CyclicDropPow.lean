import PsiQ2.General.CyclicArithmetic
import Mathlib.Tactic

/-!
# The cyclic drop at a prime power (GT Brief 15, P1)

For a prime `ℓ` and `b ≥ 1` the ratio `dropRatio ℓ b = ψ(ℓᵇ⁻¹)/ψ(ℓᵇ)` is
strictly decreasing in `b`.  If `ℓ ∣ s / d` and `ℓᵇ ∣ s`, then
`ψ(d)/ψ(s) ≤ dropRatio ℓ b`, with equality exactly when `ℓᵇ` is the full
`ℓ`-part of `s` and `d * ℓ = s`.  Unconditional.
-/

namespace PsiQ2

/-- The ratio `ψ(ℓᵇ⁻¹)/ψ(ℓᵇ)` of consecutive cyclic prime powers. -/
def dropRatio (ℓ b : ℕ) : ℚ := (psiC (ℓ ^ (b - 1)) : ℚ) / psiC (ℓ ^ b)

/-- `psiC` is strictly increasing along proper divisibility. -/
lemma psiC_lt_of_dvd_of_ne {d m : ℕ} (hm : m ≠ 0) (hdvd : d ∣ m) (hne : d ≠ m) :
    psiC d < psiC m := by
  rw [psiC_apply, psiC_apply]
  refine Finset.sum_lt_sum_of_subset (Nat.divisors_subset_of_dvd hm hdvd)
    (Nat.mem_divisors_self m hm) (fun h => hne ?_)
    (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.totient_pos.2 (Nat.pos_of_ne_zero hm)))
    (fun _ _ _ => Nat.zero_le _)
  exact Nat.dvd_antisymm hdvd (Nat.dvd_of_mem_divisors h)

/-- The closed form of `dropRatio`. -/
lemma dropRatio_eq {ℓ b : ℕ} (hℓ : ℓ.Prime) (hb : 1 ≤ b) :
    dropRatio ℓ b = ((ℓ : ℚ) ^ (2 * b - 1) + 1) / ((ℓ : ℚ) ^ (2 * b + 1) + 1) := by
  have h1 : ((ℓ : ℚ) + 1) * psiC (ℓ ^ (b - 1)) = (ℓ : ℚ) ^ (2 * b - 1) + 1 := by
    have h := psiC_prime_pow hℓ (b - 1)
    rw [show 2 * (b - 1) + 1 = 2 * b - 1 by omega] at h
    exact_mod_cast h
  have h2 : ((ℓ : ℚ) + 1) * psiC (ℓ ^ b) = (ℓ : ℚ) ^ (2 * b + 1) + 1 := by
    exact_mod_cast psiC_prime_pow hℓ b
  have h0 : ((ℓ : ℚ) + 1) ≠ 0 := by positivity
  rw [dropRatio, ← h1, ← h2, mul_div_mul_left _ _ h0]

lemma dropRatio_pos {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) : 0 < dropRatio ℓ b :=
  div_pos (by exact_mod_cast psiC_pos (pow_ne_zero _ hℓ.ne_zero))
    (by exact_mod_cast psiC_pos (pow_ne_zero _ hℓ.ne_zero))

lemma dropRatio_lt_one {ℓ b : ℕ} (hℓ : ℓ.Prime) (hb : 1 ≤ b) : dropRatio ℓ b < 1 := by
  rw [dropRatio, div_lt_one (by exact_mod_cast psiC_pos (pow_ne_zero _ hℓ.ne_zero))]
  have h : psiC (ℓ ^ (b - 1)) < psiC (ℓ ^ b) :=
    psiC_lt_of_dvd_of_ne (pow_ne_zero _ hℓ.ne_zero) (Nat.pow_dvd_pow ℓ (Nat.sub_le b 1))
      (Nat.pow_lt_pow_right hℓ.one_lt (by omega)).ne
  exact_mod_cast h

lemma dropRatio_succ_lt {ℓ b : ℕ} (hℓ : ℓ.Prime) (hb : 1 ≤ b) :
    dropRatio ℓ (b + 1) < dropRatio ℓ b := by
  rw [dropRatio_eq hℓ hb, dropRatio_eq hℓ (by omega)]
  have h1 : (1 : ℚ) < ℓ := by exact_mod_cast hℓ.one_lt
  set X : ℚ := (ℓ : ℚ) ^ (2 * b - 1) with hX
  have hXpos : 0 < X := by positivity
  have e1 : (ℓ : ℚ) ^ (2 * b + 1) = X * (ℓ : ℚ) ^ 2 := by
    rw [hX, ← pow_add]
    congr 1
    omega
  have e2 : (ℓ : ℚ) ^ (2 * (b + 1) - 1) = X * (ℓ : ℚ) ^ 2 := by
    rw [← e1]
    congr 1
  have e3 : (ℓ : ℚ) ^ (2 * (b + 1) + 1) = X * (ℓ : ℚ) ^ 4 := by
    rw [hX, ← pow_add]
    congr 1
    omega
  rw [e1, e2, e3, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hsq : 0 < X * ((ℓ : ℚ) ^ 2 - 1) ^ 2 := by
    have : 0 < (ℓ : ℚ) ^ 2 - 1 := by nlinarith
    positivity
  linarith [show (X + 1) * (X * (ℓ : ℚ) ^ 4 + 1) -
    (X * (ℓ : ℚ) ^ 2 + 1) * (X * (ℓ : ℚ) ^ 2 + 1) = X * ((ℓ : ℚ) ^ 2 - 1) ^ 2 by ring]

/-- `dropRatio ℓ` is strictly decreasing on positive exponents. -/
lemma dropRatio_lt_of_lt {ℓ b B : ℕ} (hℓ : ℓ.Prime) (hb : 1 ≤ b) (hlt : b < B) :
    dropRatio ℓ B < dropRatio ℓ b := by
  induction B, hlt using Nat.le_induction with
  | base => exact dropRatio_succ_lt hℓ hb
  | succ n hn ih => exact (dropRatio_succ_lt hℓ (by omega)).trans ih

/-- Dividing `s` by a prime divisor `ℓ` multiplies `ψ` by `dropRatio ℓ B`,
where `B` is the exponent of `ℓ` in `s`. -/
lemma psiC_div_prime_div_eq_dropRatio {s ℓ : ℕ} (hs0 : s ≠ 0) (hℓ : ℓ.Prime) (hdvd : ℓ ∣ s) :
    (psiC (s / ℓ) : ℚ) / psiC s = dropRatio ℓ (s.factorization ℓ) := by
  have hBpos : 0 < s.factorization ℓ := hℓ.factorization_pos_of_dvd hs0 hdvd
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd s ℓ
  have hmcop : ℓ.Coprime m := by
    have h := Nat.coprime_ordCompl hℓ hs0
    have hdiv : s / ℓ ^ s.factorization ℓ = m :=
      Nat.div_eq_of_eq_mul_right (pow_pos hℓ.pos _) hm
    rwa [hdiv] at h
  generalize s.factorization ℓ = B at hBpos hm
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  have hquot : s / ℓ = ℓ ^ B * m := by
    apply Nat.div_eq_of_eq_mul_right hℓ.pos
    rw [hm]
    ring
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hs0 (by simpa using hm)
  have hmpos : (psiC m : ℚ) ≠ 0 := by exact_mod_cast (psiC_pos hm0).ne'
  rw [hquot, hm, psiC_mul_coprime (hmcop.pow_left B), psiC_mul_coprime (hmcop.pow_left (B + 1)),
    dropRatio, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hmpos]

/-- **P1, the bound.**  If `ℓ ∣ s / d` and `ℓᵇ ∣ s` with `b ≥ 1`, then
`ψ(d)/ψ(s) ≤ dropRatio ℓ b`. -/
theorem psiC_div_le_dropRatio {s d ℓ b : ℕ} (hs0 : s ≠ 0) (hdvd : d ∣ s) (hℓ : ℓ.Prime)
    (hℓquot : ℓ ∣ s / d) (hb : 1 ≤ b) (hℓb : ℓ ^ b ∣ s) :
    (psiC d : ℚ) / psiC s ≤ dropRatio ℓ b := by
  have hdℓ : d * ℓ ∣ s := Nat.mul_dvd_of_dvd_div hdvd hℓquot
  have hℓs : ℓ ∣ s := (dvd_mul_left ℓ d).trans hdℓ
  have hdq : d ∣ s / ℓ := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm] at hdℓ)
  have hq0 : s / ℓ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hℓs) hℓ.pos).ne'
  have hle : psiC d ≤ psiC (s / ℓ) := by
    rcases eq_or_ne d (s / ℓ) with h | h
    · rw [← h]
    · exact (psiC_lt_of_dvd_of_ne hq0 hdq h).le
  have hbB : b ≤ s.factorization ℓ := (hℓ.pow_dvd_iff_le_factorization hs0).mp hℓb
  calc (psiC d : ℚ) / psiC s ≤ (psiC (s / ℓ) : ℚ) / psiC s :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
    _ = dropRatio ℓ (s.factorization ℓ) := psiC_div_prime_div_eq_dropRatio hs0 hℓ hℓs
    _ ≤ dropRatio ℓ b := by
        rcases eq_or_lt_of_le hbB with h | h
        · rw [← h]
        · exact (dropRatio_lt_of_lt hℓ hb h).le

/-- **P1, the equality case.** -/
theorem psiC_div_eq_dropRatio_iff {s d ℓ b : ℕ} (hs0 : s ≠ 0) (hdvd : d ∣ s) (hℓ : ℓ.Prime)
    (hℓquot : ℓ ∣ s / d) (hb : 1 ≤ b) (hℓb : ℓ ^ b ∣ s) :
    (psiC d : ℚ) / psiC s = dropRatio ℓ b ↔ s.factorization ℓ = b ∧ d * ℓ = s := by
  have hdℓ : d * ℓ ∣ s := Nat.mul_dvd_of_dvd_div hdvd hℓquot
  have hℓs : ℓ ∣ s := (dvd_mul_left ℓ d).trans hdℓ
  have hdq : d ∣ s / ℓ := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm] at hdℓ)
  have hq0 : s / ℓ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hℓs) hℓ.pos).ne'
  have hspos : (0 : ℚ) < psiC s := by exact_mod_cast psiC_pos hs0
  have hbB : b ≤ s.factorization ℓ := (hℓ.pow_dvd_iff_le_factorization hs0).mp hℓb
  have hratio := psiC_div_prime_div_eq_dropRatio hs0 hℓ hℓs
  constructor
  · intro heq
    have hd : d = s / ℓ := by
      by_contra hne
      have hlt : (psiC d : ℚ) < psiC (s / ℓ) := by
        exact_mod_cast psiC_lt_of_dvd_of_ne hq0 hdq hne
      have h1 : (psiC d : ℚ) / psiC s < (psiC (s / ℓ) : ℚ) / psiC s :=
        div_lt_div_of_pos_right hlt hspos
      have h2 := psiC_div_le_dropRatio hs0 (Nat.div_dvd_of_dvd hℓs) hℓ
        (by rw [Nat.div_div_self hℓs hs0]) hb hℓb
      exact absurd heq (h1.trans_le h2).ne
    refine ⟨?_, by rw [hd, Nat.div_mul_cancel hℓs]⟩
    by_contra hne
    have h := dropRatio_lt_of_lt hℓ hb (lt_of_le_of_ne hbB (Ne.symm hne))
    rw [← hratio, ← hd, heq] at h
    exact lt_irrefl _ h
  · rintro ⟨hB, hds⟩
    have hd : d = s / ℓ := (Nat.div_eq_of_eq_mul_left hℓ.pos hds.symm).symm
    rw [hd, hratio, hB]

end PsiQ2
