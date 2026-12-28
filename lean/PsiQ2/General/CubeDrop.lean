import PsiQ2.General.NonNormalSylow

/-!
# The weighted drop at cube divisors (GT Brief 14, M3)

If every prime of `t ∣ s` divides `t` at least three times and every prime of
`s` is at least `q`, then dividing by `t` costs at least `(q+1)/q^4` in the
weighted cyclic ratio.  Unconditional arithmetic.
-/

namespace PsiQ2

/-- The one-prime factor at exponent three is largest at the smallest prime. -/
lemma add_one_div_pow_four_anti {q ℓ : ℕ} (hq : 0 < q) (hqℓ : q ≤ ℓ) :
    ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ 4 ≤ ((q : ℚ) + 1) / (q : ℚ) ^ 4 := by
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hle : (q : ℚ) ≤ ℓ := by exact_mod_cast hqℓ
  have hℓQ : (0 : ℚ) < ℓ := hqQ.trans_le hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (q : ℚ) ^ 3 ≤ (ℓ : ℚ) ^ 3 := pow_le_pow_left₀ hqQ.le hle 3
  have h4 : (q : ℚ) ^ 4 ≤ (ℓ : ℚ) ^ 4 := pow_le_pow_left₀ hqQ.le hle 4
  have h13 : (ℓ : ℚ) * (q : ℚ) ^ 4 ≤ (q : ℚ) * (ℓ : ℚ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hℓQ.le hqQ.le)
    nlinarith
  nlinarith

/-- **M3.**  The weighted drop at a divisor all of whose prime exponents are at
least three. -/
theorem weighted_psiC_ratio_le_cube {q s t : ℕ}
    (hq : q.Prime) (hs0 : s ≠ 0) (htdvd : t ∣ s) (ht1 : 1 < t)
    (hcube : ∀ ℓ, ℓ.Prime → ℓ ∣ t → 3 ≤ t.factorization ℓ)
    (hqmin : ∀ ℓ, ℓ.Prime → ℓ ∣ s → q ≤ ℓ) :
    (t : ℚ) * (psiC (s / t) : ℚ) / psiC s ≤ ((q : ℚ) + 1) / (q : ℚ) ^ 4 := by
  classical
  have ht0 : t ≠ 0 := by omega
  rw [weighted_psiC_ratio_eq_prod_primeFactors hs0 htdvd]
  have hfacle : t.factorization ≤ s.factorization :=
    (Nat.factorization_le_iff_dvd ht0 hs0).mpr htdvd
  have hB1 : ((q : ℚ) + 1) / (q : ℚ) ^ 4 ≤ 1 := by
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
    have hqpos : (0 : ℚ) < q := by linarith
    rw [div_le_one (by positivity)]
    have h3 : (2 : ℚ) ^ 3 ≤ (q : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) hq2 3
    nlinarith [mul_le_mul_of_nonneg_left h3 hqpos.le]
  refine finset_prod_le_const_of_nonempty (Nat.nonempty_primeFactors.mpr ht1) hB1
    (fun ℓ _ => by positivity) (fun ℓ hmem => ?_)
  have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hmem
  have hℓt : ℓ ∣ t := Nat.dvd_of_mem_primeFactors hmem
  have hqℓ : q ≤ ℓ := hqmin ℓ hℓ (hℓt.trans htdvd)
  have hj : 3 ≤ t.factorization ℓ := hcube ℓ hℓ hℓt
  refine (psiC_prime_pow_weighted_drop_le hℓ (hfacle ℓ)).trans ?_
  refine le_trans ?_ (add_one_div_pow_four_anti hq.pos hqℓ)
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast hℓ.one_lt.le
  have hℓpos : (0 : ℚ) < ℓ := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hℓ1 (by omega))

end PsiQ2
