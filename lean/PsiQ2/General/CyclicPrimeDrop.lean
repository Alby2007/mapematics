import PsiQ2.General.NonNormalSylow

/-!
# Cyclic divisor drops at a specified prime

This module isolates the arithmetic input used when a specified prime divides
the quotient `s / d`: the cyclic ratio `psiC d / psiC s` is bounded by the
one-step drop at that prime.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

/-- If a prime `ℓ` divides `s / d`, then the cyclic divisor ratio is at most
the one-step prime-power drop `1/(ℓ² - ℓ + 1)`. -/
theorem psiC_div_le_inv_quad_of_prime_dvd_div {s d ℓ : ℕ}
    (hs0 : s ≠ 0) (hdvd : d ∣ s)
    (hℓprime : ℓ.Prime) (hℓdvd : ℓ ∣ s / d) :
    (psiC d : ℚ) / psiC s ≤ 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) := by
  classical
  let E : Finset ℕ := s.primeFactors
  have hd0 : d ≠ 0 := by
    intro hdz
    subst d
    exact hs0 (Nat.eq_zero_of_zero_dvd hdvd)
  have hfacle : d.factorization ≤ s.factorization :=
    (Nat.factorization_le_iff_dvd hd0 hs0).mpr hdvd
  have hsuppD : d.primeFactors ⊆ E := by
    dsimp [E]
    exact Nat.primeFactors_mono hdvd hs0
  have hpsiS : (psiC s : ℚ) =
      ∏ p ∈ E, (psiC (p ^ s.factorization p) : ℚ) := by
    exact_mod_cast psiC_eq_prod_primeFactors hs0
  have hpsiDnat : psiC d =
      ∏ p ∈ E, psiC (p ^ d.factorization p) := by
    calc
      psiC d = ∏ p ∈ d.primeFactors, psiC (p ^ d.factorization p) :=
        psiC_eq_prod_primeFactors hd0
      _ = ∏ p ∈ E, psiC (p ^ d.factorization p) := by
        refine Finset.prod_subset hsuppD ?_
        intro p hpE hpnotD
        have hzero : d.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hpnotD
        rw [hzero, pow_zero]
        exact psiC_one
  have hpsiD : (psiC d : ℚ) =
      ∏ p ∈ E, (psiC (p ^ d.factorization p) : ℚ) := by
    exact_mod_cast hpsiDnat
  let f : ℕ → ℚ := fun p =>
    (psiC (p ^ d.factorization p) : ℚ) / psiC (p ^ s.factorization p)
  have hratio_prod : (psiC d : ℚ) / psiC s = ∏ p ∈ E, f p := by
    rw [hpsiD, hpsiS]
    dsimp [f]
    exact (Finset.prod_div_distrib
      (fun p => (psiC (p ^ d.factorization p) : ℚ))
      (fun p => (psiC (p ^ s.factorization p) : ℚ))).symm
  have hfnonneg : ∀ p ∈ E, 0 ≤ f p := by
    intro p hp
    dsimp [f]
    positivity
  have hfle1 : ∀ p ∈ E, f p ≤ 1 := by
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdenpos : (0 : ℚ) < psiC (p ^ s.factorization p) := by
      exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne'
    have hnumle : psiC (p ^ d.factorization p) ≤ psiC (p ^ s.factorization p) :=
      psiC_prime_pow_mono hpprime (hfacle p)
    have hnumleQ : (psiC (p ^ d.factorization p) : ℚ) ≤
        psiC (p ^ s.factorization p) := by exact_mod_cast hnumle
    dsimp [f]
    exact (div_le_one hdenpos).mpr hnumleQ
  have hq0 : s / d ≠ 0 := by
    intro hqz
    have hs_eq : d * (s / d) = s := Nat.mul_div_cancel' hdvd
    have : s = 0 := by
      rw [← hs_eq, hqz, mul_zero]
    exact hs0 this
  have hℓE : ℓ ∈ E := by
    have hquotdvd : s / d ∣ s := by
      use d
      rw [mul_comm]
      exact (Nat.mul_div_cancel' hdvd).symm
    have hℓs : ℓ ∣ s := hℓdvd.trans hquotdvd
    dsimp [E]
    exact Nat.mem_primeFactors.mpr ⟨hℓprime, hℓs, hs0⟩
  have hs_eq : d * (s / d) = s := Nat.mul_div_cancel' hdvd
  have hfacrel : s.factorization ℓ =
      d.factorization ℓ + (s / d).factorization ℓ := by
    have hf := congrArg (fun f : ℕ →₀ ℕ => f ℓ) (Nat.factorization_mul hd0 hq0)
    rw [hs_eq] at hf
    simpa [Finsupp.add_apply] using hf
  have hquotpos : 0 < (s / d).factorization ℓ :=
    hℓprime.factorization_pos_of_dvd hq0 hℓdvd
  have hdrop : d.factorization ℓ < s.factorization ℓ := by
    rw [hfacrel]
    omega
  have hfℓle : f ℓ ≤ 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) := by
    dsimp [f]
    exact psiC_prime_pow_div_le_inv_quad_nn hℓprime hdrop
  have hprodlefl : ∏ p ∈ E, f p ≤ f ℓ := by
    rw [← Finset.mul_prod_erase E f hℓE]
    have hrestnonneg : ∀ p ∈ E.erase ℓ, 0 ≤ f p := by
      intro p hp
      exact hfnonneg p (Finset.mem_of_mem_erase hp)
    have hrestle1 : ∏ p ∈ E.erase ℓ, f p ≤ 1 := by
      apply Finset.prod_le_one₀ hrestnonneg
      intro p hp
      exact hfle1 p (Finset.mem_of_mem_erase hp)
    calc
      f ℓ * (∏ p ∈ E.erase ℓ, f p) ≤ f ℓ * 1 :=
        mul_le_mul_of_nonneg_left hrestle1 (hfnonneg ℓ hℓE)
      _ = f ℓ := mul_one _
  rw [hratio_prod]
  exact hprodlefl.trans hfℓle

end PsiQ2
