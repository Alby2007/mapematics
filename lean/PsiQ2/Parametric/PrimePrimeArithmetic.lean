import PsiQ2.General.CyclicPrimeDrop
import PsiQ2.Parametric.SophieGermain

/-!
# Equality in specified cyclic prime drops

When a specified prime divides the quotient of two cyclic orders, this module
characterises equality in the corresponding one-step drop bound.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

/-- Equality in the one-step prime-power cyclic drop occurs exactly when the
exponent falls from `1` to `0`. -/
lemma psiC_prime_pow_div_eq_inv_quad_iff {p a b : ℕ} (hp : p.Prime) (hba : b < a) :
    (psiC (p ^ b) : ℚ) / psiC (p ^ a) =
      1 / ((p : ℚ) ^ 2 - p + 1) ↔ b = 0 ∧ a = 1 := by
  constructor
  · intro heq
    rw [psiC_prime_pow_div_eq hp] at heq
    have hp1q : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hp0q : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have hLpos : (0 : ℚ) < (p : ℚ) ^ 2 - p + 1 := by nlinarith
    have hdenpos : (0 : ℚ) < (p : ℚ) ^ (2 * a + 1) + 1 := by positivity
    have hcross : ((p : ℚ) ^ (2 * b + 1) + 1) * ((p : ℚ) ^ 2 - p + 1) =
        (p : ℚ) ^ (2 * a + 1) + 1 := by
      have h := (div_eq_div_iff hdenpos.ne' hLpos.ne').mp heq
      nlinarith
    have hexp : (p : ℚ) ^ (2 * b + 3) = (p : ℚ) ^ 2 * (p : ℚ) ^ (2 * b + 1) := by
      rw [show 2 * b + 3 = 2 + (2 * b + 1) by omega, pow_add]
    have hb0 : b = 0 := by
      by_contra hbne
      have hbpos : 0 < b := Nat.pos_of_ne_zero hbne
      have hpgt : (p : ℚ) < (p : ℚ) ^ (2 * b + 1) := by
        have hmono : (p : ℚ) ^ 1 < (p : ℚ) ^ (2 * b + 1) :=
          pow_lt_pow_right₀ hp1q (by omega)
        simpa using hmono
      have hdiffpos : 0 < ((p : ℚ) - 1) * ((p : ℚ) ^ (2 * b + 1) - p) := by
        exact mul_pos (by linarith) (by linarith)
      have hdiff : (p : ℚ) ^ (2 * b + 3) + 1 -
          (((p : ℚ) ^ (2 * b + 1) + 1) * ((p : ℚ) ^ 2 - p + 1)) =
          ((p : ℚ) - 1) * ((p : ℚ) ^ (2 * b + 1) - p) := by
        rw [hexp]
        ring
      have hltmiddle : ((p : ℚ) ^ (2 * b + 1) + 1) * ((p : ℚ) ^ 2 - p + 1) <
          (p : ℚ) ^ (2 * b + 3) + 1 := by linarith
      have hmono : (p : ℚ) ^ (2 * b + 3) ≤ (p : ℚ) ^ (2 * a + 1) := by
        exact pow_le_pow_right₀ hp1q.le (by omega)
      linarith
    subst b
    have hcross0 : ((p : ℚ) + 1) * ((p : ℚ) ^ 2 - p + 1) =
        (p : ℚ) ^ (2 * a + 1) + 1 := by
      simpa using hcross
    have hcube : (p : ℚ) ^ 3 + 1 = (p : ℚ) ^ (2 * a + 1) + 1 := by
      have hfact : ((p : ℚ) + 1) * ((p : ℚ) ^ 2 - p + 1) = (p : ℚ) ^ 3 + 1 := by ring
      rw [← hfact]
      exact hcross0
    have hpowsame : (p : ℚ) ^ (2 * a + 1) = (p : ℚ) ^ 3 := by linarith
    have ha1 : a = 1 := by
      have hinj : Function.Injective fun n : ℕ => (p : ℚ) ^ n :=
        pow_right_injective₀ hp0q (by linarith)
      have hexpi : 2 * a + 1 = 3 := hinj hpowsame
      omega
    exact ⟨rfl, ha1⟩
  · rintro ⟨rfl, rfl⟩
    rw [pow_zero, psiC_one, pow_one, psiC_prime_rat hp]
    simp


theorem psiC_div_eq_inv_quad_of_prime_dvd_div {s d ℓ : ℕ}
    (hs0 : s ≠ 0) (hdvd : d ∣ s)
    (hℓprime : ℓ.Prime) (hℓdvd : ℓ ∣ s / d)
    (heq : (psiC d : ℚ) / psiC s = 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1)) :
    s.factorization ℓ = 1 ∧ d * ℓ = s := by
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
  rw [hratio_prod] at heq
  have hfℓpos : 0 < f ℓ := by
    dsimp [f]
    apply div_pos
    · exact_mod_cast psiC_pos (pow_pos hℓprime.pos _).ne'
    · exact_mod_cast psiC_pos (pow_pos hℓprime.pos _).ne'
  have hfℓeq : f ℓ = 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) := by
    apply le_antisymm hfℓle
    calc
      1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) = ∏ p ∈ E, f p := heq.symm
      _ ≤ f ℓ := hprodlefl
  have hprod_eq_f : ∏ p ∈ E, f p = f ℓ := by
    calc
      ∏ p ∈ E, f p = 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) := heq
      _ = f ℓ := hfℓeq.symm
  have hrestprod : ∏ p ∈ E.erase ℓ, f p = 1 := by
    have hmul : f ℓ * (∏ p ∈ E.erase ℓ, f p) = f ℓ * 1 := by
      calc
        f ℓ * (∏ p ∈ E.erase ℓ, f p) = ∏ p ∈ E, f p :=
          Finset.mul_prod_erase E f hℓE
        _ = f ℓ := hprod_eq_f
        _ = f ℓ * 1 := (mul_one _).symm
    exact mul_left_cancel₀ hfℓpos.ne' hmul
  have hfpos : ∀ p ∈ E.erase ℓ, 0 < f p := by
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    dsimp [f]
    apply div_pos
    · exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne'
    · exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne'
  have hterm : ∀ p ∈ E.erase ℓ, f p = 1 := by
    intro p hp
    by_contra hne
    have hlt : f p < 1 :=
      lt_of_le_of_ne (hfle1 p (Finset.mem_of_mem_erase hp)) hne
    have hprodlt : (∏ x ∈ E.erase ℓ, f x) < ∏ x ∈ E.erase ℓ, (1 : ℚ) := by
      exact Finset.prod_lt_prod₀ hfpos
        (fun x hx => hfle1 x (Finset.mem_of_mem_erase hx)) ⟨p, hp, hlt⟩
    simp at hprodlt
    linarith
  obtain ⟨hdexp0, hsexp1⟩ :=
    (psiC_prime_pow_div_eq_inv_quad_iff hℓprime hdrop).mp hfℓeq
  have hexp_eq : ∀ p, p ≠ ℓ → d.factorization p = s.factorization p := by
    intro p hpneq
    by_cases hpE : p ∈ E
    · have hperase : p ∈ E.erase ℓ := Finset.mem_erase.mpr ⟨hpneq, hpE⟩
      have hfx := hterm p hperase
      dsimp [f] at hfx
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpE
      have hdenne : (psiC (p ^ s.factorization p) : ℚ) ≠ 0 := by
        have hdenpos : (0 : ℚ) < psiC (p ^ s.factorization p) := by
          exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne'
        exact hdenpos.ne'
      have hnumeqQ : (psiC (p ^ d.factorization p) : ℚ) =
          psiC (p ^ s.factorization p) :=
        (div_eq_one_iff_eq hdenne).mp hfx
      by_contra hne
      have hlt' : d.factorization p < s.factorization p :=
        lt_of_le_of_ne (hfacle p) hne
      have hstrictlt : psiC (p ^ d.factorization p) < psiC (p ^ s.factorization p) :=
        psiC_prime_pow_strictMono_sg hpprime hlt'
      have hstrictQ : (psiC (p ^ d.factorization p) : ℚ) <
          psiC (p ^ s.factorization p) := by exact_mod_cast hstrictlt
      exact (ne_of_lt hstrictQ) hnumeqQ
    · have hszero : s.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hpE
      have hle : d.factorization p ≤ 0 := hszero ▸ hfacle p
      have hdzero : d.factorization p = 0 := Nat.eq_zero_of_le_zero hle
      rw [hdzero, hszero]
  have hdsa : d * ℓ = s := by
    apply Nat.factorization_inj (mul_ne_zero hd0 hℓprime.ne_zero) hs0
    apply Finsupp.ext
    intro p
    have hdm : (d * ℓ).factorization p = d.factorization p + ℓ.factorization p := by
      rw [Nat.factorization_mul hd0 hℓprime.ne_zero]
      rfl
    rw [hdm]
    by_cases hpq : p = ℓ
    · subst p
      have hlfact : ℓ.factorization ℓ = 1 := Nat.Prime.factorization_self hℓprime
      rw [hlfact, hdexp0, hsexp1]
    · have hlfact : ℓ.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization,
          Nat.Prime.primeFactors hℓprime]
        simp [Finset.mem_singleton, hpq]
      rw [hlfact, add_zero]
      exact hexp_eq p hpq
  exact ⟨hsexp1, hdsa⟩

end PsiQ2
