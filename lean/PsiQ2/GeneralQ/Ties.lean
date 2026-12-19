import PsiQ2.GeneralQ.ConfigMax

/-!
# Partial separation results for configuration ties

Exact cross-family ties remain unresolved.  This module records the proved
monotonicity consequence that two configurations in the same family with the
same acting parameters but different cyclic primes cannot tie.
-/

namespace PsiQ2

/-- The prime inverse cyclic weight is strictly decreasing in the prime. -/
lemma u_prime_one_strict_antitone {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxy : x < y) : u y 1 < u x 1 := by
  rw [u_prime_one_eq_uApprox hx, u_prime_one_eq_uApprox hy]
  rw [uApprox, uApprox]
  have hxq : (1 : ℚ) < x := by exact_mod_cast hx.one_lt
  have hyq : (1 : ℚ) < y := by exact_mod_cast hy.one_lt
  have hxyq : (x : ℚ) < y := by exact_mod_cast hxy
  have hdY : (0 : ℚ) < (y : ℚ) ^ 2 - y + 1 := by nlinarith
  have hdX : (0 : ℚ) < (x : ℚ) ^ 2 - x + 1 := by nlinarith
  rw [div_lt_div_iff₀ hdY hdX]
  have hdiff : (x : ℚ) * ((y : ℚ) ^ 2 - y + 1) -
      (y : ℚ) * ((x : ℚ) ^ 2 - x + 1) =
      ((y : ℚ) - x) * ((x : ℚ) * y - 1) := by ring
  have hpos : 0 < ((y : ℚ) - x) * ((x : ℚ) * y - 1) := by
    have h1 : 0 < (y : ℚ) - x := by linarith
    have h2 : 0 < (x : ℚ) * y - 1 := by nlinarith
    exact mul_pos h1 h2
  linarith

/-- For fixed `q`, family-A values are strictly decreasing in the cyclic
prime.  Hence two different family-A configurations cannot tie. -/
lemma qConfigValue_strict_antitone_in_prime {q x y : ℕ} (hq : q.Prime)
    (hx : x.Prime) (hy : y.Prime) (hxy : x < y) :
    qConfigValue q y < qConfigValue q x := by
  rw [qConfigValue, qConfigValue]
  have hu : u y 1 < u x 1 := u_prime_one_strict_antitone hx hy hxy
  have hz1 : (psiC q : ℚ) / psiC (q ^ 2) < 1 := sg_zmax_lt_one hq
  set z : ℚ := (psiC q : ℚ) / psiC (q ^ 2)
  have hz0 : 0 < z := by
    dsimp [z]
    apply div_pos
    · exact_mod_cast psiC_pos hq.ne_zero
    · exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
  change (1 - u y 1) * z + u y 1 < (1 - u x 1) * z + u x 1
  nlinarith

/-- For fixed `ℓ`, family-B values are strictly decreasing in the cyclic
prime.  Hence two family-B configurations with the same acting prime cannot
tie. -/
lemma sgConfigValue_strict_antitone_in_prime {ℓ x y : ℕ} (hl : ℓ.Prime)
    (hx : x.Prime) (hy : y.Prime) (hxy : x < y) :
    sgConfigValue ℓ y < sgConfigValue ℓ x := by
  rw [sgConfigValue, sgConfigValue]
  have hu : u y 1 < u x 1 := u_prime_one_strict_antitone hx hy hxy
  have hz1 : (1 : ℚ) / psiC ℓ < 1 := inv_psiC_prime_lt_one hl
  set z : ℚ := (1 : ℚ) / psiC ℓ
  have hz0 : 0 < z := by
    dsimp [z]
    apply div_pos
    · norm_num
    · exact_mod_cast psiC_pos hl.ne_zero
  change (1 - u y 1) / (psiC ℓ : ℚ) + u y 1 <
    (1 - u x 1) / (psiC ℓ : ℚ) + u x 1
  rw [show (1 - u y 1) / (psiC ℓ : ℚ) = (1 - u y 1) * z by
    dsimp [z]
    rw [div_eq_mul_inv, one_div],
    show (1 - u x 1) / (psiC ℓ : ℚ) = (1 - u x 1) * z by
    dsimp [z]
    rw [div_eq_mul_inv, one_div]]
  nlinarith

lemma qConfigValue_ne_of_prime_ne {q x y : ℕ} (hq : q.Prime)
    (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y) :
    qConfigValue q x ≠ qConfigValue q y := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ne_of_gt (qConfigValue_strict_antitone_in_prime hq hx hy hlt)
  · exact (ne_of_gt (qConfigValue_strict_antitone_in_prime hq hy hx hgt)).symm

lemma sgConfigValue_ne_of_prime_ne_same_ell {ℓ x y : ℕ} (hl : ℓ.Prime)
    (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y) :
    sgConfigValue ℓ x ≠ sgConfigValue ℓ y := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ne_of_gt (sgConfigValue_strict_antitone_in_prime hl hx hy hlt)
  · exact (ne_of_gt (sgConfigValue_strict_antitone_in_prime hl hy hx hgt)).symm

end PsiQ2
