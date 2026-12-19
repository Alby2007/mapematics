import PsiQ2.GeneralQ.TiesComplete
import PsiQ2.GeneralQ.Conditional
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

/-!
# The exact numerical frontier of the Step-1 method

This module separates the group-theoretic part of the sharp theorem from the
single numerical input `T(q) < c(q)`, and proves the exact configuration-level
criterion for that input.  The numerical comparisons are exact shifted
polynomial certificates.
-/

namespace PsiQ2

/-- The Step-1 threshold `T(q)`. -/
def step1Threshold (q : ℕ) : ℚ := ((q : ℚ) + 3) / (4 * q * (q + 2))

/-- The exact numerical frontier predicate: either the Sophie Germain
condition holds, or the smallest possible index-two family-B pair exists. -/
def NT (q : ℕ) : Prop :=
  SGCondition q ∨ ((q + 2).Prime ∧ (4 * q + 9).Prime)

def sgIndexCurve (j : ℕ) (x : ℚ) : ℚ :=
  (2*(j:ℚ)*x^3 + (4*(j:ℚ)^2 - 2*(j:ℚ) + 1)*x^2 + (2*(j:ℚ)-1)*x + 1) /
    ((x^2-x+1) * (4*(j:ℚ)^2*x^2 + 2*(j:ℚ)*x + 1))

lemma sgIndexCurve_one_eq_pair (x : ℚ) : sgIndexCurve 1 x = sgPairCurve x := by
  rw [sgIndexCurve, sgPairCurve]
  norm_num

lemma sgIndexCurve_two_eq_jtwo (x : ℚ) : sgIndexCurve 2 x = sgJTwoCurve x := by
  rw [sgIndexCurve, sgJTwoCurve]
  norm_num

lemma sg_weighted_index_upper_eq_curve (j n : ℕ) (hn : 0 < n) (hj : 0 < j) :
    (1 - uApprox (2*j*n+1)) * (1 / ((n:ℚ)^2-(n:ℚ)+1)) +
        uApprox (2*j*n+1) = sgIndexCurve j n := by
  rw [uApprox, sgIndexCurve]
  set x : ℚ := (n:ℚ)
  set jj : ℚ := (j:ℚ)
  have hcastp : ((2*j*n+1:ℕ):ℚ) = 2*jj*x+1 := by
    dsimp [x,jj]
    norm_num
  rw [hcastp]
  set P : ℚ := 2*jj*x+1
  have hPrewrite : P^2-P+1 = 4*jj^2*x^2+2*jj*x+1 := by
    dsimp [P]
    ring
  have hCpos : 0 < x^2-x+1 := by
    have hxpos : 0 < x := by dsimp [x]; exact_mod_cast hn
    nlinarith [sq_nonneg (x-1/2)]
  have hC : x^2-x+1 ≠ 0 := ne_of_gt hCpos
  have hB : P^2-P+1 ≠ 0 := by
    have hjpos : 0 < jj := by dsimp [jj]; exact_mod_cast hj
    have hxpos : 0 < x := by dsimp [x]; exact_mod_cast hn
    have hpos : 0 < P := by dsimp [P]; positivity
    nlinarith [sq_nonneg (P-1/2)]
  have hnum : ((P^2-P+1) - P) * 1 + P * (x^2-x+1) =
      2*jj*x^3 + (4*jj^2 - 2*jj + 1)*x^2 + (2*jj-1)*x + 1 := by
    dsimp [P]
    ring
  have hcomb := weighted_fraction_combine (a := P) (B := P^2-P+1)
    (N := 1) (C := x^2-x+1)
    (num := 2*jj*x^3 + (4*jj^2 - 2*jj + 1)*x^2 + (2*jj-1)*x + 1)
    hB hC hnum
  change (1 - P / (P^2-P+1)) * (1 / (x^2-x+1)) + P / (P^2-P+1) =
    (2*jj*x^3 + (4*jj^2 - 2*jj + 1)*x^2 + (2*jj-1)*x + 1) /
      ((x^2-x+1) * (4*jj^2*x^2+2*jj*x+1))
  calc
    (1 - P / (P^2-P+1)) * (1 / (x^2-x+1)) + P / (P^2-P+1) =
        (2*jj*x^3 + (4*jj^2 - 2*jj + 1)*x^2 + (2*jj-1)*x + 1) /
          ((x^2-x+1) * (P^2-P+1)) := hcomb.symm
    _ = (2*jj*x^3 + (4*jj^2 - 2*jj + 1)*x^2 + (2*jj-1)*x + 1) /
          ((x^2-x+1) * (4*jj^2*x^2+2*jj*x+1)) := by
        rw [hPrewrite]

lemma inv_phi6_le_of_ge {n L : ℕ} (hn : 1 ≤ n) (hnL : n ≤ L) :
    (1 : ℚ) / ((L:ℚ)^2-(L:ℚ)+1) ≤ 1 / ((n:ℚ)^2-(n:ℚ)+1) := by
  have hnq : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hnLq : (n:ℚ) ≤ L := by exact_mod_cast hnL
  have hmono : (n:ℚ)^2-(n:ℚ)+1 ≤ (L:ℚ)^2-(L:ℚ)+1 := by
    have hdiff : ((L:ℚ)^2-(L:ℚ)+1) - ((n:ℚ)^2-(n:ℚ)+1) =
        ((L:ℚ)-(n:ℚ)) * ((L:ℚ)+(n:ℚ)-1) := by ring
    have hnonneg : 0 ≤ ((L:ℚ)-(n:ℚ)) * ((L:ℚ)+(n:ℚ)-1) := by
      apply mul_nonneg
      · linarith
      · linarith
    nlinarith
  have hnpos : 0 < (n:ℚ)^2-(n:ℚ)+1 := by nlinarith [sq_nonneg ((n:ℚ)-1/2)]
  exact one_div_le_one_div_of_le hnpos hmono

lemma inv_phi6_le_one (n : ℕ) :
    (1 : ℚ) / ((n:ℚ)^2-(n:ℚ)+1) ≤ 1 := by
  have h1 : (1:ℚ) ≤ (n:ℚ)^2-(n:ℚ)+1 := by
    by_cases hn0 : n = 0
    · subst n
      norm_num
    · have hn1 : (1:ℚ) ≤ n := by
        exact_mod_cast Nat.pos_of_ne_zero hn0
      nlinarith [sq_nonneg ((n:ℚ)-1)]
  have hpos : 0 < (n:ℚ)^2-(n:ℚ)+1 := by linarith
  exact (div_le_one hpos).mpr h1

/-- A uniform upper curve for every family-B configuration whose progression
index is at least `j` and whose acting prime is at least `n`.  The endpoint
need not be prime. -/
lemma sgConfigValue_le_sgIndexCurve_of_index_ge {n L j J : ℕ}
    (hn : 0 < n) (hj : 0 < j) (hL : L.Prime) (hnL : n ≤ L)
    (hjJ : j ≤ J) (hp : (2*L*J+1).Prime) :
    sgConfigValue L (2*L*J+1) ≤ sgIndexCurve j n := by
  have hpge : 2*j*n+1 ≤ 2*L*J+1 := by
    have h2j : 2*j ≤ 2*J := Nat.mul_le_mul_left 2 hjJ
    have hmul : (2*j)*n ≤ (2*J)*L := Nat.mul_le_mul h2j hnL
    have hmul' : 2*j*n ≤ 2*L*J := by
      calc
        2*j*n = (2*j)*n := by ring
        _ ≤ (2*J)*L := hmul
        _ = 2*L*J := by ring
    omega
  have hjnpos : 0 < j*n := Nat.mul_pos hj hn
  have hpgt1 : 1 < 2*j*n+1 := by
    have hprod : 2*j*n = 2*(j*n) := by ring
    rw [hprod]
    omega
  have hu0 : u (2*L*J+1) 1 ≤ uApprox (2*j*n+1) := by
    rw [u_prime_one_eq_uApprox hp]
    exact uApprox_antitone hpgt1 hp.one_lt hpge
  have hu1 : u (2*L*J+1) 1 ≤ 1 := u_le_one hp (by norm_num)
  have hzpseq : (1 : ℚ) / psiC L = 1 / ((L:ℚ)^2-(L:ℚ)+1) := by
    rw [psiC_prime_rat hL]
  have hzle : (1 : ℚ) / ((L:ℚ)^2-(L:ℚ)+1) ≤
      1 / ((n:ℚ)^2-(n:ℚ)+1) :=
    inv_phi6_le_of_ge (by omega) hnL
  have hzm1 : (1 : ℚ) / ((n:ℚ)^2-(n:ℚ)+1) ≤ 1 := inv_phi6_le_one n
  set z : ℚ := (1 : ℚ) / ((L:ℚ)^2-(L:ℚ)+1)
  have hzpseq_inv : (psiC L : ℚ)⁻¹ = z := by
    calc
      (psiC L : ℚ)⁻¹ = 1 / (psiC L : ℚ) := by rw [one_div]
      _ = z := hzpseq
  set zm : ℚ := (1 : ℚ) / ((n:ℚ)^2-(n:ℚ)+1)
  set u0 : ℚ := u (2*L*J+1) 1
  set um : ℚ := uApprox (2*j*n+1)
  have hzle' : z ≤ zm := by dsimp [z, zm]; exact hzle
  have hzm1' : zm ≤ 1 := by dsimp [zm]; exact hzm1
  have hu' : u0 ≤ um := by dsimp [u0, um]; exact hu0
  have hu1' : u0 ≤ 1 := by dsimp [u0]; exact hu1
  have hcorner := linear_combination_le_corner hu' hu1' hzle' hzm1'
  have hactual : sgConfigValue L (2*L*J+1) = (1-u0)*z+u0 := by
    calc
      sgConfigValue L (2*L*J+1)
          = (1-u (2*L*J+1) 1) * ((psiC L : ℚ))⁻¹ + u (2*L*J+1) 1 := by
            rw [sgConfigValue, div_eq_mul_inv]
      _ = (1-u (2*L*J+1) 1) * z + u (2*L*J+1) 1 := by
            rw [hzpseq_inv]
      _ = (1-u0)*z+u0 := by dsimp [u0]
  rw [hactual]
  refine hcorner.trans_eq ?_
  dsimp [zm, um]
  exact sg_weighted_index_upper_eq_curve j n hn hj

def qIndexCurve (k : ℕ) (x : ℚ) : ℚ :=
  ((4*(k:ℚ)^2*x^2) * (x^2-x+1) +
      (2*(k:ℚ)*x+1) * (x^4-x^3+x^2-x+1)) /
    ((x^4-x^3+x^2-x+1) * (4*(k:ℚ)^2*x^2 + 2*(k:ℚ)*x + 1))

lemma q_weighted_index_upper_eq_curve (k q : ℕ) (hq : 0 < q) (hk : 0 < k) :
    (1 - uApprox (2*k*q+1)) *
        (((q:ℚ)^2-(q:ℚ)+1) / ((q:ℚ)^4-(q:ℚ)^3+(q:ℚ)^2-(q:ℚ)+1)) +
        uApprox (2*k*q+1) = qIndexCurve k q := by
  rw [uApprox, qIndexCurve]
  set x : ℚ := (q:ℚ)
  set kk : ℚ := (k:ℚ)
  have hcastp : ((2*k*q+1:ℕ):ℚ) = 2*kk*x+1 := by
    dsimp [x,kk]
    norm_num
  rw [hcastp]
  set P : ℚ := 2*kk*x+1
  have hPrewrite : P^2-P+1 = 4*kk^2*x^2+2*kk*x+1 := by
    dsimp [P]
    ring
  have hB : P^2-P+1 ≠ 0 := by
    have hkpos : 0 < kk := by dsimp [kk]; exact_mod_cast hk
    have hxpos : 0 < x := by dsimp [x]; exact_mod_cast hq
    have hPpos : 0 < P := by dsimp [P]; positivity
    nlinarith [sq_nonneg (P-1/2)]
  have hCpos : 0 < x^4-x^3+x^2-x+1 := by
    have hxpos : 0 < x := by dsimp [x]; exact_mod_cast hq
    nlinarith [sq_nonneg (x^2-x), sq_nonneg (x-1)]
  have hC : x^4-x^3+x^2-x+1 ≠ 0 := ne_of_gt hCpos
  have hnum : ((P^2-P+1) - P) * (x^2-x+1) + P * (x^4-x^3+x^2-x+1) =
      ((4*kk^2*x^2) * (x^2-x+1) +
        P * (x^4-x^3+x^2-x+1)) := by
    dsimp [P]
    ring
  have hcomb := weighted_fraction_combine (a := P) (B := P^2-P+1)
    (N := x^2-x+1) (C := x^4-x^3+x^2-x+1)
    (num := ((4*kk^2*x^2) * (x^2-x+1) +
        P * (x^4-x^3+x^2-x+1)))
    hB hC hnum
  change (1 - P / (P^2-P+1)) * ((x^2-x+1) / (x^4-x^3+x^2-x+1)) +
      P / (P^2-P+1) =
    ((4*kk^2*x^2) * (x^2-x+1) +
        P * (x^4-x^3+x^2-x+1)) /
      ((x^4-x^3+x^2-x+1) * (4*kk^2*x^2+2*kk*x+1))
  calc
    (1 - P / (P^2-P+1)) * ((x^2-x+1) / (x^4-x^3+x^2-x+1)) +
        P / (P^2-P+1) =
      ((4*kk^2*x^2) * (x^2-x+1) +
          P * (x^4-x^3+x^2-x+1)) /
        ((x^4-x^3+x^2-x+1) * (P^2-P+1)) := hcomb.symm
    _ = ((4*kk^2*x^2) * (x^2-x+1) +
          P * (x^4-x^3+x^2-x+1)) /
        ((x^4-x^3+x^2-x+1) * (4*kk^2*x^2+2*kk*x+1)) := by
      rw [hPrewrite]

/-- A uniform upper curve for family-A configurations whose progression index
is at least `k`.  The endpoint need not be prime. -/
lemma qConfigValue_le_qIndexCurve_of_index_ge {q p k K : ℕ}
    (hq : q.Prime) (hk : 0 < k) (hkK : k ≤ K)
    (hp : p.Prime) (hform : p = 2*q*K+1) :
    qConfigValue q p ≤ qIndexCurve k q := by
  have hpge : 2*k*q+1 ≤ p := by
    have h2k : 2*k ≤ 2*K := Nat.mul_le_mul_left 2 hkK
    have hmul : (2*k)*q ≤ (2*K)*q := Nat.mul_le_mul_right q h2k
    have hlin : 2*k*q+1 ≤ 2*K*q+1 := by
      have hmul' : 2*k*q ≤ 2*K*q := by
        calc
          2*k*q = (2*k)*q := by ring
          _ ≤ (2*K)*q := hmul
          _ = 2*K*q := by ring
      omega
    calc
      2*k*q+1 ≤ 2*K*q+1 := hlin
      _ = p := by
        rw [hform]
        ring
  have hkqgt1 : 1 < 2*k*q+1 := by
    have hkpos : 0 < k*q := Nat.mul_pos hk hq.pos
    have hprod : 2*k*q = 2*(k*q) := by ring
    rw [hprod]
    omega
  have hu0 : u p 1 ≤ uApprox (2*k*q+1) := by
    rw [u_prime_one_eq_uApprox hp]
    exact uApprox_antitone hkqgt1 hp.one_lt hpge
  have hu1 : u p 1 ≤ 1 := u_le_one hp (by norm_num)
  have hz1 : (psiC q : ℚ) / psiC (q^2) ≤ 1 :=
    le_of_lt (sg_zmax_lt_one hq)
  set z : ℚ := (psiC q : ℚ) / psiC (q^2)
  set u0 : ℚ := u p 1
  set um : ℚ := uApprox (2*k*q+1)
  have hz1' : z ≤ 1 := by dsimp [z]; exact hz1
  have hu' : u0 ≤ um := by dsimp [u0,um]; exact hu0
  have hu1' : u0 ≤ 1 := by dsimp [u0]; exact hu1
  have hcorner := linear_combination_le_corner hu' hu1' (le_refl z) hz1'
  have hactual : qConfigValue q p = (1-u0)*z+u0 := by
    calc
      qConfigValue q p = (1-u p 1) * ((psiC q : ℚ)/psiC (q^2)) + u p 1 := by
        rw [qConfigValue]
      _ = (1-u0)*z+u0 := by dsimp [u0,z]
  rw [hactual]
  refine hcorner.trans_eq ?_
  dsimp [z,um]
  have hzeq : ((psiC q : ℚ)/psiC (q^2)) =
      (((q:ℚ)^2-(q:ℚ)+1) / ((q:ℚ)^4-(q:ℚ)^3+(q:ℚ)^2-(q:ℚ)+1)) :=
    sg_z_ratio_eq hq
  rw [hzeq]
  exact q_weighted_index_upper_eq_curve k q hq.pos hk


/-- Exact closed form of a family-B value at progression index `j`. -/
theorem sgConfigValue_index_closed_form {ℓ j : ℕ}
    (hℓ : ℓ.Prime) (hp : (2*ℓ*j+1).Prime) :
    sgConfigValue ℓ (2*ℓ*j+1) = sgIndexCurve j ℓ := by
  rw [sgConfigValue, u_prime_one_eq hp, psiC_prime_rat hℓ]
  rw [div_eq_mul_inv, ← one_div]
  have hcomm : 2*ℓ*j+1 = 2*j*ℓ+1 := by ring
  rw [hcomm]
  exact sg_weighted_index_upper_eq_curve j ℓ hℓ.pos (by
    by_contra hj0
    have hjz : j = 0 := by omega
    rw [hjz] at hp
    norm_num at hp)

/-- The Sophie Germain pair curve at the first odd modulus above `2q` is
below the Step-1 threshold. -/
theorem sgPairCurve_two_add_one_lt_threshold {q : ℕ} (hq : 0 < q) :
    sgPairCurve (((2*q+1 : ℕ) : ℚ)) < step1Threshold q := by
  rw [sgPairCurve, step1Threshold]
  set x : ℚ := (q:ℚ) with hxdef
  have hxpos : 0 < x := by rw [hxdef]; exact_mod_cast hq
  have hLcast : (((2*q+1:ℕ):ℚ)) = 2*x+1 := by
    rw [hxdef]
    norm_num
  rw [hLcast]
  have hApos : 0 < (2*x+1)^2-(2*x+1)+1 := by
    nlinarith [sq_nonneg ((2*x+1)-1/2)]
  have hBpos : 0 < 4*(2*x+1)^2+2*(2*x+1)+1 := by positivity
  have hTpos : 0 < 4*x*(x+2) := by positivity
  have hA : (2*x+1)^2-(2*x+1)+1 ≠ 0 := ne_of_gt hApos
  have hB : 4*(2*x+1)^2+2*(2*x+1)+1 ≠ 0 := ne_of_gt hBpos
  have hT : 4*x*(x+2) ≠ 0 := ne_of_gt hTpos
  have hAeq : (2*x+1)^2-(2*x+1)+1 = 4*x^2+2*x+1 := by ring
  have hBeq : 4*(2*x+1)^2+2*(2*x+1)+1 = 16*x^2+20*x+7 := by ring
  have hSdenne : (4*x^2+2*x+1)*(16*x^2+20*x+7) ≠ 0 := by
    have h1 : 0 < 4*x^2+2*x+1 := by positivity
    have h2 : 0 < 16*x^2+20*x+7 := by positivity
    exact mul_ne_zero (ne_of_gt h1) (ne_of_gt h2)
  have hdiff : (x+3)/(4*x*(x+2)) -
      (2*(2*x+1)^3+3*(2*x+1)^2+(2*x+1)+1) /
        ((4*x^2+2*x+1)*(16*x^2+20*x+7)) =
      (32*x^4+28*x^3+50*x^2+53*x+21) /
        (4*x*(x+2)*((4*x^2+2*x+1)*(16*x^2+20*x+7))) := by
    rw [div_sub_div _ _ hT hSdenne]
    congr 1
    ring
  have hnumpos : 0 < 32*x^4+28*x^3+50*x^2+53*x+21 := by positivity
  have hdenpos : 0 < 4*x*(x+2)*((4*x^2+2*x+1)*(16*x^2+20*x+7)) := by positivity
  have hfracpos : 0 < (x+3)/(4*x*(x+2)) -
      (2*(2*x+1)^3+3*(2*x+1)^2+(2*x+1)+1) /
        ((4*x^2+2*x+1)*(16*x^2+20*x+7)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  rw [hAeq, hBeq]
  linarith


lemma qIndexCurve_three_apply (x : ℚ) :
    qIndexCurve 3 x =
      (36*x^2*(x^2-x+1) + (6*x+1)*(x^4-x^3+x^2-x+1)) /
        ((x^4-x^3+x^2-x+1)*(36*x^2+6*x+1)) := by
  rw [qIndexCurve]
  norm_num

lemma sgIndexCurve_three_apply (x : ℚ) :
    sgIndexCurve 3 x =
      (6*x^3+31*x^2+5*x+1) /
        ((x^2-x+1)*(36*x^2+6*x+1)) := by
  rw [sgIndexCurve]
  norm_num

/-- Index three family-A configurations are below the Step-1 threshold. -/
theorem qIndexCurve_three_lt_threshold {q : ℕ} (h10 : 10 ≤ q) :
    qIndexCurve 3 q < step1Threshold q := by
  rw [qIndexCurve_three_apply, step1Threshold]
  set x : ℚ := (q:ℚ) with hxdef
  have hx10 : (10:ℚ) ≤ x := by rw [hxdef]; exact_mod_cast h10
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < 4*x*(x+2) := by positivity
  have hT : 4*x*(x+2) ≠ 0 := ne_of_gt hTpos
  have hPpos : 0 < x^4-x^3+x^2-x+1 := by
    nlinarith [sq_nonneg (x^2-x), sq_nonneg (x-1)]
  have hUpos : 0 < 36*x^2+6*x+1 := by positivity
  have hAden : (x^4-x^3+x^2-x+1)*(36*x^2+6*x+1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hPpos) (ne_of_gt hUpos)
  have hdiff : (x+3)/(4*x*(x+2)) -
      (36*x^2*(x^2-x+1) + (6*x+1)*(x^4-x^3+x^2-x+1)) /
        ((x^4-x^3+x^2-x+1)*(36*x^2+6*x+1)) =
      (12*x^7 - 94*x^6 - 183*x^5 + 186*x^4 - 330*x^3 + 54*x^2 + 8*x + 3) /
        ((4*x*(x+2))*((x^4-x^3+x^2-x+1)*(36*x^2+6*x+1))) := by
    rw [div_sub_div _ _ hT hAden]
    congr 1
    ring
  have hnumpos : 0 < 12*x^7 - 94*x^6 - 183*x^5 + 186*x^4 - 330*x^3 +
      54*x^2 + 8*x + 3 := by
    set t : ℚ := x - 10 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 12*x^7 - 94*x^6 - 183*x^5 + 186*x^4 - 330*x^3 +
        54*x^2 + 8*x + 3 =
        12*t^7 + 746*t^6 + 19377*t^5 + 270036*t^4 + 2144110*t^3 +
          9371754*t^2 + 19096088*t + 9235483 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hdenpos : 0 < (4*x*(x+2))*((x^4-x^3+x^2-x+1)*(36*x^2+6*x+1)) := by
    positivity
  have hfracpos : 0 < (x+3)/(4*x*(x+2)) -
      (36*x^2*(x^2-x+1) + (6*x+1)*(x^4-x^3+x^2-x+1)) /
        ((x^4-x^3+x^2-x+1)*(36*x^2+6*x+1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  linarith

/-- At the smallest possible odd modulus `q+2`, an index-two family-B pair is
above the Step-1 threshold. -/
theorem sgIndexCurve_two_add_two_gt_threshold {q : ℕ} (h5 : 5 ≤ q) :
    step1Threshold q < sgIndexCurve 2 (((q+2 : ℕ) : ℚ)) := by
  rw [sgIndexCurve_two_eq_jtwo, sgJTwoCurve, step1Threshold]
  set x : ℚ := (q:ℚ) with hxdef
  have hx5 : (5:ℚ) ≤ x := by rw [hxdef]; exact_mod_cast h5
  have hxpos : 0 < x := by linarith
  have hncast : (((q+2:ℕ):ℚ)) = x+2 := by
    rw [hxdef]
    norm_num
  rw [hncast]
  have hAeq : (x+2)^2-(x+2)+1 = x^2+3*x+3 := by ring
  have hUeq : 16*(x+2)^2+4*(x+2)+1 = 16*x^2+68*x+73 := by ring
  have hTpos : 0 < 4*x*(x+2) := by positivity
  have hT : 4*x*(x+2) ≠ 0 := ne_of_gt hTpos
  have hApos : 0 < x^2+3*x+3 := by positivity
  have hUpos : 0 < 16*x^2+68*x+73 := by positivity
  have hSden : (x^2+3*x+3)*(16*x^2+68*x+73) ≠ 0 :=
    mul_ne_zero (ne_of_gt hApos) (ne_of_gt hUpos)
  have hdiff :
      (4*(x+2)^3+13*(x+2)^2+3*(x+2)+1) /
          ((x^2+3*x+3)*(16*x^2+68*x+73)) -
        (x+3)/(4*x*(x+2)) =
      (16*x^4+35*x^3-210*x^2-760*x-657) /
        (((x^2+3*x+3)*(16*x^2+68*x+73))*(4*x*(x+2))) := by
    rw [div_sub_div _ _ hSden hT]
    congr 1
    ring
  have hnumpos : 0 < 16*x^4+35*x^3-210*x^2-760*x-657 := by
    set t : ℚ := x - 5 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 16*x^4+35*x^3-210*x^2-760*x-657 =
        16*t^4 + 355*t^3 + 2715*t^2 + 7765*t + 4668 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hdenpos : 0 < ((x^2+3*x+3)*(16*x^2+68*x+73))*(4*x*(x+2)) := by
    positivity
  have hfracpos : 0 <
      (4*(x+2)^3+13*(x+2)^2+3*(x+2)+1) /
          ((x^2+3*x+3)*(16*x^2+68*x+73)) -
        (x+3)/(4*x*(x+2)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  rw [hAeq, hUeq]
  linarith

/-- At modulus `q+4`, every index-two family-B pair is below the Step-1
threshold. -/
theorem sgIndexCurve_two_add_four_lt_threshold {q : ℕ} (hq : 0 < q) :
    sgIndexCurve 2 (((q+4 : ℕ) : ℚ)) < step1Threshold q := by
  rw [sgIndexCurve_two_eq_jtwo, sgJTwoCurve, step1Threshold]
  set x : ℚ := (q:ℚ) with hxdef
  have hxpos : 0 < x := by rw [hxdef]; exact_mod_cast hq
  have hncast : (((q+4:ℕ):ℚ)) = x+4 := by
    rw [hxdef]
    norm_num
  rw [hncast]
  have hAeq : (x+4)^2-(x+4)+1 = x^2+7*x+13 := by ring
  have hUeq : 16*(x+4)^2+4*(x+4)+1 = 16*x^2+132*x+273 := by ring
  have hTpos : 0 < 4*x*(x+2) := by positivity
  have hT : 4*x*(x+2) ≠ 0 := ne_of_gt hTpos
  have hApos : 0 < x^2+7*x+13 := by positivity
  have hUpos : 0 < 16*x^2+132*x+273 := by positivity
  have hSden : (x^2+7*x+13)*(16*x^2+132*x+273) ≠ 0 :=
    mul_ne_zero (ne_of_gt hApos) (ne_of_gt hUpos)
  have hdiff : (x+3)/(4*x*(x+2)) -
      (4*(x+4)^3+13*(x+4)^2+3*(x+4)+1) /
          ((x^2+7*x+13)*(16*x^2+132*x+273)) =
      (16*x^4+453*x^3+3542*x^2+10614*x+10647) /
        ((4*x*(x+2))*((x^2+7*x+13)*(16*x^2+132*x+273))) := by
    rw [div_sub_div _ _ hT hSden]
    congr 1
    ring
  have hnumpos : 0 < 16*x^4+453*x^3+3542*x^2+10614*x+10647 := by positivity
  have hdenpos : 0 < (4*x*(x+2))*((x^2+7*x+13)*(16*x^2+132*x+273)) := by
    positivity
  have hfracpos : 0 < (x+3)/(4*x*(x+2)) -
      (4*(x+4)^3+13*(x+4)^2+3*(x+4)+1) /
          ((x^2+7*x+13)*(16*x^2+132*x+273)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  rw [hAeq, hUeq]
  linarith

/-- Even at the smallest possible modulus `q+2`, every index-three family-B
configuration is below the Step-1 threshold. -/
theorem sgIndexCurve_three_add_two_lt_threshold {q : ℕ} (hq : 0 < q) :
    sgIndexCurve 3 (((q+2 : ℕ) : ℚ)) < step1Threshold q := by
  rw [sgIndexCurve_three_apply, step1Threshold]
  set x : ℚ := (q:ℚ) with hxdef
  have hxpos : 0 < x := by rw [hxdef]; exact_mod_cast hq
  have hncast : (((q+2:ℕ):ℚ)) = x+2 := by
    rw [hxdef]
    norm_num
  rw [hncast]
  have hAeq : (x+2)^2-(x+2)+1 = x^2+3*x+3 := by ring
  have hUeq : 36*(x+2)^2+6*(x+2)+1 = 36*x^2+150*x+157 := by ring
  have hTpos : 0 < 4*x*(x+2) := by positivity
  have hT : 4*x*(x+2) ≠ 0 := ne_of_gt hTpos
  have hApos : 0 < x^2+3*x+3 := by positivity
  have hUpos : 0 < 36*x^2+150*x+157 := by positivity
  have hSden : (x^2+3*x+3)*(36*x^2+150*x+157) ≠ 0 :=
    mul_ne_zero (ne_of_gt hApos) (ne_of_gt hUpos)
  have hdiff : (x+3)/(4*x*(x+2)) -
      (6*(x+2)^3+31*(x+2)^2+5*(x+2)+1) /
          ((x^2+3*x+3)*(36*x^2+150*x+157)) =
      (12*x^5+50*x^4+149*x^3+726*x^2+1770*x+1413) /
        ((4*x*(x+2))*((x^2+3*x+3)*(36*x^2+150*x+157))) := by
    rw [div_sub_div _ _ hT hSden]
    congr 1
    ring
  have hnumpos : 0 < 12*x^5+50*x^4+149*x^3+726*x^2+1770*x+1413 := by positivity
  have hdenpos : 0 < (4*x*(x+2))*((x^2+3*x+3)*(36*x^2+150*x+157)) := by
    positivity
  have hfracpos : 0 < (x+3)/(4*x*(x+2)) -
      (6*(x+2)^3+31*(x+2)^2+5*(x+2)+1) /
          ((x^2+3*x+3)*(36*x^2+150*x+157)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  rw [hAeq, hUeq]
  linarith



/-- Conversion of the multiplied Step-1 comparison back to the divided
threshold form. -/
lemma step1Threshold_lt_of_mul {q : ℕ} {c : ℚ} (hqpos : 0 < q)
    (h : (q : ℚ) + 3 < 4 * q * (q + 2) * c) :
    step1Threshold q < c := by
  rw [step1Threshold]
  have hqposq : 0 < (q : ℚ) := by exact_mod_cast hqpos
  have hq2pos : 0 < (q : ℚ) + 2 := by positivity
  have hdpos : 0 < 4 * (q : ℚ) * ((q : ℚ) + 2) := by positivity
  have hmul : (q : ℚ) + 3 < c * (4 * q * (q + 2)) := by nlinarith
  exact (div_lt_iff₀ hdpos).mpr hmul

/-- Two odd primes in strict order differ either by two or by at least four. -/
lemma eq_add_two_or_add_four_le_of_odd_primes_lt {q L : ℕ}
    (hqprime : q.Prime) (h5 : 5 ≤ q) (hL : L.Prime) (hqL : q < L) :
    L = q + 2 ∨ q + 4 ≤ L := by
  have hqne2 : q ≠ 2 := by omega
  have hLne2 : L ≠ 2 := by omega
  obtain ⟨a, ha⟩ := hqprime.odd_of_ne_two hqne2
  obtain ⟨b, hb⟩ := hL.odd_of_ne_two hLne2
  by_cases hbnext : b = a + 1
  · left
    omega
  · right
    have hab : a < b := by omega
    have hble : a + 2 ≤ b := by omega
    omega

/-- An odd prime `L` not below `2q` is at least `2q+1` when `q` is odd. -/
lemma two_mul_add_one_le_of_odd_primes_not_lt {q L : ℕ}
    (hqprime : q.Prime) (h5 : 5 ≤ q) (hL : L.Prime)
    (hnot : ¬ L < 2 * q) :
    2 * q + 1 ≤ L := by
  have hqne2 : q ≠ 2 := by omega
  have hLne2 : L ≠ 2 := by omega
  obtain ⟨a, ha⟩ := hqprime.odd_of_ne_two hqne2
  obtain ⟨b, hb⟩ := hL.odd_of_ne_two hLne2
  omega

/-- Positivity of a progression index in `p = 2rj + 1`. -/
lemma progression_index_pos {r p j : ℕ} (hp : p.Prime)
    (hform : p = 2*r*j+1) : 0 < j := by
  by_contra hj0
  have hjz : j = 0 := by omega
  rw [hjz] at hform
  norm_num at hform
  subst p
  norm_num at hp


/-- The Step-1 threshold is exceeded by the configuration maximum exactly under
the explicit numerical frontier predicate. -/
theorem configMax_gt_threshold_iff {q : ℕ} {c : ℚ}
    (hq : q.Prime) (h11 : 11 ≤ q) (hc : IsConfigMax q c) :
    step1Threshold q < c ↔ NT q := by
  constructor
  · intro hT
    have hqodd : q ≠ 2 := by omega
    rcases hc.1 with hfamA | hfamB
    · obtain ⟨p, hp, hdvd, hval⟩ := hfamA
      rw [hval] at hT
      obtain ⟨j, hjform⟩ :=
        exists_eq_two_mul_mul_add_one_of_odd_prime_dvd_pred hq hqodd hp hdvd
      have hjpos : 0 < j := progression_index_pos hp hjform
      rw [hjform] at hT
      have hpform : (2*q*j+1).Prime := by
        rw [← hjform]
        exact hp
      by_cases hj1 : j = 1
      · subst j
        have hexpr : 2*q*1+1 = 2*q+1 := by ring
        rw [hexpr] at hpform
        exact Or.inl (Or.inl hpform)
      · by_cases hj2 : j = 2
        · subst j
          have hexpr : 2*q*2+1 = 4*q+1 := by ring
          rw [hexpr] at hpform
          exact Or.inl (Or.inr (Or.inl hpform))
        · have hj3 : 3 ≤ j := by omega
          have hupper : qConfigValue q (2*q*j+1) ≤ qIndexCurve 3 q :=
            qConfigValue_le_qIndexCurve_of_index_ge
              (q := q) (p := 2*q*j+1) (k := 3) (K := j)
              hq (by norm_num) hj3 hpform rfl
          have hcert : qIndexCurve 3 q < step1Threshold q :=
            qIndexCurve_three_lt_threshold (q := q) (by omega)
          linarith
    · obtain ⟨L, p, hL, hqL, hp, hdvd, hval⟩ := hfamB
      rw [hval] at hT
      have hLne2 : L ≠ 2 := by omega
      obtain ⟨j, hjform⟩ :=
        exists_eq_two_mul_mul_add_one_of_odd_prime_dvd_pred hL hLne2 hp hdvd
      have hjpos : 0 < j := progression_index_pos hp hjform
      rw [hjform] at hT
      have hpform : (2*L*j+1).Prime := by
        rw [← hjform]
        exact hp
      by_cases hj1 : j = 1
      · subst j
        have hexpr1 : 2*L*1+1 = 2*L+1 := by ring
        have hlt2q : L < 2*q := by
          by_contra hnot
          have hge : 2*q+1 ≤ L :=
            two_mul_add_one_le_of_odd_primes_not_lt hq (by omega) hL hnot
          have hupper : sgConfigValue L (2*L*1+1) ≤
              sgIndexCurve 1 (((2*q+1 : ℕ) : ℚ)) :=
            sgConfigValue_le_sgIndexCurve_of_index_ge
              (n := 2*q+1) (L := L) (j := 1) (J := 1)
              (by omega) (by norm_num) hL hge (le_refl 1) hpform
          have hcert : sgIndexCurve 1 (((2*q+1 : ℕ) : ℚ)) < step1Threshold q := by
            rw [sgIndexCurve_one_eq_pair]
            exact sgPairCurve_two_add_one_lt_threshold (q := q) hq.pos
          linarith
        rw [hexpr1] at hpform
        exact Or.inl (Or.inr (Or.inr ⟨L, hL, hqL, hlt2q, hpform⟩))
      · by_cases hj2 : j = 2
        · subst j
          rcases eq_add_two_or_add_four_le_of_odd_primes_lt hq (by omega) hL hqL with
            heqL | hge4
          · subst L
            have hq2prime : (q+2).Prime := hL
            have hexprp : 2*(q+2)*2+1 = 4*q+9 := by ring
            rw [hexprp] at hpform
            exact Or.inr ⟨hq2prime, hpform⟩
          · have hge2 : q+2 ≤ L :=
              add_two_le_of_odd_primes_lt hq (by omega) hL hqL
            have hupper : sgConfigValue L (2*L*2+1) ≤
                sgIndexCurve 2 (((q+4 : ℕ) : ℚ)) :=
              sgConfigValue_le_sgIndexCurve_of_index_ge
                (n := q+4) (L := L) (j := 2) (J := 2)
                (by omega) (by norm_num) hL hge4 (le_refl 2) hpform
            have hcert : sgIndexCurve 2 (((q+4 : ℕ) : ℚ)) < step1Threshold q :=
              sgIndexCurve_two_add_four_lt_threshold (q := q) hq.pos
            linarith
        · have hj3 : 3 ≤ j := by omega
          have hge2 : q+2 ≤ L :=
            add_two_le_of_odd_primes_lt hq (by omega) hL hqL
          have hupper : sgConfigValue L (2*L*j+1) ≤
              sgIndexCurve 3 (((q+2 : ℕ) : ℚ)) :=
            sgConfigValue_le_sgIndexCurve_of_index_ge
              (n := q+2) (L := L) (j := 3) (J := j)
              (by omega) (by norm_num) hL hge2 hj3 hpform
          have hcert : sgIndexCurve 3 (((q+2 : ℕ) : ℚ)) < step1Threshold q :=
            sgIndexCurve_three_add_two_lt_threshold (q := q) hq.pos
          linarith
  · intro hnt
    rcases hnt with hsg | hextra
    · have hmul : (q : ℚ) + 3 < 4 * q * (q + 2) * c :=
        step1_of_sgCondition hq (by omega) hsg hc
      exact step1Threshold_lt_of_mul hq.pos hmul
    · obtain ⟨hℓprime, hpprime⟩ := hextra
      have hqL : q < q + 2 := by omega
      have hdvd : q + 2 ∣ (4*q+9) - 1 := by
        use 4
        omega
      have hconf : IsGeneralQConfigurationValue q (sgConfigValue (q+2) (4*q+9)) :=
        Or.inr ⟨q+2, 4*q+9, hℓprime, hqL, hpprime, hdvd, rfl⟩
      have hle : sgConfigValue (q+2) (4*q+9) ≤ c := hc.2 _ hconf
      have hpform : (2*(q+2)*2+1).Prime := by
        have hexpr : 2*(q+2)*2+1 = 4*q+9 := by ring
        rw [hexpr]
        exact hpprime
      have hclosed := sgConfigValue_index_closed_form (ℓ := q+2) (j := 2)
        hℓprime hpform
      have hnorm : sgConfigValue (q+2) (4*q+9) =
          sgIndexCurve 2 (((q+2 : ℕ) : ℚ)) := by
        have hexpr : 4*q+9 = 2*(q+2)*2+1 := by ring
        calc
          sgConfigValue (q+2) (4*q+9) =
              sgConfigValue (q+2) (2*(q+2)*2+1) := by rw [hexpr]
          _ = sgIndexCurve 2 (((q+2 : ℕ) : ℚ)) := hclosed
      have hgt : step1Threshold q < sgConfigValue (q+2) (4*q+9) := by
        rw [hnorm]
        exact sgIndexCurve_two_add_two_gt_threshold (q := q) (by omega)
      exact lt_of_lt_of_le hgt hle



universe u

/-- The purely group-theoretic sharp theorem, with the single numerical input
`T(q) < c` made explicit. -/
theorem generalQ_sharp_of_threshold (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q)
    (c : ℚ) (hc : IsConfigMax q c) (hT : step1Threshold q < c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  intro hodd hqmin hq2 hnn
  rw [step1Threshold] at hT
  have hqpos : 0 < (q : ℚ) := by exact_mod_cast hq.pos
  have hq2pos : 0 < (q : ℚ) + 2 := by positivity
  have hdpos : 0 < 4 * (q : ℚ) * ((q : ℚ) + 2) := by positivity
  have hmul : (q : ℚ) + 3 < c * (4 * q * (q + 2)) :=
    (div_lt_iff₀ hdpos).mp hT
  have hstep : (q : ℚ) + 3 < 4 * q * (q + 2) * c := by nlinarith
  have H : Q2HypothesesV3 q c := configMax_hypotheses hq h11 hc hstep
  exact ⟨parametric_bound_v3 H G hodd hqmin hq2 hnn,
    generalQ_equality_iff hq hc H G hodd hqmin hq2 hnn⟩

/-- The sharp general-`q` theorem under the exact numerical frontier predicate
`NT q`. -/
theorem generalQ_sharp_of_NT (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q)
    (hnt : NT q) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  have hT : step1Threshold q < c :=
    (configMax_gt_threshold_iff hq h11 hc).mpr hnt
  exact generalQ_sharp_of_threshold q hq h11 c hc hT G

/-- The universal form of `NT` would imply infinitely many Sophie Germain
primes.  For primes `q ≡ 1 mod 15`, the two explicit Sophie Germain
alternatives are composite and the modulus `q+2` is divisible by three, so the
interval alternative is forced. -/
theorem infinite_sophieGermain_of_forall_NT
    (hall : ∀ q : ℕ, q.Prime → 5 ≤ q → NT q) :
    {ℓ : ℕ | ℓ.Prime ∧ (2 * ℓ + 1).Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨q, hnq, hqprime, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max n 5) (q := 15) (a := 1)
      (by norm_num) (by norm_num)
  have hqgt5 : 5 < q := lt_of_le_of_lt (le_max_right n 5) hnq
  have hqgtn : n < q := lt_of_le_of_lt (le_max_left n 5) hnq
  have hqge1 : 1 ≤ q := by omega
  have h15dvd : 15 ∣ q - 1 := (Nat.modEq_iff_dvd' hqge1).mp hqmod.symm
  obtain ⟨t, ht⟩ := h15dvd
  have hqform : q = 15 * t + 1 := by
    have hsub : q - 1 + 1 = q := Nat.sub_add_cancel hqge1
    calc
      q = q - 1 + 1 := hsub.symm
      _ = 15 * t + 1 := by rw [ht]
  have hcond := hall q hqprime (by omega)
  rcases hcond with hsg | hextra
  · rcases hsg with hfirst | hrest
    · have h3dvd : 3 ∣ 2 * q + 1 := by
        use 10 * t + 1
        rw [hqform]
        ring
      have h3prime : Nat.Prime 3 := by norm_num
      have heq := (Nat.prime_dvd_prime_iff_eq h3prime hfirst).mp h3dvd
      omega
    · rcases hrest with hsecond | hinterval
      · have h5dvd : 5 ∣ 4 * q + 1 := by
          use 12 * t + 1
          rw [hqform]
          ring
        have h5prime : Nat.Prime 5 := by norm_num
        have heq := (Nat.prime_dvd_prime_iff_eq h5prime hsecond).mp h5dvd
        omega
      · obtain ⟨ℓ, hℓprime, hqℓ, hℓlt, hpℓ⟩ := hinterval
        exact ⟨ℓ, ⟨hℓprime, hpℓ⟩, lt_trans hqgtn hqℓ⟩
  · obtain ⟨hq2prime, -⟩ := hextra
    have h3dvd : 3 ∣ q + 2 := by
      use 5 * t + 1
      rw [hqform]
      ring
    have h3prime : Nat.Prime 3 := by norm_num
    have heq := (Nat.prime_dvd_prime_iff_eq h3prime hq2prime).mp h3dvd
    omega

end PsiQ2
