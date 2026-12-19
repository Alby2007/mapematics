import PsiQ2.GeneralQ.TiesComplete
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

end PsiQ2
