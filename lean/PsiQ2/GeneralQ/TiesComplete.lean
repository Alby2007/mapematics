/-
The Sophie Germain configuration family: exact fractions, modular
valuations, monotonicity and non-equality results.
-/

import PsiQ2.GeneralQ.TransitionAllK

namespace PsiQ2

lemma weighted_fraction_combine {a B N C num : ℚ} (hB : B ≠ 0) (hC : C ≠ 0)
    (hnum : (B - a) * N + a * C = num) :
    num / (C * B) = (1 - a / B) * (N / C) + a / B := by
  have hsplit : (B - a) / B = 1 - a / B := by
    rw [sub_div, div_self hB]
  have hfirst : (B - a) * N / (C * B) = (1 - a / B) * (N / C) := by
    calc
      (B - a) * N / (C * B) = (B - a) * N / (B * C) := by rw [mul_comm C B]
      _ = (B - a) / B * (N / C) := by rw [div_mul_div_comm]
      _ = (1 - a / B) * (N / C) := by rw [hsplit]
  calc
    num / (C * B) = ((B - a) * N + a * C) / (C * B) := by rw [hnum]
    _ = (B - a) * N / (C * B) + a * C / (C * B) := by rw [add_div]
    _ = (1 - a / B) * (N / C) + a / B := by
      rw [hfirst, mul_comm C B, mul_div_mul_right a B hC]

lemma qConfigValue_fraction {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    qConfigValue q p =
      ((p:ℚ) * ((q:ℚ)^4-(q:ℚ)^3+(q:ℚ)^2-(q:ℚ)+1) +
        ((p:ℚ)-1)^2 * ((q:ℚ)^2-(q:ℚ)+1)) /
        (((q:ℚ)^4-(q:ℚ)^3+(q:ℚ)^2-(q:ℚ)+1) * ((p:ℚ)^2-(p:ℚ)+1)) := by
  rw [qConfigValue, u_prime_one_eq hp, sg_z_ratio_eq hq]
  set P : ℚ := (p:ℚ)
  set Q : ℚ := (q:ℚ)
  have hB : P^2-P+1 ≠ 0 := by
    have hp2 : (2:ℚ) ≤ P := by dsimp [P]; exact_mod_cast hp.two_le
    nlinarith [sq_nonneg (P-1/2)]
  have hC : Q^4-Q^3+Q^2-Q+1 ≠ 0 := by
    have hq2 : (2:ℚ) ≤ Q := by dsimp [Q]; exact_mod_cast hq.two_le
    nlinarith [sq_nonneg (Q^2-Q), sq_nonneg (Q-1)]
  have hnum : ((P^2-P+1) - P) * (Q^2-Q+1) + P * (Q^4-Q^3+Q^2-Q+1) =
      P * (Q^4-Q^3+Q^2-Q+1) + (P-1)^2 * (Q^2-Q+1) := by ring
  have h := weighted_fraction_combine hB hC hnum
  change (1 - P / (P^2-P+1)) * ((Q^2-Q+1) / (Q^4-Q^3+Q^2-Q+1)) +
      P / (P^2-P+1) =
    (P * (Q^4-Q^3+Q^2-Q+1) + (P-1)^2 * (Q^2-Q+1)) /
      ((Q^4-Q^3+Q^2-Q+1) * (P^2-P+1))
  exact h.symm

lemma sgConfigValue_fraction {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) :
    sgConfigValue ℓ p =
      ((p:ℚ) * ((ℓ:ℚ)^2-(ℓ:ℚ)+1) + ((p:ℚ)-1)^2) /
        (((ℓ:ℚ)^2-(ℓ:ℚ)+1) * ((p:ℚ)^2-(p:ℚ)+1)) := by
  rw [sgConfigValue, u_prime_one_eq hp, psiC_prime_rat hℓ]
  set P : ℚ := (p:ℚ)
  set L : ℚ := (ℓ:ℚ)
  have hB : P^2-P+1 ≠ 0 := by
    have hp2 : (2:ℚ) ≤ P := by dsimp [P]; exact_mod_cast hp.two_le
    nlinarith [sq_nonneg (P-1/2)]
  have hC : L^2-L+1 ≠ 0 := by
    have hl2 : (2:ℚ) ≤ L := by dsimp [L]; exact_mod_cast hℓ.two_le
    nlinarith [sq_nonneg (L-1/2)]
  have hnum : ((P^2-P+1) - P) * 1 + P * (L^2-L+1) =
      P * (L^2-L+1) + (P-1)^2 := by ring
  have h := weighted_fraction_combine hB hC hnum
  rw [show (1 - P / (P^2-P+1)) / (L^2-L+1) =
      (1 - P / (P^2-P+1)) * (1 / (L^2-L+1)) by
    rw [div_eq_mul_inv, one_div]]
  change (1 - P / (P^2-P+1)) * (1 / (L^2-L+1)) +
      P / (P^2-P+1) =
    (P * (L^2-L+1) + (P-1)^2) /
      ((L^2-L+1) * (P^2-P+1))
  exact h.symm

def phi6Nat (x : ℕ) : ℕ := x^2 - x + 1
def phi10Nat (x : ℕ) : ℕ := x^4 - x^3 + x^2 - x + 1
def familyANumerator (q p : ℕ) : ℕ := p * phi10Nat q + (p-1)^2 * phi6Nat q
def familyADenominator (q p : ℕ) : ℕ := phi10Nat q * phi6Nat p
def sgPairNumerator (ℓ : ℕ) : ℕ := (2*ℓ+1) * phi6Nat ℓ + (2*ℓ)^2
def sgPairDenominator (ℓ : ℕ) : ℕ := phi6Nat ℓ * phi6Nat (2*ℓ+1)

lemma phi6Nat_cast {x : ℕ} (hx : 1 ≤ x) :
    (phi6Nat x : ℚ) = (x:ℚ)^2 - x + 1 := by
  unfold phi6Nat
  have hle : x ≤ x^2 := by
    calc
      x = x * 1 := by ring
      _ ≤ x * x := Nat.mul_le_mul_left x hx
      _ = x^2 := by ring
  rw [Nat.cast_add, Nat.cast_sub hle]
  push_cast
  ring

lemma phi10Nat_cast {x : ℕ} (hx : 1 ≤ x) :
    (phi10Nat x : ℚ) = (x:ℚ)^4 - (x:ℚ)^3 + (x:ℚ)^2 - x + 1 := by
  unfold phi10Nat
  have h1 : x^3 ≤ x^4 := by
    calc
      x^3 = x^3 * 1 := by ring
      _ ≤ x^3 * x := Nat.mul_le_mul_left (x^3) hx
      _ = x^4 := by ring
  have hx2 : x ≤ x^2 := by
    calc
      x = x * 1 := by ring
      _ ≤ x * x := Nat.mul_le_mul_left x hx
      _ = x^2 := by ring
  have houter : x ≤ x^4 - x^3 + x^2 := by
    have hx2le : x^2 ≤ x^4 - x^3 + x^2 := Nat.le_add_left _ _
    exact hx2.trans hx2le
  rw [Nat.cast_add, Nat.cast_sub houter, Nat.cast_add, Nat.cast_sub h1]
  push_cast
  ring

lemma familyANumerator_cast {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    (familyANumerator q p : ℚ) =
      (p:ℚ) * ((q:ℚ)^4-(q:ℚ)^3+(q:ℚ)^2-(q:ℚ)+1) +
        ((p:ℚ)-1)^2 * ((q:ℚ)^2-(q:ℚ)+1) := by
  unfold familyANumerator
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    phi10Nat_cast hq.pos, phi6Nat_cast hq.pos]
  have hpred : ((p - 1 : ℕ) : ℚ) = (p:ℚ) - 1 := Nat.cast_sub hp.pos
  rw [hpred]

lemma familyADenominator_cast {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    (familyADenominator q p : ℚ) =
      ((q:ℚ)^4-(q:ℚ)^3+(q:ℚ)^2-(q:ℚ)+1) * ((p:ℚ)^2-(p:ℚ)+1) := by
  unfold familyADenominator
  rw [Nat.cast_mul, phi10Nat_cast hq.pos, phi6Nat_cast hp.pos]

lemma qConfigValue_nat_fraction {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    qConfigValue q p = (familyANumerator q p : ℚ) / (familyADenominator q p : ℚ) := by
  rw [qConfigValue_fraction hq hp, familyANumerator_cast hq hp,
    familyADenominator_cast hq hp]

lemma sgPairNumerator_cast {ℓ : ℕ}
    (hℓ : ℓ.Prime) (_hp : (2*ℓ+1).Prime) :
    (sgPairNumerator ℓ : ℚ) =
      ((2*ℓ+1:ℕ):ℚ) * ((ℓ:ℚ)^2-(ℓ:ℚ)+1) +
        (((2*ℓ+1:ℕ):ℚ)-1)^2 := by
  unfold sgPairNumerator
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, phi6Nat_cast hℓ.pos]
  push_cast
  ring

lemma sgPairDenominator_cast {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hp : (2*ℓ+1).Prime) :
    (sgPairDenominator ℓ : ℚ) =
      ((ℓ:ℚ)^2-(ℓ:ℚ)+1) * (((2*ℓ+1:ℕ):ℚ)^2-((2*ℓ+1:ℕ):ℚ)+1) := by
  unfold sgPairDenominator
  rw [Nat.cast_mul, phi6Nat_cast hℓ.pos, phi6Nat_cast hp.pos]

lemma sgConfigValue_pair_nat_fraction {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hp : (2*ℓ+1).Prime) :
    sgConfigValue ℓ (2*ℓ+1) = (sgPairNumerator ℓ : ℚ) / (sgPairDenominator ℓ : ℚ) := by
  rw [sgConfigValue_fraction hℓ hp, sgPairNumerator_cast hℓ hp,
    sgPairDenominator_cast hℓ hp]


/-- Sophie Germain pair values are strictly decreasing in the Sophie Germain
prime. -/
theorem sg_pair_strict_antitone {x y : ℕ}
    (hx : x.Prime) (hpx : (2*x+1).Prime)
    (hy : y.Prime) (hpy : (2*y+1).Prime) (hxy : x < y) :
    sgConfigValue y (2*y+1) < sgConfigValue x (2*x+1) := by
  have hx1y : x + 1 ≤ y := Nat.succ_le_of_lt hxy
  have hmono : sgPairCurve y ≤ sgPairCurve ((x+1:ℕ):ℚ) :=
    sgPairCurve_antitone (by omega) hx1y
  have hstep : sgPairCurve ((x+1:ℕ):ℚ) < sgPairCurve x :=
    sgPairCurve_succ_lt x hx.pos
  have hcurve : sgPairCurve y < sgPairCurve x := lt_of_le_of_lt hmono hstep
  have hxclosed : sgConfigValue x (2*x+1) = sgPairCurve x :=
    sgConfigValue_two_mul_add_one_closed_form hx hpx
  have hyclosed : sgConfigValue y (2*y+1) = sgPairCurve y :=
    sgConfigValue_two_mul_add_one_closed_form hy hpy
  rw [hxclosed, hyclosed]
  exact hcurve


/-! ### Modular input for the three-adic valuations -/

lemma phi6Nat_add (x : ℕ) : phi6Nat x + x = x^2 + 1 := by
  unfold phi6Nat
  cases x with
  | zero => norm_num
  | succ n =>
    have hle : n+1 ≤ (n+1)^2 := by
      calc
        n+1 = (n+1)*1 := by ring
        _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (by omega)
        _ = (n+1)^2 := by ring
    omega

lemma phi6Nat_zmod9_cast (x : ℕ) :
    (phi6Nat x : ZMod 9) = (x : ZMod 9)^2 - x + 1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod 9)) (phi6Nat_add x)
  simp only [Nat.cast_add, Nat.cast_pow] at h
  linear_combination h

lemma phi6Nat_zmod3_cast (x : ℕ) :
    (phi6Nat x : ZMod 3) = (x : ZMod 3)^2 - x + 1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod 3)) (phi6Nat_add x)
  simp only [Nat.cast_add, Nat.cast_pow] at h
  linear_combination h

lemma not_nine_dvd_phi6Nat (x : ℕ) : ¬ 9 ∣ phi6Nat x := by
  intro h
  have hz : (phi6Nat x : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [phi6Nat_zmod9_cast x] at hz
  have hall : ∀ x : ZMod 9, x^2 - x + 1 ≠ 0 := by decide
  exact hall x hz

lemma three_dvd_phi6Nat_of_mod_three {x : ℕ} (hx : x % 3 = 2) :
    3 ∣ phi6Nat x := by
  have hxz : (x : ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff' x 2 3).mpr (by simpa using hx)
  have hz : (phi6Nat x : ZMod 3) = 0 := by
    rw [phi6Nat_zmod3_cast, hxz]
    change (3 : ZMod 3) = 0
    exact (ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl 3)
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

lemma phi6Nat_pos (x : ℕ) : 0 < phi6Nat x := by
  unfold phi6Nat
  cases x with
  | zero => norm_num
  | succ n => omega

lemma phi10Nat_add (x : ℕ) : phi10Nat x + (x^3 + x) = x^4 + x^2 + 1 := by
  unfold phi10Nat
  cases x with
  | zero => norm_num
  | succ n =>
    have h1 : (n+1)^3 ≤ (n+1)^4 := by
      calc
        (n+1)^3 = (n+1)^3 * 1 := by ring
        _ ≤ (n+1)^3 * (n+1) := Nat.mul_le_mul_left _ (by omega)
        _ = (n+1)^4 := by ring
    have hx2 : n+1 ≤ (n+1)^2 := by
      calc
        n+1 = (n+1)*1 := by ring
        _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (by omega)
        _ = (n+1)^2 := by ring
    have houter : n+1 ≤ (n+1)^4 - (n+1)^3 + (n+1)^2 := by
      have hx2le : (n+1)^2 ≤ (n+1)^4 - (n+1)^3 + (n+1)^2 := Nat.le_add_left _ _
      exact hx2.trans hx2le
    omega

lemma phi10Nat_zmod3_cast (x : ℕ) :
    (phi10Nat x : ZMod 3) = (x : ZMod 3)^4 - x^3 + x^2 - x + 1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod 3)) (phi10Nat_add x)
  simp only [Nat.cast_add, Nat.cast_pow] at h
  linear_combination h

lemma not_three_dvd_phi10Nat (x : ℕ) : ¬ 3 ∣ phi10Nat x := by
  intro h
  have hz : (phi10Nat x : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [phi10Nat_zmod3_cast x] at hz
  have hall : ∀ x : ZMod 3, x^4 - x^3 + x^2 - x + 1 ≠ 0 := by decide
  exact hall x hz

lemma phi10Nat_pos (x : ℕ) : 0 < phi10Nat x := by
  unfold phi10Nat
  omega

lemma sg_prime_mod_three {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ)
    (hp : (2*ℓ+1).Prime) : ℓ % 3 = 2 := by
  have hnot0 : ℓ % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ ℓ := Nat.dvd_of_mod_eq_zero h0
    have hdiv := (Nat.Prime.dvd_iff_eq hℓ (by norm_num : 3 ≠ 1)).mp hdvd
    omega
  have hnot1 : ℓ % 3 ≠ 1 := by
    intro h1
    have hmod0 : (2*ℓ+1) % 3 = 0 := by omega
    have hdvd : 3 ∣ 2*ℓ+1 := Nat.dvd_of_mod_eq_zero hmod0
    have hdiv := (Nat.Prime.dvd_iff_eq hp (by norm_num : 3 ≠ 1)).mp hdvd
    omega
  omega

lemma two_mul_add_one_mod_three_of_sg {ℓ : ℕ} (h : ℓ % 3 = 2) :
    (2*ℓ+1) % 3 = 2 := by
  omega

lemma sgPairNumerator_zmod3_eq_one {ℓ : ℕ} (hx : ℓ % 3 = 2) :
    (sgPairNumerator ℓ : ZMod 3) = 1 := by
  have hxz : (ℓ : ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff' ℓ 2 3).mpr (by simpa using hx)
  unfold sgPairNumerator
  rw [Nat.cast_add, Nat.cast_mul, phi6Nat_zmod3_cast ℓ]
  push_cast
  rw [hxz]
  change (31 : ZMod 3) = 1
  exact (ZMod.natCast_eq_natCast_iff' 31 1 3).mpr (by norm_num)

lemma not_three_dvd_sgPairNumerator {ℓ : ℕ} (hx : ℓ % 3 = 2) :
    ¬ 3 ∣ sgPairNumerator ℓ := by
  intro hd
  have hz : (sgPairNumerator ℓ : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [sgPairNumerator_zmod3_eq_one hx] at hz
  exact one_ne_zero hz


/-! ### Three-adic valuations of the two exact fractions -/

lemma sgPairNumerator_pos (ℓ : ℕ) : 0 < sgPairNumerator ℓ := by
  unfold sgPairNumerator
  exact Nat.add_pos_left (Nat.mul_pos (by omega) (phi6Nat_pos ℓ)) _

lemma sgPairDenominator_pos (ℓ : ℕ) : 0 < sgPairDenominator ℓ := by
  unfold sgPairDenominator
  exact Nat.mul_pos (phi6Nat_pos ℓ) (phi6Nat_pos _)

lemma familyANumerator_pos {q p : ℕ} (hp : 0 < p) : 0 < familyANumerator q p := by
  unfold familyANumerator
  exact Nat.add_pos_left (Nat.mul_pos hp (phi10Nat_pos q)) _

lemma familyADenominator_pos (q p : ℕ) : 0 < familyADenominator q p := by
  unfold familyADenominator
  exact Nat.mul_pos (phi10Nat_pos q) (phi6Nat_pos p)

lemma multiplicity_three_phi6Nat_le_one (x : ℕ) :
    multiplicity 3 (phi6Nat x) ≤ 1 := by
  have hpos : phi6Nat x ≠ 0 := ne_of_gt (phi6Nat_pos x)
  by_contra hnot
  have h2le : 2 ≤ multiplicity 3 (phi6Nat x) := by omega
  have h9 : 3^2 ∣ phi6Nat x := (multiplicity_dvd_iff_le hpos).mpr h2le
  exact not_nine_dvd_phi6Nat x (by simpa using h9)

lemma multiplicity_three_phi6Nat_eq_one {x : ℕ} (hx : x % 3 = 2) :
    multiplicity 3 (phi6Nat x) = 1 := by
  have hpos : phi6Nat x ≠ 0 := ne_of_gt (phi6Nat_pos x)
  apply le_antisymm
  · exact multiplicity_three_phi6Nat_le_one x
  · have h3 : 3^1 ∣ phi6Nat x := by
      simpa using three_dvd_phi6Nat_of_mod_three hx
    exact (multiplicity_dvd_iff_le hpos).mp h3

lemma multiplicity_three_phi10Nat_eq_zero (x : ℕ) :
    multiplicity 3 (phi10Nat x) = 0 :=
  multiplicity_eq_zero_of_not_dvd (not_three_dvd_phi10Nat x)

lemma multiplicity_three_sgPairNumerator_eq_zero {ℓ : ℕ} (hx : ℓ % 3 = 2) :
    multiplicity 3 (sgPairNumerator ℓ) = 0 :=
  multiplicity_eq_zero_of_not_dvd (not_three_dvd_sgPairNumerator hx)

lemma multiplicity_three_sgPairDenominator_eq_two {ℓ : ℕ} (hx : ℓ % 3 = 2) :
    multiplicity 3 (sgPairDenominator ℓ) = 2 := by
  have hxp : (2*ℓ+1) % 3 = 2 := two_mul_add_one_mod_three_of_sg hx
  unfold sgPairDenominator
  rw [Nat.multiplicity_mul (ne_of_gt (phi6Nat_pos ℓ)) (ne_of_gt (phi6Nat_pos (2*ℓ+1))),
    multiplicity_three_phi6Nat_eq_one hx, multiplicity_three_phi6Nat_eq_one hxp]

lemma multiplicity_three_familyADenominator_le_one (q p : ℕ) :
    multiplicity 3 (familyADenominator q p) ≤ 1 := by
  unfold familyADenominator
  rw [Nat.multiplicity_mul (ne_of_gt (phi10Nat_pos q)) (ne_of_gt (phi6Nat_pos p)),
    multiplicity_three_phi10Nat_eq_zero q]
  simpa using multiplicity_three_phi6Nat_le_one p

lemma padicValRat_three_sgPair_eq_neg_two {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hp : (2*ℓ+1).Prime) :
    padicValRat 3 (sgConfigValue ℓ (2*ℓ+1)) = -2 := by
  have hmod : ℓ % 3 = 2 := sg_prime_mod_three hℓ h5 hp
  have hn0nat : sgPairNumerator ℓ ≠ 0 := ne_of_gt (sgPairNumerator_pos ℓ)
  have hd0nat : sgPairDenominator ℓ ≠ 0 := ne_of_gt (sgPairDenominator_pos ℓ)
  have hn0 : (sgPairNumerator ℓ : ℚ) ≠ 0 := by exact_mod_cast hn0nat
  have hd0 : (sgPairDenominator ℓ : ℚ) ≠ 0 := by exact_mod_cast hd0nat
  have hnumval : padicValRat 3 (sgPairNumerator ℓ : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_three_sgPairNumerator_eq_zero hmod]
    norm_num
  have hdenval : padicValRat 3 (sgPairDenominator ℓ : ℚ) = 2 := by
    rw [padicValRat.of_nat, multiplicity_three_sgPairDenominator_eq_two hmod]
    norm_num
  rw [sgConfigValue_pair_nat_fraction hℓ hp, padicValRat.div hn0 hd0,
    hnumval, hdenval]
  norm_num

lemma minus_one_le_padicValRat_three_familyA {q p : ℕ}
    (hq : q.Prime) (hp : p.Prime) :
    -1 ≤ padicValRat 3 (qConfigValue q p) := by
  have hn0nat : familyANumerator q p ≠ 0 := ne_of_gt (familyANumerator_pos hp.pos)
  have hd0nat : familyADenominator q p ≠ 0 := ne_of_gt (familyADenominator_pos q p)
  have hn0 : (familyANumerator q p : ℚ) ≠ 0 := by exact_mod_cast hn0nat
  have hd0 : (familyADenominator q p : ℚ) ≠ 0 := by exact_mod_cast hd0nat
  have hnumnonneg : 0 ≤ padicValRat 3 (familyANumerator q p : ℚ) := by
    rw [padicValRat.of_nat]
    exact Int.natCast_nonneg _
  have hdenle : padicValRat 3 (familyADenominator q p : ℚ) ≤ 1 := by
    rw [padicValRat.of_nat]
    exact_mod_cast multiplicity_three_familyADenominator_le_one q p
  rw [qConfigValue_nat_fraction hq hp, padicValRat.div hn0 hd0]
  omega

/-- A Sophie Germain pair value is never a family-A value.  The proof is
three-adic: the pair value has valuation exactly `-2`, while every family-A
value has valuation at least `-1`. -/
theorem familyA_ne_sg_pair {q p ℓ : ℕ}
    (hq : q.Prime) (_hq5 : 5 ≤ q) (hp : p.Prime) (_hdvd : q ∣ p - 1)
    (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (hpℓ : (2*ℓ+1).Prime) :
    qConfigValue q p ≠ sgConfigValue ℓ (2*ℓ+1) := by
  intro h
  have hA := minus_one_le_padicValRat_three_familyA hq hp
  have hS := padicValRat_three_sgPair_eq_neg_two hℓ hℓ5 hpℓ
  have hv := congrArg (padicValRat 3) h
  omega

end PsiQ2
