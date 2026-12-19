import PsiQ2.GeneralQ.ConfigMax

/-!
# Finite candidates for the general-`q` maximum

This module indexes the least family-A prime and proves that the maximum
configuration is either that family-A candidate or the least shape-B candidate
for one of the finitely many smaller progression indices.
-/

namespace PsiQ2

attribute [local instance] Classical.propDecidable

/-- The index of `q`: the least positive multiplier `k` for which
`2qk + 1` is prime. -/
lemma exists_primeIndex (q : ℕ) (hq : q ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (2 * q * k + 1).Prime := by
  let P : ℕ := leastPC1 (2 * q)
  have h2q : 2 * q ≠ 0 := by omega
  have hPprime : P.Prime := leastPC1_prime h2q
  have hdvd : 2 * q ∣ P - 1 := leastPC1_dvd_pred h2q
  obtain ⟨k, hk⟩ := hdvd
  have hPge2 : 2 ≤ P := hPprime.two_le
  have hkpos : 0 < k := by
    by_contra h0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    omega
  have hPform : P = 2 * q * k + 1 := by
    have hsub : P - 1 + 1 = P := Nat.sub_add_cancel (by omega : 1 ≤ P)
    calc
      P = P - 1 + 1 := hsub.symm
      _ = 2 * q * k + 1 := by rw [hk]
  refine ⟨k, hkpos, ?_⟩
  rw [← hPform]
  exact hPprime

/-- The least positive index `k` for which `2qk + 1` is prime. -/
def primeIndex (q : ℕ) : ℕ :=
  if hq : q = 0 then 0 else Nat.find (exists_primeIndex q hq)

lemma primeIndex_spec {q : ℕ} (hq : q ≠ 0) :
    0 < primeIndex q ∧ (2 * q * primeIndex q + 1).Prime ∧
      ∀ j : ℕ, 0 < j → (2 * q * j + 1).Prime → primeIndex q ≤ j := by
  unfold primeIndex
  rw [dif_neg hq]
  have hspec := Nat.find_spec (exists_primeIndex q hq)
  refine ⟨hspec.1, hspec.2, ?_⟩
  intro j hj hp
  exact Nat.find_min' (exists_primeIndex q hq) ⟨hj, hp⟩

lemma primeIndex_pos {q : ℕ} (hq : q ≠ 0) : 0 < primeIndex q :=
  (primeIndex_spec hq).1

lemma primeIndex_prime {q : ℕ} (hq : q ≠ 0) :
    (2 * q * primeIndex q + 1).Prime :=
  (primeIndex_spec hq).2.1

lemma primeIndex_le_of_prime {q j : ℕ} (hq : q ≠ 0)
    (hj : 0 < j) (hp : (2 * q * j + 1).Prime) :
    primeIndex q ≤ j :=
  (primeIndex_spec hq).2.2 j hj hp

/-- The least family-A prime for `q`. -/
def familyAPrime (q : ℕ) : ℕ := 2 * q * primeIndex q + 1

lemma familyAPrime_prime {q : ℕ} (hq : q ≠ 0) : (familyAPrime q).Prime := by
  unfold familyAPrime
  exact primeIndex_prime hq

lemma familyAPrime_dvd_pred_two_mul {q : ℕ} (hq : q ≠ 0) :
    2 * q ∣ familyAPrime q - 1 := by
  unfold familyAPrime
  use primeIndex q
  omega

lemma familyAPrime_dvd_pred {q : ℕ} (hq : q ≠ 0) :
    q ∣ familyAPrime q - 1 := by
  have h2 := familyAPrime_dvd_pred_two_mul hq
  have hq2 : q * 2 ∣ familyAPrime q - 1 := by
    rwa [mul_comm 2 q] at h2
  exact (dvd_mul_right q 2).trans hq2

lemma familyAPrime_le_of_prime_two_mul {q j : ℕ} (hq : q ≠ 0)
    (hj : 0 < j) (hp : (2 * q * j + 1).Prime) :
    familyAPrime q ≤ 2 * q * j + 1 := by
  have hki := primeIndex_le_of_prime hq hj hp
  unfold familyAPrime
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hki) 1

/-- The inverse cyclic weight at `ℓ` is strictly below the family-A weight at
any smaller prime `q`. -/
lemma inv_psiC_lt_q_z_of_prime_lt {q ℓ : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hqℓ : q < ℓ) :
    (1 : ℚ) / psiC ℓ < (psiC q : ℚ) / psiC (q ^ 2) := by
  have hℓpos : (0 : ℚ) < psiC ℓ := by exact_mod_cast psiC_pos hℓ.ne_zero
  have hq2pos : (0 : ℚ) < psiC (q ^ 2) := by
    exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
  rw [div_lt_div_iff₀ hℓpos hq2pos]
  rw [psiC_prime_rat hℓ, psiC_prime_rat hq, psiC_prime_sq_rat hq]
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hqℓQ : (q : ℚ) < ℓ := by exact_mod_cast hqℓ
  have hq1ℓnat : q + 1 ≤ ℓ := Nat.succ_le_of_lt hqℓ
  have hq1ℓQ : (q : ℚ) + 1 ≤ ℓ := by exact_mod_cast hq1ℓnat
  have hstep0 : 0 ≤ ((ℓ : ℚ) - (q + 1)) * ((ℓ : ℚ) + q) := by
    exact mul_nonneg (sub_nonneg.mpr (by linarith)) (add_nonneg (by linarith) hqQ.le)
  have hfac : ((ℓ : ℚ) ^ 2 - ℓ + 1) - (((q : ℚ) + 1) ^ 2 - (q + 1) + 1) =
      ((ℓ : ℚ) - (q + 1)) * ((ℓ : ℚ) + q) := by ring
  have hfmono : ((q : ℚ) + 1) ^ 2 - (q + 1) + 1 ≤ (ℓ : ℚ) ^ 2 - ℓ + 1 := by
    nlinarith
  have hqApos : 0 ≤ (q : ℚ) ^ 2 - q + 1 := by nlinarith
  have hprodge : ((q : ℚ) ^ 2 - q + 1) * (((q : ℚ) + 1) ^ 2 - (q + 1) + 1) ≤
      ((q : ℚ) ^ 2 - q + 1) * ((ℓ : ℚ) ^ 2 - ℓ + 1) :=
    mul_le_mul_of_nonneg_left hfmono hqApos
  have hbase : ((q : ℚ) + 1) ^ 2 - (q + 1) + 1 = (q : ℚ) ^ 2 + q + 1 := by ring
  have hprodid : ((q : ℚ) ^ 2 - q + 1) * ((q : ℚ) ^ 2 + q + 1) =
      (q : ℚ) ^ 4 + q ^ 2 + 1 := by ring
  have hq3pos : 0 < (q : ℚ) ^ 3 := pow_pos hqQ 3
  have hnumlt : (q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1 < q ^ 4 + q ^ 2 + 1 := by
    nlinarith
  rw [hbase, hprodid] at hprodge
  nlinarith

/-- If `p' ≥ p`, no shape-B value at `(ℓ, p')` can reach the shape-A value at
`(q, p)`: its cyclic drop is already strictly smaller and its `u` weight is no
larger. -/
theorem sgConfigValue_lt_qConfigValue_of_le {q ℓ p p' : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hqℓ : q < ℓ)
    (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≤ p') :
    sgConfigValue ℓ p' < qConfigValue q p := by
  rw [sgConfigValue, qConfigValue]
  have hu : u p' 1 ≤ u p 1 := u_prime_one_antitone hp hp' hpp'
  have hz : (1 : ℚ) / psiC ℓ < (psiC q : ℚ) / psiC (q ^ 2) :=
    inv_psiC_lt_q_z_of_prime_lt hq hℓ hqℓ
  have huBlt : u p' 1 < 1 := sg_u_prime_one_lt_one hp'
  have huA1 : u p 1 ≤ 1 := u_le_one hp (by norm_num)
  have hzA1 : (psiC q : ℚ) / psiC (q ^ 2) < 1 := sg_zmax_lt_one hq
  set uA : ℚ := u p 1
  set uB : ℚ := u p' 1
  set zA : ℚ := (psiC q : ℚ) / psiC (q ^ 2)
  set zB : ℚ := (1 : ℚ) / psiC ℓ
  rw [show (1 - uB) / (psiC ℓ : ℚ) = (1 - uB) * zB by
    dsimp [zB]
    rw [div_eq_mul_inv, one_div]]
  change (1 - uB) * zB + uB < (1 - uA) * zA + uA
  have hfirst : 0 < (1 - uB) * (zA - zB) := by
    exact mul_pos (sub_pos.mpr huBlt) (sub_pos.mpr hz)
  have hsecond : 0 ≤ (uA - uB) * (1 - zA) := by
    exact mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hzA1.le)
  have hdiff : ((1 - uA) * zA + uA) - ((1 - uB) * zB + uB) =
      (1 - uB) * (zA - zB) + (uA - uB) * (1 - zA) := by ring
  nlinarith


/-- If an odd prime `r` divides `p - 1` for an odd prime `p`, the multiplier is
necessarily even.  This is the parity observation behind the `2jr + 1` index
parametrization. -/
lemma exists_eq_two_mul_mul_add_one_of_odd_prime_dvd_pred {r p : ℕ}
    (hrprime : r.Prime) (hrne2 : r ≠ 2) (hp : p.Prime) (hdvd : r ∣ p - 1) :
    ∃ j : ℕ, p = 2 * r * j + 1 := by
  have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
  have hpne2 : p ≠ 2 := by
    intro hp2
    subst p
    exact hrprime.not_dvd_one hdvd
  have hpodd : Odd p := hp.odd_of_ne_two hpne2
  obtain ⟨t, ht⟩ := hpodd
  have hpeven : Even (p - 1) := by
    use t
    omega
  obtain ⟨m, hm⟩ := hdvd
  have hmpos : 0 < m := by
    by_contra h0
    have hmz : m = 0 := by omega
    rw [hmz, mul_zero] at hm
    have hp1 : p ≤ 1 := by omega
    exact (not_lt_of_ge hp1) hp.one_lt
  have hmeven : Even m := by
    by_contra hnot
    have hmodd : Odd m := Nat.not_even_iff_odd.mp hnot
    have hprododd : Odd (r * m) := Nat.odd_mul.mpr ⟨hrodd, hmodd⟩
    have hm1odd : Odd (p - 1) := by
      rw [hm]
      exact hprododd
    exact (Nat.not_even_iff_odd.mpr hm1odd) hpeven
  have h2m : 2 ∣ m := even_iff_two_dvd.mp hmeven
  obtain ⟨j, hj⟩ := h2m
  have hm1 : p - 1 = 2 * r * j := by
    calc
      p - 1 = r * m := hm
      _ = r * (2 * j) := by rw [hj]
      _ = 2 * r * j := by ac_rfl
  refine ⟨j, ?_⟩
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
  calc
    p = p - 1 + 1 := hsub.symm
    _ = 2 * r * j + 1 := by rw [hm1]

/-- The inverse cyclic weight is antitone in a prime acting modulus. -/
lemma inv_psiC_prime_antitone {x y : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hxy : x ≤ y) :
    (1 : ℚ) / psiC y ≤ 1 / psiC x := by
  have hxpos : (0 : ℚ) < psiC x := by exact_mod_cast psiC_pos hx.ne_zero
  have hxyQ : (x : ℚ) ≤ y := by exact_mod_cast hxy
  have hx1 : (1 : ℚ) ≤ x := by exact_mod_cast hx.one_lt.le
  have hdiffnonneg : 0 ≤ ((y : ℚ) - x) * ((y : ℚ) + x - 1) := by
    exact mul_nonneg (sub_nonneg.mpr hxyQ) (by linarith)
  have hdiff : ((y : ℚ) ^ 2 - y + 1) - ((x : ℚ) ^ 2 - x + 1) =
      ((y : ℚ) - x) * ((y : ℚ) + x - 1) := by ring
  have hpsi : (psiC x : ℚ) ≤ psiC y := by
    rw [psiC_prime_rat hx, psiC_prime_rat hy]
    nlinarith
  exact one_div_le_one_div_of_le hxpos hpsi

/-- Along the arithmetic progression `p = 2jℓ + 1`, the shape-B value is
antitone in `ℓ`: both its `u` coordinate and its cyclic drop decrease. -/
lemma sgConfigValue_two_mul_antitone_in_ell {j x y : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hxy : x ≤ y)
    (hpx : (2 * x * j + 1).Prime) (hpy : (2 * y * j + 1).Prime) :
    sgConfigValue y (2 * y * j + 1) ≤ sgConfigValue x (2 * x * j + 1) := by
  rw [sgConfigValue, sgConfigValue]
  have h2x : 2 * x ≤ 2 * y := Nat.mul_le_mul_left 2 hxy
  have hple : 2 * x * j + 1 ≤ 2 * y * j + 1 := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_right j h2x) 1
  have hu : u (2 * y * j + 1) 1 ≤ u (2 * x * j + 1) 1 :=
    u_prime_one_antitone hpx hpy hple
  have hz : (1 : ℚ) / psiC y ≤ 1 / psiC x := inv_psiC_prime_antitone hx hy hxy
  have hu1 : u (2 * y * j + 1) 1 ≤ 1 := u_le_one hpy (by norm_num)
  have hz1 : (1 : ℚ) / psiC x ≤ 1 := (inv_psiC_prime_lt_one hx).le
  set ux : ℚ := u (2 * x * j + 1) 1
  set uy : ℚ := u (2 * y * j + 1) 1
  set zx : ℚ := (1 : ℚ) / psiC x
  set zy : ℚ := (1 : ℚ) / psiC y
  rw [show (1 - uy) / (psiC y : ℚ) = (1 - uy) * zy by
    dsimp [zy]
    rw [div_eq_mul_inv, one_div],
    show (1 - ux) / (psiC x : ℚ) = (1 - ux) * zx by
    dsimp [zx]
    rw [div_eq_mul_inv, one_div]]
  exact linear_combination_le_corner hu hu1 hz hz1


/-- A competing shape-B candidate at progression index `j`: `ℓ` is prime,
larger than `q`, the paired prime `2jℓ + 1` exists, and that paired prime is
small enough to compete with family A. -/
def IsFamilyBCandidateWitness (q j ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ q < ℓ ∧ (2 * ℓ * j + 1).Prime ∧
    2 * ℓ * j + 1 < familyAPrime q

/-- The least competing shape-B acting prime at progression index `j`, or zero
when no such prime exists. -/
noncomputable def leastFamilyBPrime (q j : ℕ) : ℕ :=
  if h : ∃ ℓ : ℕ, IsFamilyBCandidateWitness q j ℓ then Nat.find h else 0

lemma leastFamilyBPrime_spec_of_exists {q j : ℕ}
    (h : ∃ ℓ : ℕ, IsFamilyBCandidateWitness q j ℓ) :
    IsFamilyBCandidateWitness q j (leastFamilyBPrime q j) := by
  classical
  unfold leastFamilyBPrime
  rw [dif_pos h]
  exact Nat.find_spec h

lemma leastFamilyBPrime_le_of_witness {q j ℓ : ℕ}
    (hℓ : IsFamilyBCandidateWitness q j ℓ) :
    leastFamilyBPrime q j ≤ ℓ := by
  classical
  have hexists : ∃ x : ℕ, IsFamilyBCandidateWitness q j x := ⟨ℓ, hℓ⟩
  unfold leastFamilyBPrime
  rw [dif_pos hexists]
  exact Nat.find_min' hexists hℓ


/-- The progression index of a competing shape-B candidate is strictly below
the family-A index. -/
lemma index_lt_of_familyBCandidate {q j ℓ : ℕ}
    (hq : q.Prime) (hkpos : 0 < primeIndex q) (hqℓ : q < ℓ) (hjpos : 0 < j)
    (hlt : 2 * ℓ * j + 1 < familyAPrime q) :
    j < primeIndex q := by
  by_contra hnot
  have hkj : primeIndex q ≤ j := Nat.le_of_not_lt hnot
  have h1 : q * primeIndex q < ℓ * primeIndex q :=
    Nat.mul_lt_mul_of_pos_right hqℓ hkpos
  have h2 : ℓ * primeIndex q ≤ ℓ * j := Nat.mul_le_mul_left _ hkj
  have h3 : q * primeIndex q < ℓ * j := lt_of_lt_of_le h1 h2
  have h4 : 2 * (q * primeIndex q) < 2 * (ℓ * j) :=
    Nat.mul_lt_mul_of_pos_left h3 (by norm_num)
  have h5 : 2 * q * primeIndex q < 2 * ℓ * j := by
    ring_nf at h4 ⊢
    exact h4
  unfold familyAPrime at hlt
  omega


/-- Finite candidate form of the configuration maximum.  If family B supplies
the maximum, the acting prime displayed here is the least possible prime for
its progression index `j`; hence there are at most `primeIndex q` explicit
candidates in total. -/
theorem configMax_eq_candidates {q : ℕ} {c : ℚ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hc : IsConfigMax q c) :
    c = qConfigValue q (familyAPrime q) ∨
      ∃ j ℓ : ℕ, 0 < j ∧ j < primeIndex q ∧
        IsFamilyBCandidateWitness q j ℓ ∧
        (∀ ℓ' : ℕ, IsFamilyBCandidateWitness q j ℓ' → ℓ ≤ ℓ') ∧
        c = sgConfigValue ℓ (2 * ℓ * j + 1) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hpA : (familyAPrime q).Prime := familyAPrime_prime hq0
  have hdvdA : q ∣ familyAPrime q - 1 := familyAPrime_dvd_pred hq0
  have hAconf : IsGeneralQConfigurationValue q
      (qConfigValue q (familyAPrime q)) :=
    Or.inl ⟨familyAPrime q, hpA, hdvdA, rfl⟩
  have hkpos : 0 < primeIndex q := primeIndex_pos hq0
  rcases hc.1 with hvA | hvB
  · obtain ⟨p, hp, hdvd, rfl⟩ := hvA
    have hAle : qConfigValue q (familyAPrime q) ≤ qConfigValue q p :=
      hc.2 _ hAconf
    obtain ⟨j, hform⟩ :=
      exists_eq_two_mul_mul_add_one_of_odd_prime_dvd_pred hq hqodd hp hdvd
    have hjpos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0] at hform
      have hp_eq1 : p = 1 := by
        simpa using hform
      have hpgt : 1 < p := hp.one_lt
      omega
    have hpj : (2 * q * j + 1).Prime := by
      rw [← hform]
      exact hp
    have hpAle : familyAPrime q ≤ p := by
      rw [hform]
      exact familyAPrime_le_of_prime_two_mul hq0 hjpos hpj
    have hmono : qConfigValue q p ≤ qConfigValue q (familyAPrime q) :=
      qConfigValue_antitone_in_prime hq hpA hp hpAle
    exact Or.inl (le_antisymm hmono hAle)
  · obtain ⟨ℓ, p, hℓ, hqℓ, hp, hdvd, rfl⟩ := hvB
    have hAle : qConfigValue q (familyAPrime q) ≤ sgConfigValue ℓ p :=
      hc.2 _ hAconf
    by_cases hlarge : familyAPrime q ≤ p
    · have hlt : sgConfigValue ℓ p < qConfigValue q (familyAPrime q) :=
        sgConfigValue_lt_qConfigValue_of_le hq hℓ hqℓ hpA hp hlarge
      exact False.elim ((not_lt_of_ge hAle) hlt)
    · have hsmall : p < familyAPrime q := Nat.lt_of_not_ge hlarge
      have hq3 : 3 ≤ q := by
        have hq2ge : 2 ≤ q := hq.two_le
        omega
      have hℓne2 : ℓ ≠ 2 := by omega
      obtain ⟨j, hform⟩ :=
        exists_eq_two_mul_mul_add_one_of_odd_prime_dvd_pred hℓ hℓne2 hp hdvd
      subst p
      have hjpos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        have hval1 : 2 * ℓ * j + 1 = 1 := by
          simp [hj0]
        have hgt := hp.one_lt
        rw [hval1] at hgt
        omega
      have hjk : j < primeIndex q :=
        index_lt_of_familyBCandidate hq hkpos hqℓ hjpos hsmall
      have hwitness : IsFamilyBCandidateWitness q j ℓ :=
        ⟨hℓ, hqℓ, hp, hsmall⟩
      have hexists : ∃ x : ℕ, IsFamilyBCandidateWitness q j x := ⟨ℓ, hwitness⟩
      let L : ℕ := leastFamilyBPrime q j
      have hLspec : IsFamilyBCandidateWitness q j L := by
        dsimp [L]
        exact leastFamilyBPrime_spec_of_exists hexists
      have hLle : L ≤ ℓ := by
        dsimp [L]
        exact leastFamilyBPrime_le_of_witness hwitness
      obtain ⟨hLprime, hqL, hpL, hpltA⟩ := hLspec
      have hdvdL : L ∣ 2 * L * j + 1 - 1 := by
        use 2 * j
        calc
          2 * L * j + 1 - 1 = 2 * L * j := by omega
          _ = L * (2 * j) := by ac_rfl
      have hBconf : IsGeneralQConfigurationValue q
          (sgConfigValue L (2 * L * j + 1)) :=
        Or.inr ⟨L, 2 * L * j + 1, hLprime, hqL, hpL, hdvdL, rfl⟩
      have hBle : sgConfigValue L (2 * L * j + 1) ≤
          sgConfigValue ℓ (2 * ℓ * j + 1) :=
        hc.2 _ hBconf
      have hmono : sgConfigValue ℓ (2 * ℓ * j + 1) ≤
          sgConfigValue L (2 * L * j + 1) :=
        sgConfigValue_two_mul_antitone_in_ell hLprime hℓ hLle hpL hp
      refine Or.inr ⟨j, L, hjpos, hjk, ⟨hLprime, hqL, hpL, hpltA⟩, ?_, ?_⟩
      · intro ℓ' hℓ'
        dsimp [L]
        exact leastFamilyBPrime_le_of_witness hℓ'
      · exact le_antisymm hmono hBle


/-- In the Sophie Germain index case `k = 1`, family A is the strict unique
winner: every shape-B configuration is strictly below it. -/
theorem configMax_eq_familyA_of_sophieGermain {q : ℕ} {c : ℚ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hk : primeIndex q = 1)
    (hc : IsConfigMax q c) :
    c = qConfigValue q (2 * q + 1) ∧
      ∀ ℓ p : ℕ, ℓ.Prime → q < ℓ → p.Prime → ℓ ∣ p - 1 →
        sgConfigValue ℓ p < c := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hfamilyA : familyAPrime q = 2 * q + 1 := by
    unfold familyAPrime
    rw [hk]
    ring
  have hcand := configMax_eq_candidates hq hqodd hc
  have hcA0 : c = qConfigValue q (familyAPrime q) := by
    rcases hcand with hA | hB
    · exact hA
    · obtain ⟨j, ℓ, hjpos, hjk, hw, hmin, hceq⟩ := hB
      rw [hk] at hjk
      omega
  have hcA : c = qConfigValue q (2 * q + 1) := by
    rwa [hfamilyA] at hcA0
  refine ⟨hcA, ?_⟩
  intro ℓ p hℓ hqℓ hp hdvd
  have hpA0 : (familyAPrime q).Prime := familyAPrime_prime hq0
  by_cases hlarge : familyAPrime q ≤ p
  · have hlt : sgConfigValue ℓ p < qConfigValue q (familyAPrime q) :=
      sgConfigValue_lt_qConfigValue_of_le hq hℓ hqℓ hpA0 hp hlarge
    rw [hcA0]
    exact hlt
  · have hsmall : p < familyAPrime q := Nat.lt_of_not_ge hlarge
    have hq3 : 3 ≤ q := by
      have hq2ge : 2 ≤ q := hq.two_le
      omega
    have hℓne2 : ℓ ≠ 2 := by omega
    obtain ⟨j, hform⟩ :=
      exists_eq_two_mul_mul_add_one_of_odd_prime_dvd_pred hℓ hℓne2 hp hdvd
    subst p
    have hjpos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      have hval1 : 2 * ℓ * j + 1 = 1 := by
        simp [hj0]
      have hgt := hp.one_lt
      rw [hval1] at hgt
      omega
    have hkpos : 0 < primeIndex q := primeIndex_pos hq0
    have hjk : j < primeIndex q :=
      index_lt_of_familyBCandidate hq hkpos hqℓ hjpos hsmall
    rw [hk] at hjk
    omega

end PsiQ2
