import PsiQ2.SophieGermain.Conjecture
import PsiQ2.GeneralQ.Frontier

/-!
# The connection between `NT` and Sophie Germain primes

The congruence arguments in this file are stated with explicit hypotheses.
They do not assert that those hypotheses are provable in general.
-/

namespace PsiQ2

/-- Re-export of the Brief-27 universal-`NT` implication in the notation of
this track. -/
theorem sgInfinite_of_forall_NT
    (hall : ∀ q : ℕ, q.Prime → 5 ≤ q → NT q) : SGInfinite :=
  infinite_sophieGermain_of_forall_NT hall

/-- Under divisibility hypotheses killing the two explicit non-interval
alternatives, `NT q` forces a Sophie Germain prime in `(q, 2q)`. -/
theorem sg_interval_of_NT_of_three_dvd_two_mul_add_one {q : ℕ}
    (hq : 2 ≤ q) (hnt : NT q) (h3 : 3 ∣ 2 * q + 1)
    (h4comp : ¬ (4 * q + 1).Prime) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ q < ℓ ∧ ℓ < 2 * q ∧ (2 * ℓ + 1).Prime := by
  have hdouble : 3 ∣ 2 * (q + 2) := by
    obtain ⟨a, ha⟩ := h3
    use a + 1
    calc
      2 * (q + 2) = (2 * q + 1) + 3 := by ring
      _ = 3 * a + 3 := by rw [ha]
      _ = 3 * (a + 1) := by ring
  have h3q2 : 3 ∣ q + 2 :=
    (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 3 2)).mp hdouble
  rcases hnt with hsg | hextra
  · rcases hsg with hfirst | hrest
    · have h3prime : Nat.Prime 3 := by norm_num
      have heq := (Nat.prime_dvd_prime_iff_eq h3prime hfirst).mp h3
      omega
    · rcases hrest with hsecond | hinterval
      · exact False.elim (h4comp hsecond)
      · exact hinterval
  · obtain ⟨hq2prime, -⟩ := hextra
    have h3prime : Nat.Prime 3 := by norm_num
    have heq := (Nat.prime_dvd_prime_iff_eq h3prime hq2prime).mp h3q2
    omega

/-- Congruence modulo `3r` transports the first killing divisibility from the
representative `a` to every integer in the class. -/
theorem three_dvd_two_mul_add_one_of_modEq_three_mul {q a r : ℕ}
    (hmod : q ≡ a [MOD 3 * r]) (ha : 3 ∣ 2 * a + 1) :
    3 ∣ 2 * q + 1 := by
  have hq3 : q ≡ a [MOD 3] := Nat.ModEq.of_dvd (dvd_mul_right 3 r) hmod
  have hlinear : 2 * q + 1 ≡ 2 * a + 1 [MOD 3] :=
    (hq3.mul_left 2).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp
    (hlinear.trans (Nat.modEq_zero_iff_dvd.mpr ha))

/-- Congruence modulo `3r` transports the second killing divisibility from the
representative `a` to every integer in the class. -/
theorem dvd_four_mul_add_one_of_modEq_three_mul {q a r : ℕ}
    (hmod : q ≡ a [MOD 3 * r]) (ha : r ∣ 4 * a + 1) :
    r ∣ 4 * q + 1 := by
  have hrdvd : r ∣ 3 * r := dvd_mul_left r 3
  have hqr : q ≡ a [MOD r] := Nat.ModEq.of_dvd hrdvd hmod
  have hlinear : 4 * q + 1 ≡ 4 * a + 1 [MOD r] :=
    (hqr.mul_left 4).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp
    (hlinear.trans (Nat.modEq_zero_iff_dvd.mpr ha))

/-- The weakest congruence form of the `NT` argument.  If `NT` holds for
infinitely many primes in a class modulo `3r` whose representative makes
`3 ∣ 2a+1` and `r ∣ 4a+1`, then there are infinitely many Sophie Germain
primes. -/
theorem sgInfinite_of_NT_infinitely_often_mod_three_mul {r a : ℕ}
    (hr : 2 ≤ r) (h3a : 3 ∣ 2 * a + 1) (hra : r ∣ 4 * a + 1)
    (hinf : {q : ℕ | q.Prime ∧ NT q ∧ q ≡ a [MOD 3 * r]}.Infinite) :
    SGInfinite := by
  rw [SGInfinite, Set.infinite_iff_exists_gt]
  rw [Set.infinite_iff_exists_gt] at hinf
  intro n
  obtain ⟨q, hqmem, hqgt⟩ := hinf (max n (max 2 r))
  obtain ⟨- , hnt, hmod⟩ := hqmem
  have hq2 : 2 ≤ q := by
    have h2le : 2 ≤ max n (max 2 r) :=
      (le_max_left 2 r).trans (le_max_right n (max 2 r))
    exact h2le.trans hqgt.le
  have h3q : 3 ∣ 2 * q + 1 :=
    three_dvd_two_mul_add_one_of_modEq_three_mul hmod h3a
  have hrq : r ∣ 4 * q + 1 :=
    dvd_four_mul_add_one_of_modEq_three_mul hmod hra
  have hqgt_r : r < q := by
    have hrle : r ≤ max n (max 2 r) :=
      (le_max_right 2 r).trans (le_max_right n (max 2 r))
    exact lt_of_le_of_lt hrle hqgt
  have h4comp : ¬ (4 * q + 1).Prime := by
    intro hp
    have heq : r = 4 * q + 1 := (Nat.dvd_prime_two_le hp hr).mp hrq
    omega
  obtain ⟨ℓ, hℓprime, hqℓ, hℓlt, hpℓ⟩ :=
    sg_interval_of_NT_of_three_dvd_two_mul_add_one hq2 hnt h3q h4comp
  have hnq : n < q :=
    lt_of_le_of_lt (le_max_left n (max 2 r)) hqgt
  exact ⟨ℓ, ⟨hℓprime, hpℓ⟩, lt_trans hnq hqℓ⟩

/-- In particular, the residue class `q ≡ 1 (mod 15)` kills both explicit
non-interval alternatives. -/
theorem sgInfinite_of_NT_infinitely_often_mod_fifteen
    (hinf : {q : ℕ | q.Prime ∧ NT q ∧ q ≡ 1 [MOD 15]}.Infinite) :
    SGInfinite := by
  exact sgInfinite_of_NT_infinitely_often_mod_three_mul
    (r := 5) (a := 1) (by norm_num) (by norm_num) (by norm_num) hinf

/-- Directly stated weakening: it is enough for `NT` to hold infinitely often
on primes already known to satisfy the two killing congruence/compositeness
conditions. -/
theorem sgInfinite_of_NT_infinitely_often_in_class
    (hinf : {q : ℕ | q.Prime ∧ NT q ∧ 3 ∣ 2 * q + 1 ∧
      ¬ (4 * q + 1).Prime}.Infinite) :
    SGInfinite := by
  rw [SGInfinite, Set.infinite_iff_exists_gt]
  rw [Set.infinite_iff_exists_gt] at hinf
  intro n
  obtain ⟨q, hqmem, hqgt⟩ := hinf (max n 2)
  obtain ⟨- , hnt, h3q, h4comp⟩ := hqmem
  have hq2 : 2 ≤ q := by omega
  obtain ⟨ℓ, hℓprime, hqℓ, hℓlt, hpℓ⟩ :=
    sg_interval_of_NT_of_three_dvd_two_mul_add_one hq2 hnt h3q h4comp
  have hnq : n < q := lt_of_le_of_lt (le_max_left n 2) hqgt
  exact ⟨ℓ, ⟨hℓprime, hpℓ⟩, lt_trans hnq hqℓ⟩

end PsiQ2
