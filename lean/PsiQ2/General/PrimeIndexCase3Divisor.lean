import PsiQ2.General.PrimeIndex
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient

/-!
# A prime divisor in the exceptional prime-index case

Case (iii) of HLM Theorem 3.1 contains a hidden arithmetic divisibility
condition: the exponent `k` has multiplicative order greater than one modulo
`r`, and every prime divisor of that order divides both `r - 1` and the order
of the complement generator.  Inside the smallest-prime-`q` scope this yields
a prime `ℓ ≥ q` dividing `r - 1`.  This is the group-theoretic input needed by
the sharper v2 numerical hypothesis bundle.
-/

namespace PsiQ2

universe u

/-- Iterating the conjugation relation `y * b * y⁻¹ = b ^ k`. -/
lemma conj_iterate_apply_pow {G : Type u} [Group G] (y b : G) (k : ℕ)
    (h : y * b * y⁻¹ = b ^ k) :
    ∀ n : ℕ, y ^ n * b * (y ^ n)⁻¹ = b ^ (k ^ n)
  | 0 => by simp
  | n + 1 => by
      have ih := conj_iterate_apply_pow y b k h n
      calc
        y ^ (n + 1) * b * (y ^ (n + 1))⁻¹
            = y ^ n * (y * b * y⁻¹) * (y ^ n)⁻¹ := by
                rw [pow_succ]
                group
        _ = y ^ n * b ^ k * (y ^ n)⁻¹ := by rw [h]
        _ = (y ^ n * b * (y ^ n)⁻¹) ^ k := by
                change y ^ n * b ^ k * (y ^ n)⁻¹ = ((MulAut.conj (y ^ n)) b) ^ k
                rw [← map_pow]
                rfl
        _ = (b ^ (k ^ n)) ^ k := by rw [ih]
        _ = b ^ (k ^ (n + 1)) := by
                rw [← pow_mul, pow_succ]

/-- In case (iii), the nontrivial congruence exponent has a prime-order
divisor bounded below by the least prime divisor of the ambient group order. -/
theorem exists_prime_dvd_sub_one_of_primeIndexCase3
    {G : Type u} [Group G] [Fintype G] {q r : ℕ}
    (hrprime : r.Prime) (hqmin : (Fintype.card G).minFac = q)
    {P F : Subgroup G} (hcase : PrimeIndexCase3 r P F) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1 := by
  classical
  rcases hcase with ⟨_hPnorm, _hcomp, a, b, y, α, k, hsup, hyF, hα, hoa, hob,
    hoycop, hcomm, hinter, hya, hyb, hknot⟩
  have : NeZero r := ⟨hrprime.ne_zero⟩
  have hordconj : orderOf (y * b * y⁻¹) = r := by
    change orderOf ((MulAut.conj y) b) = r
    rw [MulEquiv.orderOf_eq]
    exact hob
  have hordbk : orderOf (b ^ k) = r := by
    rw [← hyb]
    exact hordconj
  have hcop : k.Coprime r := by
    rw [orderOf_pow, hob] at hordbk
    have hg_dvd : r.gcd k ∣ r := Nat.gcd_dvd_left r k
    rcases (Nat.dvd_prime hrprime).mp hg_dvd with hg1 | hgr
    · rw [Nat.coprime_comm]
      exact hg1
    · exfalso
      rw [hgr, Nat.div_self hrprime.pos] at hordbk
      exact hrprime.ne_one hordbk.symm
  let U : (ZMod r)ˣ := ZMod.unitOfCoprime k hcop
  have hU_ne_one : U ≠ 1 := by
    intro hU1
    have hcast : (k : ZMod r) = (1 : ℕ) := by
      have hv := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) hU1
      rw [ZMod.coe_unitOfCoprime] at hv
      simpa using hv
    exact hknot ((ZMod.natCast_eq_natCast_iff k 1 r).mp hcast)
  let n : ℕ := orderOf y
  have hiter := conj_iterate_apply_pow y b k hyb n
  have hyone : y ^ n = 1 := by
    dsimp [n]
    exact pow_orderOf_eq_one y
  have hb_eq : b ^ (k ^ n) = b ^ 1 := by
    rw [pow_one]
    rw [hyone] at hiter
    simpa using hiter.symm
  have hmod : k ^ n ≡ 1 [MOD r] := by
    have h := (pow_eq_pow_iff_modEq (x := b) (n := k ^ n) (m := 1)).mp hb_eq
    rwa [hob] at h
  have hUpow : U ^ n = 1 := by
    apply Units.ext
    have hcast : ((k ^ n : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff (k ^ n) 1 r).mpr hmod
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    simpa using hcast
  let t : ℕ := orderOf U
  have ht_dvd_n : t ∣ n := by
    dsimp [t]
    exact orderOf_dvd_iff_pow_eq_one.mpr hUpow
  have ht_ne_one : t ≠ 1 := by
    intro ht1
    have : orderOf U = 1 := by simpa [t] using ht1
    exact hU_ne_one (orderOf_eq_one_iff.mp this)
  have ht_gt_one : 1 < t := by
    have htpos : 0 < t := by
      dsimp [t]
      exact orderOf_pos U
    omega
  obtain ⟨ℓ, hℓprime, hℓdvd_t⟩ := Nat.exists_prime_and_dvd ht_ne_one
  have hℓdvd_n : ℓ ∣ n := hℓdvd_t.trans ht_dvd_n
  have hℓdvd_card : ℓ ∣ Fintype.card G := by
    have hny : n ∣ Fintype.card G := by
      dsimp [n]
      exact orderOf_dvd_card (x := y)
    exact hℓdvd_n.trans hny
  have hqle : q ≤ ℓ := by
    have h := Nat.minFac_le_of_dvd hℓprime.two_le hℓdvd_card
    rwa [hqmin] at h
  have ht_dvd_units : t ∣ Fintype.card (ZMod r)ˣ := by
    dsimp [t]
    exact orderOf_dvd_card (x := U)
  have ht_dvd_pred : t ∣ r - 1 := by
    rwa [ZMod.card_units_eq_totient r, Nat.totient_prime hrprime] at ht_dvd_units
  exact ⟨ℓ, hℓprime, hqle, hℓdvd_t.trans ht_dvd_pred⟩

end PsiQ2
