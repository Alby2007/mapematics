import PsiQ2.General.CompatibleSylow
import PsiQ2.General.NonNormalSylow

/-!
# The cube obstruction (GT Brief 14, M2)

If an `r`-group acts on a finite group `M` of order prime to `r`, then for
every prime `ℓ` the exact power `ℓ^j` of `ℓ` dividing the index of the fixed
subgroup is congruent to one modulo `r`.  For odd primes `ℓ < r` this forces
`j ≥ 3` when `j ≠ 0`.  Both statements are unconditional.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- **M2, action form.**  The exact `ℓ`-part of the index of the fixed
subgroup is congruent to one modulo `r`. -/
theorem ordProj_index_fixedPoints_modEq_one {r ℓ : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    {Z M : Type*} [Group Z] [Group M] [Finite M] [MulDistribMulAction Z M]
    (hZ : IsPGroup r Z) (hrM : ¬ r ∣ Nat.card M) :
    ℓ ^ (FixedPoints.subgroup Z M).index.factorization ℓ ≡ 1 [MOD r] := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let C : Subgroup M := FixedPoints.subgroup Z M
  obtain ⟨S, hSinv, T, hT⟩ :=
    exists_invariant_sylow_compatible (ℓ := ℓ) (M := M) hZ hrM
  letI : MulAction Z S :=
    { smul := fun z x => ⟨z • (x : M), hSinv z x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul Z (x : M))
      mul_smul := fun a b x => Subtype.ext (mul_smul a b (x : M)) }
  have hcongr : Nat.card S ≡ Nat.card (MulAction.fixedPoints Z S) [MOD r] :=
    hZ.card_modEq_card_fixedPoints S
  -- the fixed points of `S` are `S ∩ C`, that is, the Sylow subgroup `T` of `C`
  have hfix : Nat.card (MulAction.fixedPoints Z S) = Nat.card (T : Subgroup C) := by
    rw [hT]
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨((x : S) : M), fun z =>
          congrArg Subtype.val (x.2 z)⟩, (x : S).2⟩
        invFun := fun y => ⟨⟨((y : C) : M), y.2⟩, fun z =>
          Subtype.ext ((y : C).2 z)⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  have hcardS : Nat.card S = ℓ ^ (Nat.card M).factorization ℓ :=
    Sylow.card_eq_multiplicity S
  have hcardT : Nat.card (T : Subgroup C) = ℓ ^ (Nat.card C).factorization ℓ :=
    Sylow.card_eq_multiplicity T
  have hsplit : (Nat.card M).factorization ℓ =
      (Nat.card C).factorization ℓ + C.index.factorization ℓ := by
    rw [← C.card_mul_index, Nat.factorization_mul Nat.card_pos.ne'
      Subgroup.index_ne_zero_of_finite, Finsupp.add_apply]
  rw [hfix, hcardS, hcardT, hsplit, pow_add] at hcongr
  have hcop : r.Coprime (ℓ ^ (Nat.card C).factorization ℓ) := by
    rw [← hcardT]
    refine hr.coprime_iff_not_dvd.mpr fun h => hrM ?_
    exact (h.trans (T : Subgroup C).card_subgroup_dvd_card).trans
      C.card_subgroup_dvd_card
  refine Nat.ModEq.cancel_left_of_coprime (c := ℓ ^ (Nat.card C).factorization ℓ)
    hcop ?_
  rwa [mul_one]

/-- For odd primes `ℓ < r`, a congruence `ℓ^j ≡ 1 [MOD r]` with `j ≠ 0`
forces `j ≥ 3`. -/
lemma three_le_of_prime_pow_modEq_one {r ℓ j : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hℓr : ℓ < r) (hj : j ≠ 0) (hmod : ℓ ^ j ≡ 1 [MOD r]) :
    3 ≤ j := by
  have hℓodd : Odd ℓ := hℓ.odd_of_ne_two hℓ2
  have hℓ1 : 1 < ℓ := hℓ.one_lt
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have hdvd : r ∣ ℓ ^ j - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hℓ.pos)).mp hmod.symm
  have h1 : ¬ r ∣ ℓ - 1 := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  by_contra hlt
  have hj12 : j = 1 ∨ j = 2 := by omega
  rcases hj12 with rfl | rfl
  · rw [pow_one] at hdvd
    exact h1 hdvd
  · have hfac : ℓ ^ 2 - 1 = (ℓ + 1) * (ℓ - 1) := by
      simpa using Nat.sq_sub_sq ℓ 1
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h
    · -- `ℓ + 1` is even and `r` is odd, so `2r ∣ ℓ + 1`
      have h2 : 2 ∣ ℓ + 1 := by
        obtain ⟨k, hk⟩ := hℓodd
        exact ⟨k + 1, by omega⟩
      have hcop : Nat.Coprime 2 r := hrodd.coprime_two_left
      have h2r : 2 * r ∣ ℓ + 1 := hcop.mul_dvd_of_dvd_of_dvd h2 h
      have := Nat.le_of_dvd (by omega) h2r
      omega
    · exact h1 h

variable {G : Type u} [Group G] [Fintype G]

/-- **M2 in the Burnside-complement setting.**  For an `r`-power element `y`,
the exact `ℓ`-part of `t(y) = [M : C_M(y)]` is congruent to one modulo `r`. -/
theorem centralizerIn_zpowers_index_ordProj_modEq_one {r ℓ : ℕ} (hr : r.Prime)
    (hℓ : ℓ.Prime) (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    {y : G} (hy : ∃ i : ℕ, orderOf y = r ^ i) :
    ℓ ^ ((centralizerIn (Subgroup.zpowers y)
        ((MonoidHom.transferSylow P hNC).ker)).index.factorization ℓ) ≡ 1 [MOD r] := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let Z : Subgroup G := Subgroup.zpowers y
  letI : MulDistribMulAction Z M :=
    MulDistribMulAction.compHom M
      ((MulAut.conjNormal (G := G) (H := M)).comp Z.subtype)
  have hsmul : ∀ (z : Z) (m : M), ((z • m : M) : G) = (z : G) * (m : G) * (z : G)⁻¹ :=
    fun z m => MulAut.conjNormal_apply (z : G) m
  have hfixed : FixedPoints.subgroup Z M = centralizerIn Z M := by
    ext m
    rw [FixedPoints.mem_subgroup, mem_centralizerIn]
    refine forall_congr' fun z => ?_
    rw [Subtype.ext_iff, hsmul, mul_inv_eq_iff_eq_mul]
  have h := ordProj_index_fixedPoints_modEq_one (Z := Z) (M := M) hr hℓ
    (isPGroup_zpowers_of_primePower (G := G) hy)
    (MonoidHom.not_dvd_card_ker_transferSylow P hNC)
  rwa [hfixed] at h

/-- **The cube obstruction.**  In an odd-order group whose largest prime
divisor is `r`, every prime dividing `t(y)` divides it at least three times. -/
theorem three_le_factorization_centralizerIn_zpowers_index {r ℓ : ℕ} (hr : r.Prime)
    (hℓ : ℓ.Prime) (hodd : ¬ 2 ∣ Fintype.card G)
    (hmax : ∀ p, p.Prime → p ∣ Fintype.card G → p ≤ r)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    {y : G} (hy : ∃ i : ℕ, orderOf y = r ^ i)
    (hℓt : ℓ ∣ (centralizerIn (Subgroup.zpowers y)
        ((MonoidHom.transferSylow P hNC).ker)).index) :
    3 ≤ (centralizerIn (Subgroup.zpowers y)
        ((MonoidHom.transferSylow P hNC).ker)).index.factorization ℓ := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let t : ℕ := (centralizerIn (Subgroup.zpowers y) M).index
  have htM : t ∣ Nat.card M := Subgroup.index_dvd_card _
  have hℓM : ℓ ∣ Nat.card M := hℓt.trans htM
  have hℓG : ℓ ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact hℓM.trans M.card_subgroup_dvd_card
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    exact hodd hℓG
  have hℓr : ℓ < r := by
    refine lt_of_le_of_ne (hmax ℓ hℓ hℓG) ?_
    rintro rfl
    exact MonoidHom.not_dvd_card_ker_transferSylow P hNC hℓM
  have htne : t ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hj : t.factorization ℓ ≠ 0 :=
    (hℓ.factorization_pos_of_dvd htne hℓt).ne'
  exact three_le_of_prime_pow_modEq_one hr hℓ hℓ2 hℓr hj
    (centralizerIn_zpowers_index_ordProj_modEq_one (G := G) hr hℓ P hNC hy)

end PsiQ2
