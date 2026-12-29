import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Nilpotent

/-!
# Invariant Sylow subgroups compatible with the fixed subgroup

A finite-group statement used by the cube obstruction (GT Brief 14, M1): if an
`r`-group `Z` acts by automorphisms on a finite group `M` whose order is prime
to `r`, then for every prime `ℓ` there is a `Z`-invariant Sylow `ℓ`-subgroup
`S` of `M` whose intersection with the fixed subgroup is a Sylow `ℓ`-subgroup
of the fixed subgroup.  Unconditional; no solvability hypothesis.
-/

namespace PsiQ2

open scoped Pointwise

/-- A Sylow subgroup of its own normalizer is a Sylow subgroup. -/
lemma isPGroup_maximal_of_sylow_normalizer {ℓ : ℕ} [Fact ℓ.Prime]
    {M : Type*} [Group M] [Finite M] (S : Subgroup M) (hS : IsPGroup ℓ S)
    (Q : Sylow ℓ (Subgroup.normalizer (S : Set M)))
    (hQ : (Q : Subgroup (Subgroup.normalizer (S : Set M))) =
      S.subgroupOf (Subgroup.normalizer (S : Set M))) :
    ∃ R : Sylow ℓ M, (R : Subgroup M) = S := by
  classical
  obtain ⟨R, hSR⟩ := hS.exists_le_sylow
  refine ⟨R, ?_⟩
  by_contra hne
  have hlt : S.subgroupOf (R : Subgroup M) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact hne (le_antisymm htop hSR)
  haveI : Group.IsNilpotent (R : Subgroup M) := R.isPGroup.isNilpotent
  have hgrow := Group.normalizerCondition_of_isNilpotent (G := (R : Subgroup M)) _ hlt
  obtain ⟨x, hxN, hxS⟩ := IsConcreteLE.exists_of_lt hgrow
  have hxnorm : (x : M) ∈ Subgroup.normalizer (S : Set M) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      have hhR : h ∈ (R : Subgroup M) := hSR hh
      exact (Subgroup.mem_normalizer_iff.mp hxN ⟨h, hhR⟩).mp hh
    · intro hh
      have hhR : h ∈ (R : Subgroup M) := by
        have hconj : (x : M) * h * (x : M)⁻¹ ∈ (R : Subgroup M) := hSR hh
        have h1 := (R : Subgroup M).mul_mem
          ((R : Subgroup M).mul_mem ((R : Subgroup M).inv_mem x.2) hconj) x.2
        simpa [mul_assoc] using h1
      exact (Subgroup.mem_normalizer_iff.mp hxN ⟨h, hhR⟩).mpr hh
  -- `R ∩ N` is an `ℓ`-subgroup of `N` containing the Sylow subgroup `S`
  have hRN : IsPGroup ℓ
      ((R : Subgroup M).subgroupOf (Subgroup.normalizer (S : Set M))) :=
    R.isPGroup.comap_of_injective (Subgroup.normalizer (S : Set M)).subtype
      (Subgroup.subtype_injective _)
  have hle : (Q : Subgroup (Subgroup.normalizer (S : Set M))) ≤
      (R : Subgroup M).subgroupOf (Subgroup.normalizer (S : Set M)) := by
    rw [hQ]
    exact fun y hy => hSR hy
  have heq := Q.maximal_isPGroup.eq_of_ge hRN hle
  have hxQ : (⟨(x : M), hxnorm⟩ : Subgroup.normalizer (S : Set M)) ∈
      (Q : Subgroup (Subgroup.normalizer (S : Set M))) := by
    rw [← heq]
    exact x.2
  rw [hQ] at hxQ
  exact hxS hxQ

/-- **M1.**  Let an `r`-group `Z` act by automorphisms on a finite group `M`
with `r ∤ |M|`, and let `ℓ` be a prime.  Then `M` has a `Z`-invariant Sylow
`ℓ`-subgroup `S` such that `S ∩ C_M(Z)` is a Sylow `ℓ`-subgroup of
`C_M(Z) = FixedPoints.subgroup Z M`. -/
theorem exists_invariant_sylow_compatible {r ℓ : ℕ} [Fact r.Prime] [Fact ℓ.Prime]
    {Z M : Type*} [Group Z] [Group M] [Finite M] [MulDistribMulAction Z M]
    (hZ : IsPGroup r Z) (hrM : ¬ r ∣ Nat.card M) :
    ∃ S : Sylow ℓ M,
      (∀ (z : Z), ∀ x ∈ (S : Subgroup M), z • x ∈ (S : Subgroup M)) ∧
      ∃ T : Sylow ℓ (FixedPoints.subgroup Z M),
        (T : Subgroup (FixedPoints.subgroup Z M)) =
          (S : Subgroup M).subgroupOf (FixedPoints.subgroup Z M) := by
  classical
  let C : Subgroup M := FixedPoints.subgroup Z M
  obtain ⟨T⟩ : Nonempty (Sylow ℓ C) := inferInstance
  let T₀ : Subgroup M := (T : Subgroup C).map C.subtype
  let 𝒮 : Set (Subgroup M) :=
    {S | IsPGroup ℓ S ∧ T₀ ≤ S ∧ ∀ (z : Z), ∀ x ∈ S, z • x ∈ S}
  have hT₀mem : T₀ ∈ 𝒮 := by
    refine ⟨T.isPGroup.map _, le_rfl, ?_⟩
    intro z x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    have hfix : z • C.subtype y = C.subtype y := y.2 z
    rw [hfix]
    exact Subgroup.mem_map_of_mem _ hy
  haveI : Finite (Subgroup M) :=
    Finite.of_injective (fun H : Subgroup M => (H : Set M)) SetLike.coe_injective
  obtain ⟨S, hSmax⟩ := (Set.toFinite 𝒮).exists_maximal ⟨T₀, hT₀mem⟩
  obtain ⟨hSp, hT₀S, hSinv⟩ := hSmax.prop
  let N : Subgroup M := Subgroup.normalizer (S : Set M)
  -- the normalizer is invariant
  have hconj : ∀ (z : Z) (n : M), n ∈ N → z • n ∈ N := by
    intro z n hn
    have key : ∀ (w : Z) (m : M), m ∈ N → ∀ h ∈ S, (w • m) * h * (w • m)⁻¹ ∈ S := by
      intro w m hm h hh
      have h1 : w⁻¹ • h ∈ S := hSinv w⁻¹ h hh
      have h2 := (Subgroup.mem_normalizer_iff.mp hm (w⁻¹ • h)).mp h1
      have h3 := hSinv w _ h2
      simpa [smul_mul', smul_inv'] using h3
    change z • n ∈ Subgroup.normalizer (S : Set M)
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · exact key z n hn h
    · intro hh
      have h1 := key z n⁻¹ (N.inv_mem hn) _ hh
      have h2 : (z • n⁻¹) * ((z • n) * h * (z • n)⁻¹) * (z • n⁻¹)⁻¹ = h := by
        rw [smul_inv']
        group
      rwa [h2] at h1
  letI : MulDistribMulAction Z N :=
    { smul := fun z n => ⟨z • (n : M), hconj z n n.2⟩
      one_smul := fun n => Subtype.ext (one_smul Z (n : M))
      mul_smul := fun a b n => Subtype.ext (mul_smul a b (n : M))
      smul_mul := fun z a b => Subtype.ext (smul_mul' z (a : M) (b : M))
      smul_one := fun z => Subtype.ext (smul_one z) }
  -- `Z` fixes a Sylow `ℓ`-subgroup of the normalizer
  have hcount : ¬ r ∣ Nat.card (Sylow ℓ N) := by
    intro h
    obtain ⟨Q₀⟩ : Nonempty (Sylow ℓ N) := inferInstance
    exact hrM (((h.trans Q₀.card_dvd_index).trans
      (Q₀ : Subgroup N).index_dvd_card).trans (Subgroup.card_subgroup_dvd_card N))
  obtain ⟨Q, hQfix⟩ := hZ.nonempty_fixed_point_of_prime_not_dvd_card (Sylow ℓ N) hcount
  have hSN : S ≤ N := Subgroup.le_normalizer
  haveI : (S.subgroupOf N).Normal := Subgroup.normal_in_normalizer
  have hSpN : IsPGroup ℓ (S.subgroupOf N) :=
    hSp.comap_of_injective N.subtype N.subtype_injective
  have hSQ : S.subgroupOf N ≤ (Q : Subgroup N) := hSpN.le_sylow_of_normal Q
  let Q' : Subgroup M := (Q : Subgroup N).map N.subtype
  have hSQ' : S ≤ Q' := by
    intro x hx
    exact Subgroup.mem_map.mpr ⟨⟨x, hSN hx⟩, hSQ hx, rfl⟩
  have hQ'mem : Q' ∈ 𝒮 := by
    refine ⟨Q.isPGroup.map _, hT₀S.trans hSQ', ?_⟩
    intro z x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    refine Subgroup.mem_map.mpr ⟨z • y, ?_, rfl⟩
    have h1 : z • y ∈ ((z • Q : Sylow ℓ N) : Subgroup N) := by
      rw [Sylow.pointwise_smul_def]
      exact Subgroup.smul_mem_pointwise_smul y z _ hy
    rwa [hQfix z] at h1
  have hQ'S : Q' ≤ S := hSmax.le_of_ge hQ'mem hSQ'
  have hQeq : (Q : Subgroup N) = S.subgroupOf N := by
    refine le_antisymm ?_ hSQ
    intro y hy
    exact hQ'S (Subgroup.mem_map_of_mem _ hy)
  obtain ⟨R, hR⟩ := isPGroup_maximal_of_sylow_normalizer S hSp Q hQeq
  have hRinv : ∀ (z : Z), ∀ x ∈ (R : Subgroup M), z • x ∈ (R : Subgroup M) := by
    rw [hR]
    exact hSinv
  refine ⟨R, hRinv, T, ?_⟩
  -- maximality of `T` in the fixed subgroup
  have hSC : IsPGroup ℓ ((R : Subgroup M).subgroupOf C) :=
    R.isPGroup.comap_of_injective C.subtype C.subtype_injective
  have hTle : (T : Subgroup C) ≤ (R : Subgroup M).subgroupOf C := by
    intro y hy
    rw [Subgroup.mem_subgroupOf, hR]
    exact hT₀S (Subgroup.mem_map_of_mem _ hy)
  exact (T.maximal_isPGroup.eq_of_ge hSC hTle).symm

end PsiQ2
