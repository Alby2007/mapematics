import PsiQ2.General.Supersolvable
import PsiQ2.GeneralQ.InvSqStep

/-!
# Supersolvability from `1/q² ≤ ψ′(G)` (GT Brief 16, S6)

A group of odd order with smallest prime divisor `q` and `ψ′(G) ≥ 1/q²` is
supersolvable.  The proof is one strong induction on `|G|` from the steps S4
and S5 of `GeneralQ/InvSqStep.lean`; it does not use the structure theorem of
`GeneralQ/StructureInvSq.lean`.  Unconditional.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- If `x` and `y` commute and have coprime orders, `x` is a power of `x * y`. -/
lemma mem_zpowers_mul_of_commute_of_coprime {G : Type u} [Group G] {x y : G}
    (hxy : Commute x y) (hcop : (orderOf y).Coprime (orderOf x)) :
    x ∈ Subgroup.zpowers (x * y) := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  have h : ((x * y) ^ orderOf y) ^ m = x := by
    rw [hxy.mul_pow, pow_orderOf_eq_one, mul_one, hm]
  have hmem : ((x * y) ^ orderOf y) ^ m ∈ Subgroup.zpowers (x * y) :=
    Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _
  rwa [h] at hmem

/-- The exceptional case of the prime-index theorem is supersolvable: `⟨b⟩` is
normal and the quotient by it is cyclic. -/
theorem IsSupersolvable.of_primeIndexCase3 {G : Type u} [Group G] [Finite G] {r : ℕ}
    {P K : Subgroup G} (h : PrimeIndexCase3 r P K) : IsSupersolvable G := by
  obtain ⟨-, hcomp, a, b, y, α, k, hP, hK, -, ha, -, hy, hab, -, hya, hyb, -⟩ := h
  have hyb' : ∀ c ∈ Subgroup.zpowers b, y * c * y⁻¹ ∈ Subgroup.zpowers b := by
    intro c hc
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
    rw [← conj_zpow, hyb]
    exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers b) k) m
  have hyn : ∀ n : ℕ, ∀ c ∈ Subgroup.zpowers b, y ^ n * c * (y ^ n)⁻¹ ∈ Subgroup.zpowers b := by
    intro n
    induction n with
    | zero =>
      intro c hc
      simpa using hc
    | succ n ih =>
      intro c hc
      have h := ih _ (hyb' c hc)
      have heq : y ^ (n + 1) * c * (y ^ (n + 1))⁻¹ = y ^ n * (y * c * y⁻¹) * (y ^ n)⁻¹ := by
        rw [pow_succ]
        group
      rwa [heq]
  have hPb : ∀ p ∈ P, Commute p b := by
    have hle : P ≤ Subgroup.centralizer {b} := by
      rw [← hP, sup_le_iff, Subgroup.zpowers_le, Subgroup.zpowers_le,
        Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
      exact ⟨hab.eq, rfl⟩
    exact fun p hp => Subgroup.mem_centralizer_singleton_iff.mp (hle hp)
  have hnorm : (Subgroup.zpowers b).Normal := by
    refine ⟨fun c hc g => ?_⟩
    obtain ⟨⟨p, f⟩, hpf⟩ := hcomp.2 g
    have hg : (p : G) * (f : G) = g := hpf
    have hf : (f : G) ∈ Subgroup.zpowers y := hK ▸ f.2
    obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite y).mem_powers_iff_mem_zpowers.mpr hf
    have hn' : y ^ n = (f : G) := hn
    have hmem := hyn n c hc
    rw [hn'] at hmem
    have hpc : Commute (p : G) ((f : G) * c * (f : G)⁻¹) := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      rw [← hm]
      exact (hPb p p.2).zpow_right m
    have heq : g * c * g⁻¹ = (f : G) * c * (f : G)⁻¹ := by
      rw [← hg]
      calc (p : G) * (f : G) * c * ((p : G) * (f : G))⁻¹
          = (p : G) * ((f : G) * c * (f : G)⁻¹) * (p : G)⁻¹ := by group
        _ = (f : G) * c * (f : G)⁻¹ := by rw [hpc.eq, mul_inv_cancel_right]
    rwa [heq]
  have hay : Commute a y := (mul_inv_eq_iff_eq_mul.mp hya).symm
  have hcop : (orderOf y).Coprime (orderOf a) := by
    rw [ha]
    exact hy.pow_right _
  have hamem : a ∈ Subgroup.zpowers (a * y) := mem_zpowers_mul_of_commute_of_coprime hay hcop
  have hymem : y ∈ Subgroup.zpowers (a * y) := by
    rw [hay.eq]
    exact mem_zpowers_mul_of_commute_of_coprime hay.symm hcop.symm
  have htop : Subgroup.zpowers b ⊔ Subgroup.zpowers (a * y) = ⊤ := by
    rw [eq_top_iff, ← hcomp.sup_eq_top, ← hP, ← hK]
    refine sup_le (sup_le ?_ le_sup_left) ?_
    · exact (Subgroup.zpowers_le.mpr hamem).trans le_sup_right
    · exact (Subgroup.zpowers_le.mpr hymem).trans le_sup_right
  have hcyc : IsCyclic (G ⧸ Subgroup.zpowers b) := by
    refine isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨QuotientGroup.mk' (Subgroup.zpowers b) (a * y), ?_⟩
    have hbot : (Subgroup.zpowers b).map (QuotientGroup.mk' (Subgroup.zpowers b)) = ⊥ := by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have h := congrArg (Subgroup.map (QuotientGroup.mk' (Subgroup.zpowers b))) htop
    rwa [Subgroup.map_sup, hbot, bot_sup_eq, MonoidHom.map_zpowers,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
  exact IsSupersolvable.of_quotient (Subgroup.zpowers b) inferInstance
    (IsSupersolvable.of_isCyclic _)

/-- **Theorem A.**  A group of odd order with smallest prime divisor `q` and
`ψ′(G) ≥ 1/q²` is supersolvable. -/
theorem isSupersolvable_of_inv_sq_le_psiRatio {q : ℕ} (hq : q.Prime)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) : IsSupersolvable G := by
  induction hcard : Fintype.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    have : Fact q.Prime := ⟨hq⟩
    by_cases hnp : IsPGroup q G
    · exact IsSupersolvable.of_isNilpotent G hnp.isNilpotent
    obtain ⟨hr, hqr, P, hPn, hcases⟩ :=
      exists_normal_sylow_of_inv_sq_le_psiRatio hq hodd hmin rfl hnp hge
    have : Fact ((Fintype.card G).maxPrimeFac).Prime := ⟨hr⟩
    rcases hcases with hPc | ⟨K, hcomp, hK, ⟨hKn, -, -⟩ | h3⟩
    · obtain ⟨F, hcomp, hlt, hFodd, hFmin, -, hFge⟩ :=
        exists_complement_inv_sq_le_psiRatio hq hr hqr hodd hmin Nat.maxPrimeFac_dvd P hPc hge
      have hF : IsSupersolvable F :=
        ih (Fintype.card F) (by rw [← hcard, ← Nat.card_eq_fintype_card]; exact hlt)
          F hFodd hFmin hFge rfl
      exact IsSupersolvable.of_quotient (P : Subgroup G) hPc
        (hF.of_mulEquiv hcomp.symm.QuotientMulEquiv.symm)
    · have hP : IsSupersolvable P := IsSupersolvable.of_isNilpotent P P.isPGroup.isNilpotent
      exact IsSupersolvable.of_quotient K hK (hP.of_mulEquiv hcomp.QuotientMulEquiv.symm)
    · exact IsSupersolvable.of_primeIndexCase3 h3

end PsiQ2
