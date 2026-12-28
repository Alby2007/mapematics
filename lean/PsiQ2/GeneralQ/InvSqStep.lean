import PsiQ2.General.CyclicMaximality
import PsiQ2.General.NonNormalSylowCube
import PsiQ2.General.PrimeIndex
import PsiQ2.General.SylowIndexInvSqLe
import PsiQ2.General.SylowIndexQ
import PsiQ2.GeneralQ.PowAssembly

/-!
# One step of the descent for `1/q² ≤ ψ′(G)` (GT Brief 16, S4 and S5)

Let `G` have odd order, smallest prime divisor `q` and `ψ′(G) ≥ 1/q²`.  If `G`
is not a `q`-group, its Sylow subgroup `P` for the largest prime divisor `r` is
normal, and either `P` is cyclic or `G` has the second terminal shape.  When
`P` is cyclic, a complement of `P` satisfies the same hypotheses.
Unconditional.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- The three possible groups `H` in the structure theorem for `1/q² ≤ ψ′(G)`:
a `q`-group with a cyclic subgroup of index at most `q²`; the product of a
non-cyclic `r`-group having a cyclic subgroup of index `r` with a cyclic group;
or the exceptional case of the prime-index theorem. -/
def IsTerminalShape (q : ℕ) (H : Type u) [Group H] : Prop :=
  (IsPGroup q H ∧ ∃ x : H, (Subgroup.zpowers x).index ≤ q ^ 2) ∨
  ∃ r : ℕ, r.Prime ∧ q < r ∧ (Nat.card H).maxPrimeFac = r ∧
    ∃ (P : Sylow r H) (K : Subgroup H),
      (P : Subgroup H).Normal ∧ Subgroup.IsComplement' (P : Subgroup H) K ∧ IsCyclic K ∧
      ((K.Normal ∧ ¬ IsCyclic P ∧ ∃ x : P, (Subgroup.zpowers x).index = r) ∨
        PrimeIndexCase3 r (P : Subgroup H) K)

/-- The largest prime divisor exceeds the smallest one unless `G` is a
`q`-group. -/
theorem maxPrimeFac_prime_and_gt_minFac_of_not_isPGroup {G : Type u} [Group G] [Fintype G]
    {q r : ℕ} (hq : q.Prime) (hmin : (Fintype.card G).minFac = q)
    (hmax : (Fintype.card G).maxPrimeFac = r) (hnp : ¬ IsPGroup q G) :
    r.Prime ∧ q < r := by
  have hn0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hqdvd : q ∣ Fintype.card G := hmin ▸ Nat.minFac_dvd _
  have hn1 : 1 < Fintype.card G :=
    lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqdvd)
  have hrprime : r.Prime := hmax ▸ Nat.prime_maxPrimeFac_of_one_lt hn1
  have hrdvd : r ∣ Fintype.card G := hmax ▸ Nat.maxPrimeFac_dvd
  have hqle : q ≤ r := hmin ▸ Nat.minFac_le_of_dvd hrprime.two_le hrdvd
  refine ⟨hrprime, lt_of_le_of_ne hqle fun hqr => hnp ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [isPGroup_iff_primeFactors_card_subset hq.ne_zero]
  intro p hp
  rw [Nat.Prime.primeFactors hq, Finset.mem_singleton]
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.dvd_of_mem_primeFactors hp
  have h1 : (Fintype.card G).minFac ≤ p := Nat.minFac_le_of_dvd hpprime.two_le hpdvd
  have h2 : p ≤ (Fintype.card G).maxPrimeFac := Nat.le_maxPrimeFac hn0 hpprime hpdvd
  omega

/-- In a finite nilpotent group, a complement of a normal Sylow subgroup is
normal. -/
lemma normal_of_isComplement'_sylow_of_isNilpotent {G : Type u} [Group G] [Finite G] {r : ℕ}
    [Fact r.Prime] (hG : Group.IsNilpotent G) (P : Sylow r G) {K : Subgroup G}
    (hcomp : Subgroup.IsComplement' (P : Subgroup G) K) : K.Normal := by
  have hcop : (Nat.card P).Coprime (Nat.card K) := by
    have hidx : Nat.card K = (P : Subgroup G).index := hcomp.card_right
    rw [hidx]
    exact P.card_coprime_index
  refine ⟨fun k hk g => ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := hcomp.2 g
  have hg : (a : G) * (b : G) = g := hab
  have hcomm : Commute (a : G) ((b : G) * k * (b : G)⁻¹) := by
    have hmem : (b : G) * k * (b : G)⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem b.2 hk) (K.inv_mem b.2)
    refine Group.IsNilpotent.commute_of_orderOf_coprime ?_
    exact Nat.Coprime.of_dvd (Subgroup.orderOf_dvd_natCard _ a.2)
      (Subgroup.orderOf_dvd_natCard _ hmem) hcop
  have hconj : g * k * g⁻¹ = (b : G) * k * (b : G)⁻¹ := by
    rw [← hg, mul_inv_rev]
    calc (a : G) * (b : G) * k * ((b : G)⁻¹ * (a : G)⁻¹)
        = (a : G) * ((b : G) * k * (b : G)⁻¹) * (a : G)⁻¹ := by group
      _ = (b : G) * k * (b : G)⁻¹ := by rw [hcomm.eq, mul_inv_cancel_right]
  rw [hconj]
  exact K.mul_mem (K.mul_mem b.2 hk) (K.inv_mem b.2)

/-- A cyclic subgroup of index `r` in `G` cuts out a cyclic subgroup of index
`r` in a normal Sylow `r`-subgroup. -/
lemma exists_zpowers_index_eq_in_sylow {G : Type u} [Group G] [Finite G] {r : ℕ}
    (hr : r.Prime) (P : Sylow r G) [(P : Subgroup G).Normal] (x : G)
    (hx : (Subgroup.zpowers x).index = r) :
    ∃ y : P, (Subgroup.zpowers y).index = r := by
  have : Fact r.Prime := ⟨hr⟩
  have hcyc : IsCyclic ((Subgroup.zpowers x).subgroupOf (P : Subgroup G)) := by
    let f : (Subgroup.zpowers x).subgroupOf (P : Subgroup G) →* Subgroup.zpowers x :=
      ((P : Subgroup G).subtype.comp (Subgroup.subtype _)).codRestrict _ fun y => y.2
    exact isCyclic_of_injective f fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Subgroup.zpowers x => (z : G)) hab))
  obtain ⟨y, hy⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp hcyc
  refine ⟨y, ?_⟩
  rw [hy]
  change (Subgroup.zpowers x).relIndex (P : Subgroup G) = r
  have h1 : (Subgroup.zpowers x).relIndex (P : Subgroup G) * (P : Subgroup G).index =
      (Subgroup.zpowers x ⊓ (P : Subgroup G)).index := by
    rw [← Subgroup.inf_relIndex_right]
    exact Subgroup.relIndex_mul_index inf_le_right
  have h2 : (P : Subgroup G).relIndex (Subgroup.zpowers x) * r =
      (Subgroup.zpowers x ⊓ (P : Subgroup G)).index := by
    have h := Subgroup.relIndex_mul_index
      (inf_le_left : Subgroup.zpowers x ⊓ (P : Subgroup G) ≤ Subgroup.zpowers x)
    rwa [Subgroup.inf_relIndex_left, hx] at h
  have hcop : (P : Subgroup G).index.Coprime r := by
    rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
    exact P.not_dvd_index
  have hdvd : (P : Subgroup G).index ∣ (P : Subgroup G).relIndex (Subgroup.zpowers x) :=
    hcop.dvd_of_dvd_mul_right (h2.trans h1.symm ▸ dvd_mul_left _ _)
  have heq : (P : Subgroup G).relIndex (Subgroup.zpowers x) = (P : Subgroup G).index :=
    Nat.dvd_antisymm (Subgroup.relIndex_dvd_index_of_normal _ _) hdvd
  have hpos : 0 < (P : Subgroup G).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [h1, ← h2, heq, mul_comm]

/-- **S4.**  One step.  If `G` is not a `q`-group, its Sylow subgroup for the
largest prime divisor is normal, and it is cyclic unless `G` has the second
terminal shape. -/
theorem exists_normal_sylow_of_inv_sq_le_psiRatio {q r : ℕ} (hq : q.Prime)
    {G : Type u} [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hmax : (Fintype.card G).maxPrimeFac = r) (hnp : ¬ IsPGroup q G)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) :
    r.Prime ∧ q < r ∧ ∃ P : Sylow r G, (P : Subgroup G).Normal ∧
      (IsCyclic P ∨ ∃ K : Subgroup G,
        Subgroup.IsComplement' (P : Subgroup G) K ∧ IsCyclic K ∧
        ((K.Normal ∧ ¬ IsCyclic P ∧ ∃ x : P, (Subgroup.zpowers x).index = r) ∨
          PrimeIndexCase3 r (P : Subgroup G) K)) := by
  obtain ⟨hr, hqr⟩ := maxPrimeFac_prime_and_gt_minFac_of_not_isPGroup hq hmin hmax hnp
  have : Fact r.Prime := ⟨hr⟩
  have hn0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hqdvd : q ∣ Fintype.card G := hmin ▸ Nat.minFac_dvd _
  have hrdvd : r ∣ Fintype.card G := hmax ▸ Nat.maxPrimeFac_dvd
  have hqodd : ¬ 2 ∣ q := fun h => hodd (h.trans hqdvd)
  have hrodd : ¬ 2 ∣ r := fun h => hodd (h.trans hrdvd)
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  refine ⟨hr, hqr, ?_⟩
  obtain ⟨x, hx⟩ := exists_zpowers_index_lt_q_mul_of_inv_sq_le hq hodd hmin hmax hqr hge
  rcases step1_index_lt_q_mul_r hq hq3 hr (by rwa [Nat.card_eq_fintype_card]) hmin
      (by rwa [Nat.card_eq_fintype_card]) x hx with
    hidx | ⟨P, hPn, hPc⟩ | ⟨P, hPc, hcount, hcountlt, hNC⟩
  · obtain ⟨P, K, hPn, hcomp, hK, hcases⟩ := thm31Statement_proved hmax x hidx
    refine ⟨P, hPn, ?_⟩
    by_cases hPc : IsCyclic P
    · exact Or.inl hPc
    · refine Or.inr ⟨K, hcomp, hK, ?_⟩
      rcases hcases with h | hnil | h3
      · exact absurd h hPc
      · exact Or.inl ⟨normal_of_isComplement'_sylow_of_isNilpotent hnil P hcomp, hPc,
          exists_zpowers_index_eq_in_sylow hr P x hidx⟩
      · exact Or.inr h3
  · exact ⟨P, hPn, Or.inl hPc⟩
  · exfalso
    have hle : psiRatio G ≤ tauCube q := by
      refine psiRatio_le_tauCube hq hr hodd (fun ℓ hℓ hℓn => ?_) hrdvd P hPc hNC ?_ ?_ ?_
      · exact ⟨hmin ▸ Nat.minFac_le_of_dvd hℓ.two_le hℓn, hmax ▸ Nat.le_maxPrimeFac hn0 hℓ hℓn⟩
      · omega
      · exact_mod_cast hcountlt
      · omega
    exact absurd (hge.trans hle) (not_le.mpr (tauCube_lt_inv_sq hq3))

/-- **S5.**  The descent.  A complement of a normal cyclic Sylow subgroup for a
prime `r > q` satisfies the hypotheses of the theorem again. -/
theorem exists_complement_inv_sq_le_psiRatio {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q < r) {G : Type u} [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hrdvd : r ∣ Fintype.card G) (P : Sylow r G) [(P : Subgroup G).Normal]
    (hP : IsCyclic P) (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) :
    ∃ F : Subgroup G, Subgroup.IsComplement' (P : Subgroup G) F ∧
      Nat.card F < Fintype.card G ∧ ¬ 2 ∣ Fintype.card F ∧ (Fintype.card F).minFac = q ∧
      ¬ r ∣ Fintype.card F ∧ 1 / (q : ℚ) ^ 2 ≤ psiRatio F := by
  have hqdvd : q ^ 1 ∣ Fintype.card G := by
    rw [pow_one]
    exact hmin ▸ Nat.minFac_dvd _
  obtain ⟨F, hcomp, ⟨a, ha, hPcard⟩, hcardG, hcop, hFodd, -, hFmin⟩ :=
    step4_setup_pow hq hqr hr hodd hmin hqdvd hrdvd P
  have hFpos : 0 < Nat.card F := Nat.card_pos
  have hP1 : 1 < Nat.card P := by
    rw [hPcard]
    exact Nat.one_lt_pow ha.ne' hr.one_lt
  have hrP : r ∣ Nat.card P := hPcard ▸ dvd_pow_self r ha.ne'
  refine ⟨F, hcomp, ?_, by rwa [← Nat.card_eq_fintype_card],
    by rwa [← Nat.card_eq_fintype_card], ?_, hge.trans ?_⟩
  · rw [hcardG]
    exact lt_mul_of_one_lt_left hFpos hP1
  · rw [← Nat.card_eq_fintype_card]
    exact fun h => hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hrP h)
  · have hpsi := (psi_le_mul_complement_and_eq_iff_centralizer hr ha hPcard hcomp hcop).1
    have hPpsi : psi P = psiC (Nat.card P) := by
      rw [psi_of_cyclic, Nat.card_eq_fintype_card]
    have hmul : psiC (Fintype.card G) = psiC (Nat.card P) * psiC (Nat.card F) := by
      rw [hcardG, psiC_mul_coprime hcop]
    have hCP : (0 : ℚ) < psiC (Nat.card P) := by exact_mod_cast psiC_pos (by omega)
    have hCF : (0 : ℚ) < psiC (Nat.card F) := by exact_mod_cast psiC_pos hFpos.ne'
    have hpsiQ : (psi G : ℚ) ≤ psiC (Nat.card P) * psi F := by
      rw [hPpsi] at hpsi
      exact_mod_cast hpsi
    dsimp only [psiRatio]
    rw [hmul, ← Nat.card_eq_fintype_card (α := F), Nat.cast_mul,
      div_le_div_iff₀ (mul_pos hCP hCF) hCF]
    calc (psi G : ℚ) * psiC (Nat.card F)
        ≤ (psiC (Nat.card P) * psi F) * psiC (Nat.card F) :=
          mul_le_mul_of_nonneg_right hpsiQ hCF.le
      _ = (psi F : ℚ) * (psiC (Nat.card P) * psiC (Nat.card F)) := by ring

end PsiQ2
