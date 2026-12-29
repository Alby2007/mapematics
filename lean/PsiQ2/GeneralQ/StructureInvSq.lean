import PsiQ2.GeneralQ.InvSqStep

/-!
# The structure theorem for `1/q² ≤ ψ′(G)` (GT Brief 16, S7)

A group `G` of odd order with smallest prime divisor `q` and `ψ′(G) ≥ 1/q²` is
`N ⋊ H`, where `N` has cyclic Sylow subgroups and order divisible only by
primes larger than those dividing `|H|`, and `H` has one of the three terminal
shapes.  The proof is one strong induction on `|G|` from the steps S4 and S5 of
`GeneralQ/InvSqStep.lean`.  Unconditional.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- The index of a cyclic subgroup passes along an isomorphism. -/
lemma index_zpowers_mulEquiv {G G' : Type u} [Group G] [Group G'] (e : G ≃* G') (x : G) :
    (Subgroup.zpowers (e x)).index = (Subgroup.zpowers x).index := by
  have h := Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective (Subgroup.zpowers x)
  rw [MonoidHom.map_zpowers] at h
  exact h

/-- Complements pass along an isomorphism of finite groups. -/
lemma isComplement'_map_mulEquiv {G G' : Type u} [Group G] [Group G'] [Finite G]
    (e : G ≃* G') {P K : Subgroup G} (h : Subgroup.IsComplement' P K) :
    Subgroup.IsComplement' (P.map e.toMonoidHom) (K.map e.toMonoidHom) := by
  have : Finite G' := Finite.of_equiv G e.toEquiv
  have hinj : Function.Injective e.toMonoidHom := e.injective
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
  · rw [Subgroup.card_map_of_injective hinj, Subgroup.card_map_of_injective hinj, h.card_mul_card]
    exact Nat.card_congr e.toEquiv
  · rw [disjoint_iff, ← Subgroup.map_inf _ _ _ hinj, disjoint_iff.mp h.disjoint, Subgroup.map_bot]

/-- The exceptional case of the prime-index theorem passes along an
isomorphism. -/
lemma PrimeIndexCase3.map_mulEquiv {G G' : Type u} [Group G] [Group G'] [Finite G]
    (e : G ≃* G') {r : ℕ} {P K : Subgroup G} (h : PrimeIndexCase3 r P K) :
    PrimeIndexCase3 r (P.map e.toMonoidHom) (K.map e.toMonoidHom) := by
  obtain ⟨hPn, hcomp, a, b, y, α, k, hP, hK, hα, ha, hb, hy, hab, hinf, hya, hyb, hk⟩ := h
  have hinj : Function.Injective e.toMonoidHom := e.injective
  refine ⟨hPn.map _ e.surjective, isComplement'_map_mulEquiv e hcomp, e a, e b, e y, α, k,
    ?_, ?_, hα, ?_, ?_, ?_, hab.map e, ?_, ?_, ?_, hk⟩
  · rw [← hP, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers]
    rfl
  · rw [← hK, MonoidHom.map_zpowers]
    rfl
  · rw [MulEquiv.orderOf_eq, ha]
  · rw [MulEquiv.orderOf_eq, hb]
  · rwa [MulEquiv.orderOf_eq]
  · have h := congrArg (Subgroup.map e.toMonoidHom) hinf
    rw [Subgroup.map_inf _ _ _ hinj, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
      Subgroup.map_bot] at h
    exact h
  · rw [← map_inv, ← map_mul, ← map_mul, hya]
  · rw [← map_inv, ← map_mul, ← map_mul, hyb, map_pow]

/-- `IsTerminalShape` passes along an isomorphism of finite groups. -/
theorem IsTerminalShape.of_mulEquiv {G G' : Type u} [Group G] [Group G'] [Finite G] {q : ℕ}
    (e : G ≃* G') (h : IsTerminalShape q G) : IsTerminalShape q G' := by
  rcases h with ⟨hp, x, hx⟩ | ⟨r, hr, hqr, hmax, P, K, hPn, hcomp, hK, hcases⟩
  · exact Or.inl ⟨hp.of_equiv e, e x, by rwa [index_zpowers_mulEquiv]⟩
  · have : Fact r.Prime := ⟨hr⟩
    have : Finite G' := Finite.of_equiv G e.toEquiv
    have hinj : Function.Injective e.toMonoidHom := e.injective
    have hsurj : Function.Surjective e.toMonoidHom := e.surjective
    let eP : P ≃* P.mapSurjective hsurj :=
      (P : Subgroup G).equivMapOfInjective e.toMonoidHom hinj
    refine Or.inr ⟨r, hr, hqr, by rwa [← Nat.card_congr e.toEquiv], P.mapSurjective hsurj,
      K.map e.toMonoidHom, hPn.map _ hsurj, isComplement'_map_mulEquiv e hcomp,
      isCyclic_of_surjective (K.equivMapOfInjective e.toMonoidHom hinj)
        (K.equivMapOfInjective e.toMonoidHom hinj).surjective, ?_⟩
    rcases hcases with ⟨hKn, hPc, x, hx⟩ | h3
    · refine Or.inl ⟨hKn.map _ hsurj, fun hc => hPc ?_, eP x, ?_⟩
      · exact isCyclic_of_injective eP.toMonoidHom eP.injective
      · rw [index_zpowers_mulEquiv, hx]
    · exact Or.inr (h3.map_mulEquiv e)

/-- The conclusion of the structure theorem for `q` and `G`. -/
def HasInvSqStructure (q : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ N H : Subgroup G, N.Normal ∧ Subgroup.IsComplement' N H ∧
    (Nat.card N).Coprime (Nat.card H) ∧
    (∀ p : ℕ, p.Prime → ∀ S : Sylow p N, IsCyclic S) ∧
    (∀ p ℓ : ℕ, p.Prime → ℓ.Prime → p ∣ Nat.card N → ℓ ∣ Nat.card H → ℓ < p) ∧
    q ∣ Nat.card H ∧ IsTerminalShape q H

/-- A group of terminal shape satisfies the conclusion with `N = ⊥`. -/
lemma HasInvSqStructure.of_isTerminalShape {q : ℕ} {G : Type u} [Group G] [Finite G]
    (hqG : q ∣ Nat.card G) (h : IsTerminalShape q G) : HasInvSqStructure q G := by
  refine ⟨⊥, ⊤, inferInstance, Subgroup.isComplement'_bot_top, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.card_bot]
    exact Nat.coprime_one_left _
  · intro p _ S
    infer_instance
  · intro p ℓ hp _ hpN _
    rw [Subgroup.card_bot] at hpN
    exact absurd hpN hp.not_dvd_one
  · rwa [Subgroup.card_top]
  · exact h.of_mulEquiv Subgroup.topEquiv.symm

/-- The inductive step.  The structure of a complement `F` of a normal cyclic
Sylow `r`-subgroup, `r` larger than every prime dividing `|F|`, lifts to `G`. -/
lemma HasInvSqStructure.of_complement {q r : ℕ} (hr : r.Prime) {G : Type u} [Group G] [Finite G]
    (P : Sylow r G) [(P : Subgroup G).Normal] (hP : IsCyclic P) {F : Subgroup G}
    (hcomp : Subgroup.IsComplement' (P : Subgroup G) F)
    (hlt : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.card F → ℓ < r)
    (h : HasInvSqStructure q F) : HasInvSqStructure q G := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨N₁, H₁, hN₁, hcomp₁, hcop₁, hcyc₁, hcmp₁, hqH₁, hshape₁⟩ := h
  -- the projection onto `F` with kernel `P`
  let φ : G →* F := hcomp.symm.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (P : Subgroup G))
  have hφs : Function.Surjective φ :=
    hcomp.symm.QuotientMulEquiv.surjective.comp (QuotientGroup.mk'_surjective _)
  have hφk : ∀ g : G, φ g = 1 → g ∈ (P : Subgroup G) := by
    intro g hg
    have h1 : QuotientGroup.mk' (P : Subgroup G) g = 1 :=
      hcomp.symm.QuotientMulEquiv.injective (hg.trans (map_one _).symm)
    exact (QuotientGroup.eq_one_iff g).mp h1
  -- cardinalities
  obtain ⟨a, hPa⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hrF : ¬ r ∣ Nat.card F := fun h => lt_irrefl r (hlt r hr h)
  have hPF : (Nat.card P).Coprime (Nat.card F) := by
    rw [hPa]
    exact ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrF).pow_left a
  have hcardF : Nat.card N₁ * Nat.card H₁ = Nat.card F := hcomp₁.card_mul_card
  have hcardG : Nat.card P * Nat.card F = Nat.card G := hcomp.card_mul_card
  have hH : Nat.card (H₁.map F.subtype) = Nat.card H₁ :=
    Subgroup.card_map_of_injective F.subtype_injective
  have hNmul : Nat.card (N₁.comap φ) * Nat.card H₁ = Nat.card G := by
    have hidx : (N₁.comap φ).index = Nat.card H₁ := by
      rw [Subgroup.index_comap_of_surjective _ hφs]
      exact hcomp₁.symm.index_eq_card
    rw [← hidx]
    exact Subgroup.card_mul_index _
  have hN : Nat.card (N₁.comap φ) = Nat.card P * Nat.card N₁ := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card H₁) ?_
    rw [hNmul, ← hcardG, ← hcardF, mul_assoc]
  have hcop : (Nat.card (N₁.comap φ)).Coprime (Nat.card H₁) := by
    rw [hN]
    exact Nat.Coprime.mul_left (hPF.coprime_dvd_right (hcardF ▸ dvd_mul_left _ _)) hcop₁
  refine ⟨N₁.comap φ, H₁.map F.subtype, hN₁.comap φ, ?_, by rwa [hH], ?_, ?_, by rwa [hH], ?_⟩
  · exact Subgroup.isComplement'_of_coprime (by rwa [hH]) (by rwa [hH])
  · intro p hp S
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpr : p = r
    · -- every element of `S` lies in `P`
      have hmem : ∀ s : S, ((s : N₁.comap φ) : G) ∈ (P : Subgroup G) := by
        intro s
        refine hφk _ ?_
        obtain ⟨k, hk⟩ := S.isPGroup s
        have hk' : φ ((s : N₁.comap φ) : G) ^ p ^ k = 1 := by
          rw [← map_pow]
          have h1 : ((s : N₁.comap φ) : G) ^ p ^ k = 1 := by
            exact_mod_cast congrArg (fun z : S => ((z : N₁.comap φ) : G)) hk
          rw [h1, map_one]
        have hcopF : (Nat.card F).Coprime (p ^ k) := by
          rw [hpr]
          exact (((Nat.Prime.coprime_iff_not_dvd hr).mpr hrF).pow_left k).symm
        rw [← orderOf_eq_one_iff]
        exact Nat.eq_one_of_dvd_coprimes hcopF (orderOf_dvd_natCard _)
          (orderOf_dvd_of_pow_eq_one hk')
      let f : S →* P :=
        ((N₁.comap φ).subtype.comp (Subgroup.subtype (S : Subgroup (N₁.comap φ)))).codRestrict
          (P : Subgroup G) hmem
      exact isCyclic_of_injective f fun s t hst =>
        Subtype.ext (Subtype.ext (congrArg (fun z : P => (z : G)) hst))
    · -- `S` embeds in a Sylow subgroup of `N₁`
      let g : N₁.comap φ →* N₁ := φ.subgroupComap N₁
      obtain ⟨T, hT⟩ := (S.isPGroup.map g).exists_le_sylow
      have : IsCyclic T := hcyc₁ p hp T
      have : IsCyclic ((S : Subgroup (N₁.comap φ)).map g) := Subgroup.isCyclic_of_le hT
      refine isCyclic_of_injective (g.subgroupMap (S : Subgroup (N₁.comap φ))) ?_
      rw [injective_iff_map_eq_one]
      intro s hs
      have h1 : φ ((s : N₁.comap φ) : G) = 1 := by
        have h2 := congrArg (fun z : (S : Subgroup (N₁.comap φ)).map g => ((z : N₁) : F)) hs
        exact h2
      have hsP : ((s : N₁.comap φ) : G) ∈ (P : Subgroup G) := hφk _ h1
      obtain ⟨k, hk⟩ := S.isPGroup s
      have hk' : ((s : N₁.comap φ) : G) ^ p ^ k = 1 := by
        exact_mod_cast congrArg (fun z : S => ((z : N₁.comap φ) : G)) hk
      have hcopP : (Nat.card P).Coprime (p ^ k) := by
        rw [hPa]
        exact ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow a k
      have hone : ((s : N₁.comap φ) : G) = 1 := by
        rw [← orderOf_eq_one_iff]
        exact Nat.eq_one_of_dvd_coprimes hcopP (Subgroup.orderOf_dvd_natCard _ hsP)
          (orderOf_dvd_of_pow_eq_one hk')
      exact Subtype.ext (Subtype.ext hone)
  · intro p ℓ hp hℓ hpN hℓH
    rw [hH] at hℓH
    rw [hN] at hpN
    rcases hp.dvd_mul.mp hpN with hpP | hpN₁
    · rw [hPa] at hpP
      rw [(Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpP)]
      exact hlt ℓ hℓ (hℓH.trans (hcardF ▸ dvd_mul_left _ _))
    · exact hcmp₁ p ℓ hp hℓ hpN₁ hℓH
  · exact hshape₁.of_mulEquiv (H₁.equivMapOfInjective F.subtype F.subtype_injective)

/-- The induction behind the structure theorem. -/
theorem hasInvSqStructure_of_inv_sq_le_psiRatio {q : ℕ} (hq : q.Prime)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) : HasInvSqStructure q G := by
  induction hcard : Fintype.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    have hqG : q ∣ Nat.card G := by
      rw [Nat.card_eq_fintype_card, ← hmin]
      exact Nat.minFac_dvd _
    by_cases hnp : IsPGroup q G
    · exact HasInvSqStructure.of_isTerminalShape hqG
        (Or.inl ⟨hnp, exists_zpowers_index_le_sq_of_isPGroup hq hnp hge⟩)
    obtain ⟨r, hmax⟩ : ∃ r, (Fintype.card G).maxPrimeFac = r := ⟨_, rfl⟩
    obtain ⟨hr, hqr, P, hPn, hcases⟩ :=
      exists_normal_sylow_of_inv_sq_le_psiRatio hq hodd hmin hmax hnp hge
    rcases hcases with hPc | ⟨K, hcomp, hK, hKcases⟩
    · obtain ⟨F, hcomp, hlt, hFodd, hFmin, hrF, hFge⟩ :=
        exists_complement_inv_sq_le_psiRatio hq hr hqr hodd hmin
          (hmax ▸ Nat.maxPrimeFac_dvd) P hPc hge
      have hF : HasInvSqStructure q F :=
        ih (Fintype.card F) (by rw [← hcard, ← Nat.card_eq_fintype_card]; exact hlt)
          F hFodd hFmin hFge rfl
      refine hF.of_complement hr P hPc hcomp fun ℓ hℓ hℓF => ?_
      have hℓG : ℓ ∣ Fintype.card G := by
        rw [← Nat.card_eq_fintype_card]
        exact hℓF.trans F.card_subgroup_dvd_card
      refine lt_of_le_of_ne (hmax ▸ Nat.le_maxPrimeFac Fintype.card_ne_zero hℓ hℓG) ?_
      rintro rfl
      exact hrF (by rwa [← Nat.card_eq_fintype_card])
    · exact HasInvSqStructure.of_isTerminalShape hqG
        (Or.inr ⟨r, hr, hqr, by rwa [Nat.card_eq_fintype_card], P, K, hPn, hcomp, hK, hKcases⟩)

/-- **Theorem B.**  Let `G` have odd order, smallest prime divisor `q` and
`ψ′(G) ≥ 1/q²`.  Then `G = N ⋊ H` with `|N|` and `|H|` coprime, every Sylow
subgroup of `N` cyclic, every prime dividing `|N|` larger than every prime
dividing `|H|`, `q ∣ |H|`, and `H` of one of the three terminal shapes. -/
theorem structure_of_inv_sq_le_psiRatio {q : ℕ} (hq : q.Prime)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) :
    ∃ N H : Subgroup G, N.Normal ∧ Subgroup.IsComplement' N H ∧
      (Nat.card N).Coprime (Nat.card H) ∧
      (∀ p : ℕ, p.Prime → ∀ S : Sylow p N, IsCyclic S) ∧
      (∀ p ℓ : ℕ, p.Prime → ℓ.Prime → p ∣ Nat.card N → ℓ ∣ Nat.card H → ℓ < p) ∧
      q ∣ Nat.card H ∧ IsTerminalShape q H :=
  hasInvSqStructure_of_inv_sq_le_psiRatio hq G hodd hmin hge

end PsiQ2
