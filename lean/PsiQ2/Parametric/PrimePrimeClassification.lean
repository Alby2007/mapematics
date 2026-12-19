import PsiQ2.Parametric.Classification
import PsiQ2.Parametric.PrimePrimeArithmetic
import PsiQ2.Parametric.PrimePrimeExtremal

/-!
# Prime-prime equality assembly

This module transports the abstract cyclic-complement structure obtained in
Step 4 into the canonical faithful `C_p ⋊ C_ell` extremal configuration.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

/-- Parametric extremal assembly in the noncentralising prime-prime case. -/
theorem step4b_extremal_primePrime {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {pE ell : ℕ} (hpE : pE.Prime) (hl : ell.Prime) (hdiv : ell ∣ pE - 1)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcardPp : Nat.card P = pE)
    (hcycF : IsCyclic F)
    (hZell : Nat.card (centralizerIn P F) * ell = Nat.card F)
    (hfactell : (Nat.card F).factorization ell = 1) :
    IsPrimePrimeExtremalAt ell pE G := by
  classical
  -- ## Cardinality arithmetic for `m`
  have hcardFpos : 0 < Nat.card F := Nat.card_pos
  have hlpos : 0 < ell := hl.pos
  have hldvdF : ell ∣ Nat.card F := by
    refine ⟨Nat.card (centralizerIn P F), ?_⟩
    rw [mul_comm]
    exact hZell.symm
  have hlle : ell ≤ Nat.card F := Nat.le_of_dvd hcardFpos hldvdF
  set m : ℕ := Nat.card F / ell with hm
  have hmpos : 0 < m := Nat.div_pos hlle hlpos
  have hmne : m ≠ 0 := hmpos.ne'
  have hcardFelm : Nat.card F = ell * m := by
    rw [hm]
    exact (Nat.mul_div_cancel' hldvdF).symm
  have hnotell : ¬ ell ∣ m := by
    intro helm
    obtain ⟨t, ht⟩ := helm
    have hl2dvd : ell ^ 2 ∣ Nat.card F := by
      refine ⟨t, ?_⟩
      rw [hcardFelm, ht, pow_two]
      ring
    have hle2 : 2 ≤ (Nat.card F).factorization ell := by
      have hne : Nat.card F ≠ 0 := by omega
      exact (hl.pow_dvd_iff_le_factorization hne).mp hl2dvd
    omega
  have hcopelm : Nat.Coprime ell m := hl.coprime_iff_not_dvd.mpr hnotell
  have hnotp : ¬ pE ∣ m := by
    intro hpm
    have hpF : pE ∣ Nat.card F := by
      rw [hcardFelm]
      exact dvd_mul_of_dvd_right hpm ell
    have hcopp : Nat.Coprime pE (Nat.card F) := hcardPp ▸ hcop
    exact (hpE.coprime_iff_not_dvd.mp hcopp) hpF
  have hcopmpq : Nat.Coprime m (pE * ell) := by
    have hcopmq : Nat.Coprime m ell := hcopelm.symm
    have hcopmp : Nat.Coprime m pE :=
      (hpE.coprime_iff_not_dvd.mpr hnotp).symm
    exact hcopmp.mul_right hcopmq
  refine ⟨m, hmpos, ?_, ?_⟩
  · rw [mul_comm ell pE]
    exact hcopmpq
  -- ## The cyclic structure of `F`
  obtain ⟨y, hy⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycF
  have hordy : orderOf y = ell * m := by
    have h1 : orderOf y = Nat.card (Subgroup.zpowers y) := (Nat.card_zpowers y).symm
    rw [hy] at h1
    rw [h1, Subgroup.card_top, hcardFelm]
  have hordym : orderOf (y ^ m) = ell := by
    rw [orderOf_pow' y hmne, hordy]
    have hgcd : Nat.gcd (ell * m) m = m :=
      Nat.gcd_eq_right (dvd_mul_left m ell)
    rw [hgcd, mul_comm ell m]
    exact Nat.mul_div_cancel_left ell hmpos
  have hordyell : orderOf (y ^ ell) = m := by
    rw [orderOf_pow' y hl.ne_zero, hordy]
    have hgcd : Nat.gcd (ell * m) ell = ell :=
      Nat.gcd_eq_right (dvd_mul_right ell m)
    rw [hgcd, mul_comm ell m]
    exact Nat.mul_div_cancel m hlpos
  set A' : Subgroup F := Subgroup.zpowers (y ^ m) with hA'
  set B' : Subgroup F := Subgroup.zpowers (y ^ ell) with hB'
  have hcardA' : Nat.card A' = ell := by
    rw [hA', Nat.card_zpowers, hordym]
  have hcardB' : Nat.card B' = m := by
    rw [hB', Nat.card_zpowers, hordyell]
  have hcompAB : Subgroup.IsComplement' A' B' :=
    Subgroup.isComplement'_of_coprime (by rw [hcardA', hcardB', hcardFelm])
      (by rw [hcardA', hcardB']; exact hcopelm)
  -- ## The action analysis
  have hordyconj : orderOf (conjAct P F y) = ell :=
    orderOf_conjAct_gen_eq_of_index hl hZell hy
  have hyelltriv : conjAct P F (y ^ ell) = 1 := by
    have h1 : conjAct P F (y ^ ell) = (conjAct P F y) ^ ell := map_pow _ _ _
    rw [h1]
    have hqeq : (conjAct P F y) ^ ell = 1 := by
      have h := pow_orderOf_eq_one (conjAct P F y)
      rw [hordyconj] at h
      exact h
    rw [hqeq]
  have hyellmem : (y ^ ell) ∈ centralizerIn P F :=
    (conjAct_eq_one_iff_mem_centralizerIn (y ^ ell)).mp hyelltriv
  have hB'leZ : B' ≤ centralizerIn P F := by
    rw [hB']
    exact Subgroup.zpowers_le.mpr hyellmem
  let ψ : A' →* MulAut P := (conjAct P F).comp A'.subtype
  let aA : A' := ⟨y ^ m, Subgroup.mem_zpowers (y ^ m)⟩
  have hordaA : orderOf aA = ell := by
    rw [← Subgroup.orderOf_coe aA]
    exact hordym
  have hgenA' : Subgroup.zpowers aA = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hordaA, hcardA']
  have hψaA : ψ aA = (conjAct P F y) ^ m := by
    show conjAct P F (aA : F) = (conjAct P F y) ^ m
    exact map_pow _ _ _
  have hordψa : orderOf (ψ aA) = ell := by
    rw [hψaA, orderOf_pow' _ hmne, hordyconj]
    have hgcd1 : Nat.gcd ell m = 1 := hcopelm
    rw [hgcd1]
    exact Nat.div_one ell
  have hkerone : Nat.card ψ.ker = 1 := by
    have hrange : ψ.range = Subgroup.zpowers (ψ aA) := by
      rw [MonoidHom.range_eq_map, ← hgenA', MonoidHom.map_zpowers]
    have hcard := Subgroup.card_ker_mul_card_range ψ
    rw [hrange, Nat.card_zpowers, hordψa, hcardA'] at hcard
    have hmul : Nat.card ψ.ker * ell = 1 * ell := by
      rw [one_mul]
      exact hcard
    exact Nat.mul_right_cancel hl.pos hmul
  haveI : IsCyclic A' := inferInstance
  haveI : IsCyclic B' := inferInstance
  obtain ⟨E, eE⟩ := semidirect_primePrime_unique_of_cyclic hpE hl hdiv ψ
    hcardPp hcardA' hkerone
  -- ## The triple-product homomorphism
  have hcommpb : ∀ (b : B') (p : P), ((b : F) : G) * (p : G) = (p : G) * ((b : F) : G) := by
    intro b p
    have hbZ : (b : F) ∈ centralizerIn P F := hB'leZ b.2
    exact (mem_centralizerIn.mp hbZ p).symm
  have hcommab : ∀ (b : B') (a : A'), ((b : F) : G) * ((a : F) : G) = ((a : F) : G) * ((b : F) : G) := by
    intro b a
    have hF : (b : F) * (a : F) = (a : F) * (b : F) := by
      letI : CommGroup F := IsCyclic.commGroup
      exact mul_comm _ _
    have hmap := congrArg (⇑F.subtype) hF
    simpa using hmap
  let mhom : (P ⋊[ψ] A') × B' →* G :=
    { toFun := fun x => (x.1.1 : G) * ((x.1.2 : F) : G) * ((x.2 : F) : G)
      map_one' := by simp
      map_mul' := by
        intro x y
        have hact : ((ψ x.1.2) y.1.1 : G) =
            ((x.1.2 : F) : G) * (y.1.1 : G) * ((x.1.2 : F) : G)⁻¹ :=
          conjAct_apply_coe P F (x.1.2 : F) y.1.1
        simp only [Prod.fst_mul, Prod.snd_mul, SemidirectProduct.mul_left,
          SemidirectProduct.mul_right, Subgroup.coe_mul, map_mul]
        rw [hact]
        calc
          (x.1.1 : G) * (((x.1.2 : F) : G) * (y.1.1 : G) * ((x.1.2 : F) : G)⁻¹) *
                (((x.1.2 : F) : G) * ((y.1.2 : F) : G)) *
              (((x.2 : F) : G) * ((y.2 : F) : G))
              = (x.1.1 : G) * ((x.1.2 : F) : G) * (y.1.1 : G) * ((y.1.2 : F) : G) *
                  ((x.2 : F) : G) * ((y.2 : F) : G) := by group
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) * (y.1.1 : G) *
                (((y.1.2 : F) : G) * ((x.2 : F) : G)) * ((y.2 : F) : G) := by group
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) * (y.1.1 : G) *
                (((x.2 : F) : G) * ((y.1.2 : F) : G)) * ((y.2 : F) : G) := by
                rw [← hcommab x.2 y.1.2]
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) *
                ((y.1.1 : G) * ((x.2 : F) : G)) * ((y.1.2 : F) : G) * ((y.2 : F) : G) := by group
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) *
                (((x.2 : F) : G) * (y.1.1 : G)) * ((y.1.2 : F) : G) * ((y.2 : F) : G) := by
                rw [← hcommpb x.2 y.1.1]
          _ = ((x.1.1 : G) * ((x.1.2 : F) : G) * ((x.2 : F) : G)) *
                ((y.1.1 : G) * ((y.1.2 : F) : G) * ((y.2 : F) : G)) := by group }
  -- ## Bijectivity of the triple-product map
  have hsurj : Function.Surjective mhom := by
    intro g
    obtain ⟨⟨p, f⟩, hpf⟩ := hcomp.surjective g
    obtain ⟨⟨a, b⟩, hab⟩ := hcompAB.surjective f
    refine ⟨⟨⟨p, a⟩, b⟩, ?_⟩
    show (p : G) * ((a : F) : G) * ((b : F) : G) = g
    have habG : ((a : F) : G) * ((b : F) : G) = (f : G) := by
      have h1 : ((a : F) * (b : F) : F) = f := hab
      have h2 : (((a : F) * (b : F) : F) : G) = ((a : F) : G) * ((b : F) : G) := by
        rw [Subgroup.coe_mul]
      rw [← h2, h1]
    calc
      (p : G) * ((a : F) : G) * ((b : F) : G)
          = (p : G) * (((a : F) : G) * ((b : F) : G)) := by group
      _ = (p : G) * (f : G) := by rw [habG]
      _ = g := hpf
  have hinj : Function.Injective mhom := by
    intro x y hxy
    have hxy1 : (x.1.1 : G) * (((x.1.2 : F) : G) * ((x.2 : F) : G)) =
        (y.1.1 : G) * (((y.1.2 : F) : G) * ((y.2 : F) : G)) := by
      have hx := hxy
      unfold mhom at hx
      simp only [MonoidHom.coe_mk, OneHom.coe_mk] at hx
      calc
        (x.1.1 : G) * (((x.1.2 : F) : G) * ((x.2 : F) : G))
            = (x.1.1 : G) * ((x.1.2 : F) : G) * ((x.2 : F) : G) := by group
        _ = (y.1.1 : G) * ((y.1.2 : F) : G) * ((y.2 : F) : G) := hx
        _ = (y.1.1 : G) * (((y.1.2 : F) : G) * ((y.2 : F) : G)) := by group
    -- fold the products back into `F`
    have hfoldx : ((x.1.2 : F) : G) * ((x.2 : F) : G) =
        (((x.1.2 : F) * (x.2 : F) : F) : G) := by
      rw [← Subgroup.coe_mul]
    have hfoldy : ((y.1.2 : F) : G) * ((y.2 : F) : G) =
        (((y.1.2 : F) * (y.2 : F) : F) : G) := by
      rw [← Subgroup.coe_mul]
    rw [hfoldx, hfoldy] at hxy1
    -- apply the complement uniqueness twice
    have key : (⟨x.1.1, ((x.1.2 : F) * (x.2 : F))⟩ : ↥P × ↥F) =
        ⟨y.1.1, ((y.1.2 : F) * (y.2 : F))⟩ := by
      apply hcomp.injective
      show (x.1.1 : G) * (((x.1.2 : F) * (x.2 : F) : F) : G) =
          (y.1.1 : G) * (((y.1.2 : F) * (y.2 : F) : F) : G)
      exact hxy1
    have hpeq : x.1.1 = y.1.1 := (Prod.ext_iff.mp key).1
    have hfeq : (x.1.2 : F) * (x.2 : F) = (y.1.2 : F) * (y.2 : F) :=
      (Prod.ext_iff.mp key).2
    have keyAB : (⟨x.1.2, x.2⟩ : ↥A' × ↥B') = ⟨y.1.2, y.2⟩ := by
      apply hcompAB.injective
      show ((x.1.2 : F) * (x.2 : F)) = ((y.1.2 : F) * (y.2 : F))
      exact hfeq
    have haeq : x.1.2 = y.1.2 := (Prod.ext_iff.mp keyAB).1
    have hbeq : x.2 = y.2 := (Prod.ext_iff.mp keyAB).2
    apply Prod.ext
    · apply SemidirectProduct.ext
      · exact hpeq
      · exact haeq
    · exact hbeq
  have hbij : Function.Bijective mhom := ⟨hinj, hsurj⟩
  -- ## The final chain of isomorphisms
  have htriple : (P ⋊[ψ] A') × B' ≃* G := MulEquiv.ofBijective mhom hbij
  haveI : NeZero m := ⟨hmne⟩
  have hcardzm : Nat.card (cyclicZMod m) = m := natCard_cyclicZMod m
  have eB : B' ≃* cyclicZMod m :=
    mulEquivOfCyclicCardEq (by rw [hcardB', hcardzm])
  obtain ⟨eE'⟩ := eE
  exact ⟨E, ⟨(htriple.symm.trans (MulEquiv.prodCongr eE' eB))⟩⟩



theorem step4a_eq_primePrime {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {ell p r a : ℕ} (hp : p.Prime) (hl : ell.Prime) (hrprime : r.Prime) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcentral : ∀ f : F, f ∈ centralizerIn P F)
    (hFext : IsPrimePrimeExtremalAt ell p F) :
    IsPrimePrimeExtremalAt ell p G := by
  classical
  obtain ⟨m', hm'pos, hm'cop, E, ⟨eFiso⟩⟩ := hFext
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero ell := ⟨hl.ne_zero⟩
  haveI : NeZero m' := ⟨hm'pos.ne'⟩
  have hcardzm' : Nat.card (cyclicZMod m') = m' := natCard_cyclicZMod m'
  have hcardE : Nat.card E.group = p * ell := by
    have h := E.card_group
    rw [Nat.card_eq_fintype_card]
    exact h
  have hcardF : Nat.card F = p * ell * m' := by
    have h1 : Nat.card F = Nat.card (E.group × cyclicZMod m') :=
      Nat.card_congr eFiso.toEquiv
    rw [h1, Nat.card_prod, hcardzm', hcardE]
  have hrapos : 0 < r ^ a := pow_pos hrprime.pos a
  -- coprimality arithmetic
  have hcopra : Nat.Coprime (r ^ a) (p * ell * m') := by
    have h := hcop
    rw [hcard, hcardF] at h
    exact h
  have hpqdvd : ell * p ∣ p * ell * m' := by
    refine ⟨m', ?_⟩
    ring
  have hcoprapq : Nat.Coprime (r ^ a) (ell * p) :=
    hcopra.of_dvd_right hpqdvd
  have hcopram' : Nat.Coprime (r ^ a) m' :=
    hcopra.of_dvd_right (dvd_mul_left m' (p * ell))
  -- the final exponent
  refine ⟨m' * r ^ a, mul_pos hm'pos hrapos, ?_, E, ?_⟩
  · rw [Nat.coprime_mul_iff_left]
    exact ⟨hm'cop, hcoprapq⟩
  · -- the isomorphism chain
    have eG : (P × F) ≃* G := mulEquivProdOfCentralisingComplement hcomp hcentral
    have hcycprod : IsCyclic (cyclicZMod m' × P) := by
      rw [Group.isCyclic_prod_iff]
      refine ⟨inferInstance, inferInstance, ?_⟩
      rw [hcardzm', hcard]
      exact hcopram'.symm
    haveI : NeZero (m' * r ^ a) := ⟨(mul_pos hm'pos hrapos).ne'⟩
    have hcardcp : Nat.card (cyclicZMod m' × P) = m' * r ^ a := by
      rw [Nat.card_prod, hcardzm', hcard]
    have hcardzmcp : Nat.card (cyclicZMod (m' * r ^ a)) = m' * r ^ a :=
      natCard_cyclicZMod (m' * r ^ a)
    have ecp : (cyclicZMod m' × P) ≃* cyclicZMod (m' * r ^ a) :=
      mulEquivOfCyclicCardEq (hcardcp.trans hcardzmcp.symm)
    have chain : G ≃* (E.group × cyclicZMod (m' * r ^ a)) :=
      (((((eG.symm.trans (MulEquiv.prodCongr (MulEquiv.refl P) eFiso)).trans
        (MulEquiv.prodAssoc.symm)).trans
        (MulEquiv.prodCongr MulEquiv.prodComm (MulEquiv.refl _))).trans
        MulEquiv.prodAssoc).trans
        (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.prodComm)).trans
        (MulEquiv.prodCongr (MulEquiv.refl _) ecp)
    exact ⟨chain⟩


universe u

/-- Numerical equality input for a faithful prime-prime target shape.  Here
`q` is the smallest prime in the group scope, while `ell` is the acting prime
and `p` the largest prime in the target configuration. -/
structure PrimePrimeEqualityHypothesesV3 (q ell p : ℕ) (c : ℚ) : Prop where
  base : Q2HypothesesV3 q c
  ell_prime : ell.Prime
  p_prime : p.Prime
  q_lt_ell : q < ell
  ell_dvd_p_sub_one : ell ∣ p - 1
  c_eq_config : c = (1 - u p 1) * ((1 : ℚ) / psiC ell) + u p 1
  u_max_pos : 0 < u p 1
  u_max_lt_one : u p 1 < 1
  z_max_lt_one : (1 : ℚ) / psiC ell < 1
  u_upper_at_ell : ∀ (r a : ℕ), r.Prime → q < r → ell ∣ r - 1 → 0 < a →
    u r a ≤ u p 1
  u_upper_eq_at_ell : ∀ (r a : ℕ), r.Prime → q < r → ell ∣ r - 1 → 0 < a →
    u r a = u p 1 → r = p ∧ a = 1
  z_upper : ∀ (s d : ℕ), Odd s → s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    ell ∣ s / d → (psiC d : ℚ) / psiC s ≤ 1 / psiC ell
  z_upper_eq : ∀ (s d : ℕ), Odd s → s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    ell ∣ s / d → (psiC d : ℚ) / psiC s = 1 / psiC ell →
    s.factorization ell = 1 ∧ d * ell = s
  step4b_off_target_strict : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
    s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 → ℓ ≠ ell →
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a < c

theorem step4b_eq_primePrime_param {q ell p : ℕ} {c : ℚ} (HE : PrimePrimeEqualityHypothesesV3 q ell p c)
    {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (hqr : q < r) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hoddF : Odd (Nat.card F)) (hq2F : q ^ 2 ∣ Nat.card F)
    (hminF : (Nat.card F).minFac = q)
    (hproper : centralizerIn P F ≠ ⊤)
    (heq : psiRatio G = c) :
    IsPrimePrimeExtremalAt ell p G := by
  classical
  let Z : Subgroup F := centralizerIn P F
  have hratio : psiRatio G =
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi Z : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) := by
    dsimp [Z]
    exact psiRatio_eq_centralizer_ratio_form (P := P) (F := F) hrprime ha hcard hcomp hcop
  have hcardPpow : Fintype.card P = r ^ a := by
    have hnat : Nat.card P = r ^ a := hcard
    simpa [Nat.card_eq_fintype_card] using hnat
  have hu0 : 0 ≤ (Fintype.card P : ℚ) / psiC (Fintype.card P) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨ℓ, hℓprime, hℓidx, hℓpred⟩ :=
    exists_prime_dvd_index_centralizerIn_and_dvd_pred
      (P := P) (F := F) hrprime ha hcard hcop hproper
  have hidxdvd : Z.index ∣ Fintype.card F := by
    have h := Z.index_dvd_card
    simpa [Nat.card_eq_fintype_card] using h
  have hidxeq : Z.index = Fintype.card F / Fintype.card Z := by
    have h := Subgroup.index_eq_card_div Z
    simpa [Nat.card_eq_fintype_card] using h
  have hℓquot : ℓ ∣ Fintype.card F / Fintype.card Z := by
    rwa [hidxeq] at hℓidx
  have hℓdvdF : ℓ ∣ Fintype.card F := hℓidx.trans hidxdvd
  have hminFft : (Fintype.card F).minFac = q := by
    simpa [Nat.card_eq_fintype_card] using hminF
  have hqleℓ : q ≤ ℓ := by
    have hm := Nat.minFac_le_of_dvd hℓprime.two_le hℓdvdF
    rw [hminFft] at hm
    exact hm
  have hz0 : 0 ≤ (psi Z : ℚ) / psiC (Fintype.card F) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdenFposNat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenFpos : (0 : ℚ) < psiC (Fintype.card F) := by
    exact_mod_cast hdenFposNat
  have hdenFnonneg : (0 : ℚ) ≤ psiC (Fintype.card F) := hdenFpos.le
  have hcycbound : (psi F : ℚ) / psiC (Fintype.card F) ≤ 1 := by
    have hAAI : psi F ≤ psiC (Fintype.card F) := aaiStatement_proved
    have hAAIQ : (psi F : ℚ) ≤ psiC (Fintype.card F) := by
      exact_mod_cast hAAI
    exact (div_le_one hdenFpos).mpr hAAIQ
  have hzZ : (psi Z : ℚ) / psiC (Fintype.card F) ≤
      (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) := by
    have hAAI : psi Z ≤ psiC (Fintype.card Z) := aaiStatement_proved
    have hAAIQ : (psi Z : ℚ) ≤ psiC (Fintype.card Z) := by
      exact_mod_cast hAAI
    exact div_le_div_of_nonneg_right hAAIQ hdenFnonneg
  have hcardZdvd : Fintype.card Z ∣ Fintype.card F := by
    have h := Subgroup.card_subgroup_dvd_card Z
    simpa [Nat.card_eq_fintype_card] using h
  have hcardZne : Fintype.card Z ≠ Fintype.card F := by
    intro heqc
    have hnat : Nat.card Z = Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using heqc
    exact hproper (Subgroup.eq_top_of_card_eq Z hnat)
  have hsodd : Odd (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hoddF
  have hq2s : q ^ 2 ∣ Fintype.card F := by
    simpa [Nat.card_eq_fintype_card] using hq2F
  have hucard : (Fintype.card P : ℚ) / psiC (Fintype.card P) = u r a := by
    rw [u, ← hcardPpow]
  have hℓeq : ℓ = ell := by
    by_contra hne
    have hstrictC := HE.step4b_off_target_strict r a (Fintype.card F) (Fintype.card Z) ℓ
      hrprime hqr ha hsodd hminFft hq2s hcardZdvd hcardZne
      hℓprime hqleℓ hℓquot hℓpred hne
    have hu1 : u r a ≤ 1 := u_le_one hrprime ha
    have hcoefnonneg : 0 ≤ 1 - u r a := sub_nonneg.mpr hu1
    have hzpart : (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) ≤
        (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) := by
      have hzZ' : (psi Z : ℚ) / psiC (Fintype.card F) ≤
          (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) := hzZ
      exact mul_le_mul_of_nonneg_left hzZ' hcoefnonneg
    have hvpart : u r a * ((psi F : ℚ) / psiC (Fintype.card F)) ≤ u r a * 1 := by
      exact mul_le_mul_of_nonneg_left hcycbound (u_nonneg r a)
    have hactualle :
        (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
            u r a * ((psi F : ℚ) / psiC (Fintype.card F)) ≤
          (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) +
            u r a := by
      calc
        (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
            u r a * ((psi F : ℚ) / psiC (Fintype.card F))
            ≤ (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) +
                u r a * 1 := add_le_add hzpart hvpart
        _ = (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) +
              u r a := by rw [mul_one]
    have hstrictActual :
        (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
            u r a * ((psi F : ℚ) / psiC (Fintype.card F)) < c :=
      lt_of_le_of_lt hactualle hstrictC
    have heqActual :
        (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
            u r a * ((psi F : ℚ) / psiC (Fintype.card F)) = c := by
      rw [← hucard, ← hratio, heq]
    linarith
  subst ℓ
  have hzb : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) ≤
      (1 : ℚ) / psiC ell :=
    HE.z_upper (Fintype.card F) (Fintype.card Z) hsodd hminFft hq2s hcardZdvd hcardZne hℓquot
  have hz : (psi Z : ℚ) / psiC (Fintype.card F) ≤
      (1 : ℚ) / psiC ell := hzZ.trans hzb
  have hu : (Fintype.card P : ℚ) / psiC (Fintype.card P) ≤ u p 1 := by
    have hub := HE.u_upper_at_ell r a hrprime hqr hℓpred ha
    rw [u] at hub
    rwa [← hcardPpow] at hub
  -- the equality forcing
  have heqcorner :
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi Z : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) =
        (1 - u p 1) * ((1 : ℚ) / psiC ell) + u p 1 := by
    rw [← hratio, heq]
    exact HE.c_eq_config
  obtain ⟨hueq, hzeq, hceq⟩ := linear_combination_eq_corner hu0 hu hz0 hz hcycbound
    HE.u_max_pos HE.u_max_lt_one HE.z_max_lt_one heqcorner
  -- `u` equality forces `r = p` and `a = 1`
  have hueqra : u r a = u p 1 := by
    rw [u]
    rw [← hcardPpow]
    exact hueq
  obtain ⟨hrp, ha1⟩ := HE.u_upper_eq_at_ell r a hrprime hqr hℓpred ha hueqra
  subst r
  subst a
  have hcardPp : Nat.card P = p := by
    rw [hcard, pow_one]
  -- `c = 1` forces `F` cyclic
  have hpsiFeq : psi F = psiC (Fintype.card F) := by
    have hdenne : (psiC (Fintype.card F) : ℚ) ≠ 0 := hdenFpos.ne'
    have h := hceq
    field_simp at h
    have hcast : (psi F : ℚ) = psiC (Fintype.card F) := by linarith
    exact_mod_cast hcast
  have hcycF : IsCyclic F := by
    apply isCyclic_of_psiC_le_psi
    exact hpsiFeq.symm.le
  -- `z` equality sandwich
  have hzCeq : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) =
      (1 : ℚ) / psiC ell :=
    le_antisymm hzb (hzeq ▸ hzZ)
  obtain ⟨hfactell, hZell⟩ := HE.z_upper_eq (Fintype.card F) (Fintype.card Z)
    hsodd hminFft hq2s hcardZdvd hcardZne hℓquot hzCeq
  -- transport to `Nat.card` statements and apply the extremal assembly
  have hfactellnat : (Nat.card F).factorization ell = 1 := by
    have h : (Fintype.card F).factorization ell = 1 := hfactell
    rwa [Nat.card_eq_fintype_card]
  have hZellnat : Nat.card (centralizerIn P F) * ell = Nat.card F := by
    have h : Fintype.card Z * ell = Fintype.card F := hZell
    have h2 : Nat.card Z * ell = Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using h
    dsimp [Z] at h2
    exact h2
  exact step4b_extremal_primePrime HE.p_prime HE.ell_prime HE.ell_dvd_p_sub_one
    hcomp hcop hcardPp hcycF hZellnat hfactellnat



theorem step4_eq_primePrime_param {q ell p : ℕ} {c : ℚ} (HE : PrimePrimeEqualityHypothesesV3 q ell p c)
    {G : Type u} [Group G] [Fintype G]
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hrdvd : r ∣ Nat.card G)
    (P : Sylow r G) [P.Normal] [IsCyclic P]
    (heq : psiRatio G = c)
    (hrec : ∀ {K : Type u} [Group K] [Fintype K],
      Fintype.card K < Fintype.card G →
      ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ 2 ∣ Fintype.card K →
      ¬ Group.IsNilpotent K → psiRatio K = c → IsPrimePrimeExtremalAt ell p K) :
    IsPrimePrimeExtremalAt ell p G := by
  classical
  obtain ⟨F, hcomp, hexp, hcardG, hcop, hoddF, hq2F, hminF⟩ :=
    step4_setup_param (G := G) HE.base.q_prime hqr hrprime hodd hqmin hq2 hrdvd P
  obtain ⟨a, ha, hcard⟩ := hexp
  by_cases hcentral : ∀ f : F, f ∈ centralizerIn (P : Subgroup G) F
  · -- Step 4a: the complement centralises `P`; use the recursion on `F`
    have hFnil : ¬ Group.IsNilpotent F :=
      not_nilpotent_of_centralising_complement (G := G) hcomp hcentral hnonnil
    have hoddFf : ¬ 2 ∣ Fintype.card F := by
      intro h2
      have h2nat : 2 ∣ Nat.card F := by
        simpa [Nat.card_eq_fintype_card] using h2
      exact hoddF.not_two_dvd_nat h2nat
    have hq2Ff : q ^ 2 ∣ Fintype.card F := by
      simpa [Nat.card_eq_fintype_card] using hq2F
    have hminFf : (Fintype.card F).minFac = q := by
      simpa [Nat.card_eq_fintype_card] using hminF
    have hcardPpow : Fintype.card P = r ^ a := by
      have hnat : Nat.card P = r ^ a := hcard
      simpa [Nat.card_eq_fintype_card] using hnat
    have hcardPgt1 : 1 < Fintype.card P := by
      rw [hcardPpow]
      exact Nat.one_lt_pow ha.ne' hrprime.one_lt
    have hcardlt : Fintype.card F < Fintype.card G := by
      have hcardGft : Fintype.card G = Fintype.card P * Fintype.card F := by
        have h := hcardG
        repeat rw [Nat.card_eq_fintype_card] at h
        exact h
      rw [hcardGft]
      exact lt_mul_of_one_lt_left Fintype.card_pos hcardPgt1
    have hratioeq : psiRatio G = psiRatio F :=
      psiRatio_eq_of_centralising_complement (P := (P : Subgroup G)) (F := F)
        hrprime ha hcard hcomp hcop hcentral
    have heqF : psiRatio F = c := by
      rw [hratioeq] at heq
      exact heq
    have hFext : IsPrimePrimeExtremalAt ell p F :=
      hrec hcardlt hoddFf hminFf hq2Ff hFnil heqF
    exact step4a_eq_primePrime HE.p_prime HE.ell_prime hrprime ha hcard hcomp hcop hcentral hFext
  · -- Step 4b: the noncentralising case
    push_neg at hcentral
    obtain ⟨f, hf⟩ := hcentral
    have hproper : centralizerIn (P : Subgroup G) F ≠ ⊤ := by
      intro htop
      have hfmem : f ∈ centralizerIn (P : Subgroup G) F := by
        rw [htop]
        trivial
      exact hf hfmem
    exact step4b_eq_primePrime_param HE hrprime hqr ha hcard hcomp hcop hoddF hq2F hminF hproper heq


theorem psiRatio_eq_of_isPrimePrimeExtremalAt {q ell p : ℕ} {c : ℚ}
    (HE : PrimePrimeEqualityHypothesesV3 q ell p c)
    (G : Type u) [Group G] [Fintype G]
    (hext : IsPrimePrimeExtremalAt ell p G) :
    psiRatio G = c := by
  classical
  obtain ⟨m, hmpos, hmcop, E, ⟨e⟩⟩ := hext
  haveI : NeZero p := ⟨HE.p_prime.ne_zero⟩
  haveI : NeZero ell := ⟨HE.ell_prime.ne_zero⟩
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hpsi : psi G = psi (E.group × cyclicZMod m) := psi_mulEquiv e
  have hcardG : Fintype.card G = Fintype.card (E.group × cyclicZMod m) :=
    Fintype.card_congr e.toEquiv
  have hcop_lp_m : (ell * p).Coprime m := hmcop.symm
  have hcop_p_m : p.Coprime m :=
    hcop_lp_m.of_dvd_left (dvd_mul_left p ell)
  have hcop_ell_m : ell.Coprime m :=
    hcop_lp_m.of_dvd_left (dvd_mul_right ell p)
  have hcop_card_m : (p * ell).Coprime m :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_p_m, hcop_ell_m⟩
  have hcoptype : (Fintype.card E.group).Coprime (Fintype.card (cyclicZMod m)) := by
    rw [E.card_group]
    have hmcard : Fintype.card (cyclicZMod m) = m := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_cyclicZMod m
    rw [hmcard]
    exact hcop_card_m
  have hprod : psiRatio (E.group × cyclicZMod m) =
      (1 - u p 1) * ((1 : ℚ) / psiC ell) + u p 1 := by
    rw [psiRatio_prod_of_coprime _ _ hcoptype,
      E.psiRatio_group_formula HE.p_prime HE.ell_prime HE.ell_dvd_p_sub_one,
      psiRatio_of_cyclic, mul_one]
  have hratioG : psiRatio G = psiRatio (E.group × cyclicZMod m) := by
    dsimp [psiRatio]
    rw [hpsi, hcardG]
  exact hratioG.trans (hprod.trans HE.c_eq_config.symm)

theorem equality_imp_isPrimePrimeExtremalAt {q ell p : ℕ} {c : ℚ}
    (HE : PrimePrimeEqualityHypothesesV3 q ell p c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G)
    (heqG : psiRatio G = c) :
    IsPrimePrimeExtremalAt ell p G := by
  classical
  have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H = n →
      ¬ 2 ∣ Fintype.card H → (Fintype.card H).minFac = q → q ^ 2 ∣ Fintype.card H →
      ¬ Group.IsNilpotent H → psiRatio H = c → IsPrimePrimeExtremalAt ell p H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hgr hfin hcard hoddH hqminH hq2H hnnH heqH
      have hge : c ≤ psiRatio H := le_of_eq heqH.symm
      have hrec : ∀ {K : Type u} [Group K] [Fintype K],
          Fintype.card K < Fintype.card H →
          ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ 2 ∣ Fintype.card K →
          ¬ Group.IsNilpotent K → psiRatio K = c →
          IsPrimePrimeExtremalAt ell p K := by
        intro K hgrK hfinK hlt hoddK hqminK hq2K hnnK heqK
        have hltn : Fintype.card K < n := by
          rw [← hcard]
          exact hlt
        exact ih (Fintype.card K) hltn rfl hoddK hqminK hq2K hnnK heqK
      let r : ℕ := (Fintype.card H).maxPrimeFac
      have hrdef : (Fintype.card H).maxPrimeFac = r := rfl
      obtain ⟨hrprime, hqr⟩ := largest_prime_factor_prime_and_gt_minFac
        (G := H) HE.base.q_prime hoddH hqminH hq2H hnnH hrdef
      have hqge5 : 5 ≤ q := HE.base.q_ge_five
      have hqne2 : q ≠ 2 := by omega
      have hrne2 : r ≠ 2 := by omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
      obtain ⟨tr, htr⟩ := hrodd
      have hqodd : Odd q := HE.base.q_prime.odd_of_ne_two hqne2
      obtain ⟨tq, htq⟩ := hqodd
      have hrge5 : 5 ≤ r := by omega
      have hrdvdF : r ∣ Fintype.card H := by
        rw [← hrdef]
        exact Nat.maxPrimeFac_dvd
      have hrdvd : r ∣ Nat.card H := by
        simpa [Nat.card_eq_fintype_card] using hrdvdF
      have hoddNat : ¬ 2 ∣ Nat.card H := by
        intro h2
        exact hoddH (by simpa [Nat.card_eq_fintype_card] using h2)
      obtain ⟨x, hxlt⟩ :=
        exists_zpowers_index_lt_four_of_large_ratio_of_ge_param (G := H)
          HE.base.q_prime HE.base.c_pos hqminH hrdef
          (HE.base.step1 r hrprime hqr) hge
      have htri1 := step1_prime_trichotomy HE.base.q_prime HE.base.q_ge_five hrprime
        (G := H) hoddNat hqminH hrdvd x hxlt
      rcases htri1 with hidxeq | hnormal | hexceptional
      · obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
          thm31Statement_proved hrdef x hidxeq
        rcases htri with hPcyclic | hnil | hcase3
        · letI := hPnormal
          letI := hPcyclic
          exact step4_eq_primePrime_param HE (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
            P heqH hrec
        · exact absurd hnil hnnH
        · exact (false_of_primeIndexCase3_of_ge_with_dvd (G := H) HE.base.case3 hqminH
            hrprime hqr hrge5 P F hcase3 hge).elim
      · obtain ⟨P, hPnormal, hPcyclic⟩ := hnormal
        letI := hPnormal
        letI := hPcyclic
        exact step4_eq_primePrime_param HE (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
          P heqH hrec
      · obtain ⟨P, hPcyclic, hcount, hNC⟩ := hexceptional
        have hminmax : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Fintype.card H → q ≤ ℓ ∧ ℓ ≤ r := by
          intro ℓ hℓprime hℓdvd
          constructor
          · have hminle : (Fintype.card H).minFac ≤ ℓ :=
              Nat.minFac_le_of_dvd hℓprime.two_le hℓdvd
            rwa [hqminH] at hminle
          · have hcardne : Fintype.card H ≠ 0 := Fintype.card_ne_zero
            rw [← hrdef]
            exact Nat.le_maxPrimeFac hcardne hℓprime hℓdvd
        have hnonnormbound :=
          psiRatio_le_of_card_sylow_eq_two_mul_add_one (G := H)
            HE.base.q_prime hrprime hoddH hminmax hrdvdF P hNC hcount
        have hradd2 : q + 2 ≤ r :=
          add_two_le_of_odd_primes_lt HE.base.q_prime HE.base.q_ge_five hrprime hqr
        have hfirstle :=
          inv_sq_sub_add_one_le_of_ge_add_two (q := q) (r := r) hradd2
        have hboundle : 1 / ((r : ℚ) ^ 2 - r + 1) + ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 ≤
            1 / ((q : ℚ) ^ 2 + 3 * q + 3) + ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 :=
          add_le_add hfirstle le_rfl
        have hpsilt : psiRatio H < c :=
          lt_of_le_of_lt (hnonnormbound.trans hboundle) HE.base.nonnormal
        rw [heqH] at hpsilt
        exact ((lt_irrefl c) hpsilt).elim
  exact key (Fintype.card G) rfl hodd hqmin hq2 hnn heqG

theorem primePrime_equality_iff_at {q ell p : ℕ} {c : ℚ}
    (HE : PrimePrimeEqualityHypothesesV3 q ell p c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G = c ↔ IsPrimePrimeExtremalAt ell p G :=
  ⟨fun heq => equality_imp_isPrimePrimeExtremalAt HE G hodd hqmin hq2 hnn heq,
    psiRatio_eq_of_isPrimePrimeExtremalAt HE G⟩

end PsiQ2
