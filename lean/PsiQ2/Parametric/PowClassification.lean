import PsiQ2.Parametric.Classification
import PsiQ2.Parametric.PowExtremal

/-!
# Structure theorems for the `qᵏ` extremal shape (GT Brief 15)

The two assembly steps of the parametric classification, for the group
`(C_p ⋊ C_{qᵏ}) × C_m` with an arbitrary exponent `k ≥ 1` in place of `2`.
Both are purely group-theoretic and unconditional.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- **Step 4b structure for `qᵏ`.**  If `P` is normal cyclic of prime order
`pE`, the complement `F` is cyclic, the centraliser of `P` in `F` has index `q`
and the exponent of `q` in `|F|` is `k ≥ 1`, then `G` is
`(C_{pE} ⋊ C_{qᵏ}) × C_m`. -/
theorem step4b_extremal_pow {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {pE q k : ℕ} (hpE : pE.Prime) (hq : q.Prime) (hdiv : q ∣ pE - 1)
    (hk : 1 ≤ k)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcardPp : Nat.card P = pE)
    (hcycF : IsCyclic F)
    (hZq : Nat.card (centralizerIn P F) * q = Nat.card F)
    (hfactq : (Nat.card F).factorization q = k) :
    IsPowExtremalAt q k pE G := by
  classical
  -- ## Cardinality arithmetic for `m`
  have hcardFpos : 0 < Nat.card F := Nat.card_pos
  have hqkF : q ^ k ∣ Nat.card F := hfactq ▸ Nat.ordProj_dvd (Nat.card F) q
  have hqkpos : 0 < q ^ k := pow_pos hq.pos k
  have hqkle : q ^ k ≤ Nat.card F := Nat.le_of_dvd hcardFpos hqkF
  set m : ℕ := Nat.card F / q ^ k with hm
  have hmpos : 0 < m := Nat.div_pos hqkle hqkpos
  have hmne : m ≠ 0 := hmpos.ne'
  have hcardFqkm : Nat.card F = q ^ k * m := by
    rw [hm]
    exact (Nat.mul_div_cancel' hqkF).symm
  have hnotq : ¬ q ∣ m := by
    intro hqm
    obtain ⟨t, ht⟩ := hqm
    have hqk1dvd : q ^ (k + 1) ∣ Nat.card F := by
      refine ⟨t, ?_⟩
      rw [hcardFqkm, ht]
      ring
    have hlek1 : k + 1 ≤ (Nat.card F).factorization q := by
      have hne : Nat.card F ≠ 0 := by omega
      exact (hq.pow_dvd_iff_le_factorization hne).mp hqk1dvd
    omega
  have hcopqm : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hnotq
  have hnotp : ¬ pE ∣ m := by
    intro hpm
    have hpF : pE ∣ Nat.card F := by
      rw [hcardFqkm]
      exact dvd_mul_of_dvd_right hpm (q ^ k)
    have hcopp : Nat.Coprime pE (Nat.card F) := hcardPp ▸ hcop
    exact (hpE.coprime_iff_not_dvd.mp hcopp) hpF
  have hcopmpq : Nat.Coprime m (pE * q) := by
    have hcopmq : Nat.Coprime m q := hcopqm.symm
    have hcopmp : Nat.Coprime m pE :=
      (hpE.coprime_iff_not_dvd.mpr hnotp).symm
    exact hcopmp.mul_right hcopmq
  refine ⟨hk, m, hmpos, hcopmpq, ?_⟩
  -- ## The cyclic structure of `F`
  obtain ⟨y, hy⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycF
  have hordy : orderOf y = q ^ k * m := by
    have h1 : orderOf y = Nat.card (Subgroup.zpowers y) := (Nat.card_zpowers y).symm
    rw [hy] at h1
    rw [h1, Subgroup.card_top, hcardFqkm]
  have hordym : orderOf (y ^ m) = q ^ k := by
    rw [orderOf_pow' y hmne, hordy]
    have hgcd : Nat.gcd (q ^ k * m) m = m :=
      Nat.gcd_eq_right (dvd_mul_left m (q ^ k))
    rw [hgcd, mul_comm (q ^ k) m]
    exact Nat.mul_div_cancel_left (q ^ k) hmpos
  have hordyqk : orderOf (y ^ (q ^ k)) = m := by
    rw [orderOf_pow' y (pow_ne_zero k hq.ne_zero), hordy]
    have hgcd : Nat.gcd (q ^ k * m) (q ^ k) = q ^ k :=
      Nat.gcd_eq_right (dvd_mul_right (q ^ k) m)
    rw [hgcd, mul_comm (q ^ k) m]
    exact Nat.mul_div_cancel m hqkpos
  set A' : Subgroup F := Subgroup.zpowers (y ^ m) with hA'
  set B' : Subgroup F := Subgroup.zpowers (y ^ (q ^ k)) with hB'
  have hcardA' : Nat.card A' = q ^ k := by
    rw [hA', Nat.card_zpowers, hordym]
  have hcardB' : Nat.card B' = m := by
    rw [hB', Nat.card_zpowers, hordyqk]
  have hcopqkm : Nat.Coprime (q ^ k) m := (hcopqm.pow_left k)
  have hcompAB : Subgroup.IsComplement' A' B' :=
    Subgroup.isComplement'_of_coprime (by rw [hcardA', hcardB', hcardFqkm])
      (by rw [hcardA', hcardB']; exact hcopqkm)
  -- ## The action analysis
  have hordyconj : orderOf (conjAct P F y) = q :=
    orderOf_conjAct_gen_eq_of_index hq hZq hy
  have hyqktriv : conjAct P F (y ^ (q ^ k)) = 1 := by
    have h1 : conjAct P F (y ^ (q ^ k)) = (conjAct P F y) ^ (q ^ k) := map_pow _ _ _
    rw [h1]
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hordyconj]
    exact dvd_pow_self q (by omega)
  have hyqkmem : (y ^ (q ^ k)) ∈ centralizerIn P F :=
    (conjAct_eq_one_iff_mem_centralizerIn (y ^ (q ^ k))).mp hyqktriv
  have hB'leZ : B' ≤ centralizerIn P F := by
    rw [hB']
    exact Subgroup.zpowers_le.mpr hyqkmem
  let ψ : A' →* MulAut P := (conjAct P F).comp A'.subtype
  let aA : A' := ⟨y ^ m, Subgroup.mem_zpowers (y ^ m)⟩
  have hordaA : orderOf aA = q ^ k := by
    rw [← Subgroup.orderOf_coe aA]
    exact hordym
  have hgenA' : Subgroup.zpowers aA = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hordaA, hcardA']
  have hψaA : ψ aA = (conjAct P F y) ^ m := by
    show conjAct P F (aA : F) = (conjAct P F y) ^ m
    exact map_pow _ _ _
  have hordψa : orderOf (ψ aA) = q := by
    rw [hψaA, orderOf_pow' _ hmne, hordyconj]
    have hgcd1 : Nat.gcd q m = 1 := hcopqm
    rw [hgcd1]
    exact Nat.div_one q
  have hkerq : Nat.card ψ.ker = q ^ (k - 1) := by
    have hrange : ψ.range = Subgroup.zpowers (ψ aA) := by
      rw [MonoidHom.range_eq_map, ← hgenA', MonoidHom.map_zpowers]
    have hcard := Subgroup.card_ker_mul_card_range ψ
    rw [hrange, Nat.card_zpowers, hordψa, hcardA'] at hcard
    refine Nat.eq_of_mul_eq_mul_right hq.pos (hcard.trans ?_)
    rw [← pow_succ]
    congr 1
    omega
  have : IsCyclic A' := inferInstance
  have : IsCyclic B' := inferInstance
  obtain ⟨E, eE⟩ := semidirect_pow_unique_of_cyclic hpE hq hdiv hk ψ
    hcardPp hcardA' hkerq
  -- ## The triple-product homomorphism
  have hcommpb : ∀ (b : B') (p : P), ((b : F) : G) * (p : G) = (p : G) * ((b : F) : G) := by
    intro b p
    have hbZ : (b : F) ∈ centralizerIn P F := hB'leZ b.2
    exact (mem_centralizerIn.mp hbZ p).symm
  have hcommab : ∀ (b : B') (a : A'), ((b : F) : G) * ((a : F) : G) = ((a : F) : G) * ((b : F) : G) := by
    intro b a
    have hF : (b : F) * (a : F) = (a : F) * (b : F) := by
      let _ : CommGroup F := IsCyclic.commGroup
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
          SemidirectProduct.mul_right, Subgroup.coe_mul]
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
  have : NeZero m := ⟨hmne⟩
  have hcardzm : Nat.card (cyclicZMod m) = m := natCard_cyclicZMod m
  have eB : B' ≃* cyclicZMod m :=
    mulEquivOfCyclicCardEq (by rw [hcardB', hcardzm])
  obtain ⟨eE'⟩ := eE
  exact ⟨E, ⟨(htriple.symm.trans (MulEquiv.prodCongr eE' eB))⟩⟩

/-- **Step 4a structure for `qᵏ`.**  If the complement `F` centralises the
cyclic normal Sylow subgroup `P` and is extremal, then `G` is extremal with the
same `q`, `k` and `p`. -/
theorem step4a_eq_pow {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {q k p r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hrprime : r.Prime)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcentral : ∀ f : F, f ∈ centralizerIn P F)
    (hFext : IsPowExtremalAt q k p F) :
    IsPowExtremalAt q k p G := by
  classical
  obtain ⟨hk, m', hm'pos, hm'cop, E, ⟨eFiso⟩⟩ := hFext
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero m' := ⟨hm'pos.ne'⟩
  have hcardzm' : Nat.card (cyclicZMod m') = m' := natCard_cyclicZMod m'
  have hcardE : Nat.card (E.powGroup hk) = p * q ^ k := by
    have h := E.card_powGroup hk
    rw [Nat.card_eq_fintype_card]
    exact h
  have hcardF : Nat.card F = p * q ^ k * m' := by
    have h1 : Nat.card F = Nat.card (E.powGroup hk × cyclicZMod m') :=
      Nat.card_congr eFiso.toEquiv
    rw [h1, Nat.card_prod, hcardzm', hcardE]
  have hrapos : 0 < r ^ a := pow_pos hrprime.pos a
  -- coprimality arithmetic
  have hcopra : Nat.Coprime (r ^ a) (p * q ^ k * m') := by
    have h := hcop
    rw [hcard, hcardF] at h
    exact h
  have hpqdvd : p * q ∣ p * q ^ k * m' := by
    exact (Nat.mul_dvd_mul_left p (dvd_pow_self q (by omega))).trans (dvd_mul_right _ m')
  have hcoprapq : Nat.Coprime (r ^ a) (p * q) :=
    hcopra.of_dvd_right hpqdvd
  have hcopram' : Nat.Coprime (r ^ a) m' :=
    hcopra.of_dvd_right (dvd_mul_left m' (p * q ^ k))
  -- the final exponent
  refine ⟨hk, m' * r ^ a, mul_pos hm'pos hrapos, ?_, E, ?_⟩
  · rw [Nat.coprime_mul_iff_left]
    exact ⟨hm'cop, hcoprapq⟩
  · -- the isomorphism chain
    have eG : (P × F) ≃* G := mulEquivProdOfCentralisingComplement hcomp hcentral
    have hcycprod : IsCyclic (cyclicZMod m' × P) := by
      rw [Group.isCyclic_prod_iff]
      refine ⟨inferInstance, inferInstance, ?_⟩
      rw [hcardzm', hcard]
      exact hcopram'.symm
    have : NeZero (m' * r ^ a) := ⟨(mul_pos hm'pos hrapos).ne'⟩
    have hcardcp : Nat.card (cyclicZMod m' × P) = m' * r ^ a := by
      rw [Nat.card_prod, hcardzm', hcard]
    have hcardzmcp : Nat.card (cyclicZMod (m' * r ^ a)) = m' * r ^ a :=
      natCard_cyclicZMod (m' * r ^ a)
    have ecp : (cyclicZMod m' × P) ≃* cyclicZMod (m' * r ^ a) :=
      mulEquivOfCyclicCardEq (hcardcp.trans hcardzmcp.symm)
    have chain : G ≃* (E.powGroup hk × cyclicZMod (m' * r ^ a)) :=
      (((((eG.symm.trans (MulEquiv.prodCongr (MulEquiv.refl P) eFiso)).trans
        (MulEquiv.prodAssoc.symm)).trans
        (MulEquiv.prodCongr MulEquiv.prodComm (MulEquiv.refl _))).trans
        MulEquiv.prodAssoc).trans
        (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.prodComm)).trans
        (MulEquiv.prodCongr (MulEquiv.refl _) ecp)
    exact ⟨chain⟩

end PsiQ2
