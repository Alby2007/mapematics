import PsiQ2.General.CyclicMaximality
import PsiQ2.General.CoprimeActions
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Coprime primary decomposition of an element, as powers of itself. -/
theorem exists_prime_coprime_zpow_decomposition {r : ℕ} (hr : r.Prime) (g : G) :
    ∃ y c : G,
      (∃ i : ℕ, orderOf y = r ^ i) ∧
      (orderOf c).Coprime r ∧
      Commute y c ∧
      y * c = g ∧
      y ∈ Subgroup.zpowers g ∧
      c ∈ Subgroup.zpowers g := by
  classical
  let n : ℕ := orderOf g
  let a : ℕ := ordProj[r] n
  let b : ℕ := ordCompl[r] n
  have hn0 : n ≠ 0 := orderOf_pos g |>.ne'
  have hnab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n r
  have hab : a.Coprime b := by
    have hbnot : ¬ r ∣ b := Nat.not_dvd_ordCompl hr hn0
    have hrb : r.Coprime b := (Nat.coprime_or_dvd_of_prime hr b).resolve_right hbnot
    dsimp [a]
    exact hrb.pow_left _
  let u : ℤ := a.gcdA b
  let v : ℤ := a.gcdB b
  have hbezout : (a : ℤ) * u + (b : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [Nat.coprime_iff_gcd_eq_one.mp hab] at h
    exact h.symm
  have hba : (b : ℤ) * v + (a : ℤ) * u = 1 := by
    linarith
  have huI : IsCoprime u (b : ℤ) := by
    dsimp [u]
    exact Int.isCoprime_gcdA (Nat.Coprime.isCoprime hab)
  have hvI : IsCoprime v (a : ℤ) := by
    dsimp [v]
    exact Int.isCoprime_gcdB (Nat.Coprime.isCoprime hab)
  have hu_cop : u.natAbs.Coprime b := by
    simpa using Int.isCoprime_iff_nat_coprime.mp huI
  have hv_cop : v.natAbs.Coprime a := by
    simpa using Int.isCoprime_iff_nat_coprime.mp hvI
  let y : G := g ^ ((b : ℤ) * v)
  let c : G := g ^ ((a : ℤ) * u)
  have hyorder : orderOf y = a := by
    have hnatAbs : (((b : ℤ) * v).natAbs) = b * v.natAbs := by
      rw [Int.natAbs_mul]
      simp
    have hgcd : n.gcd (((b : ℤ) * v).natAbs) = b := by
      rw [hnatAbs, ← hnab, mul_comm b v.natAbs]
      change (a * b).gcd (v.natAbs * b) = b
      have hg := Nat.gcd_mul_right a b v.natAbs
      rw [(Nat.coprime_comm.mp hv_cop).gcd_eq_one, one_mul] at hg
      exact hg
    calc
      orderOf y = n / n.gcd (((b : ℤ) * v).natAbs) :=
        orderOf_zpow g ((b : ℤ) * v)
      _ = n / b := by rw [hgcd]
      _ = a := by
        rw [← hnab, mul_comm a b]
        exact Nat.mul_div_cancel_left a (Nat.ordCompl_pos r hn0)
  have hcorder : orderOf c = b := by
    have hnatAbs : (((a : ℤ) * u).natAbs) = a * u.natAbs := by
      rw [Int.natAbs_mul]
      simp
    have hgcd : n.gcd (((a : ℤ) * u).natAbs) = a := by
      rw [hnatAbs, ← hnab]
      have hg := Nat.gcd_mul_left a b u.natAbs
      have hu' : b.gcd u.natAbs = 1 := by
        rw [Nat.gcd_comm]
        exact hu_cop.gcd_eq_one
      rw [hu', mul_one] at hg
      exact hg
    calc
      orderOf c = n / n.gcd (((a : ℤ) * u).natAbs) :=
        orderOf_zpow g ((a : ℤ) * u)
      _ = n / a := by rw [hgcd]
      _ = b := by
        rw [← hnab]
        exact Nat.mul_div_cancel_left b (Nat.ordProj_pos n r)
  refine ⟨y, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨n.factorization r, hyorder⟩
  · rw [hcorder]
    exact (Nat.coprime_comm.mp (Nat.coprime_ordCompl hr hn0))
  · exact (Commute.refl g).zpow_zpow _ _
  · calc
      y * c = g ^ (((b : ℤ) * v) + (a : ℤ) * u) := by
        dsimp [y, c]
        rw [← zpow_add]
      _ = g ^ (1 : ℤ) := by rw [hba]
      _ = g := zpow_one g
  · exact Subgroup.mem_zpowers_iff.mpr ⟨(b : ℤ) * v, rfl⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨(a : ℤ) * u, rfl⟩

/-- Weighted finite-type domination through an injection. -/
lemma sum_le_sum_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℕ) (g : β → ℕ) (F : α → β) (hF : Function.Injective F)
    (hfg : ∀ a, f a ≤ g (F a)) :
    (∑ a, f a) ≤ ∑ b, g b := by
  classical
  calc
    (∑ a, f a) ≤ ∑ a, g (F a) := Finset.sum_le_sum fun a _ => hfg a
    _ = ∑ b ∈ Finset.univ.image F, g b := by
      rw [Finset.sum_image (fun x _ y _ h => hF h)]
    _ ≤ ∑ b, g b := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun x _ _ => Nat.zero_le _

/-- Elements of coprime order lie in the kernel complement supplied by Burnside's
transfer complement theorem. -/
lemma mem_ker_transferSylow_of_coprime_order {r : ℕ} (hr : r.Prime)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    {x : G} (hx : (orderOf x).Coprime r) :
    x ∈ (MonoidHom.transferSylow P hNC).ker := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  have hcomp : Subgroup.IsComplement' M P :=
    MonoidHom.ker_transferSylow_isComplement' P hNC
  let e : (G ⧸ M) ≃* P := hcomp.symm.QuotientMulEquiv
  let q : G ⧸ M := QuotientGroup.mk' M x
  have hporder : ∃ j, orderOf (e q) = r ^ j :=
    P.isPGroup.exists_orderOf_eq_pow (e q)
  obtain ⟨j, hj⟩ := hporder
  have hqorder : orderOf q = r ^ j := by
    rw [← hj]
    exact (MulEquiv.orderOf_eq e q).symm
  have hqdvd : orderOf q ∣ orderOf x := by
    dsimp [q]
    exact orderOf_map_dvd (QuotientGroup.mk' M) x
  have hcopq : (orderOf q).Coprime (orderOf x) := by
    rw [hqorder]
    exact (hx.pow_right j).symm
  have hqoneord : orderOf q = 1 := hcopq.eq_one_of_dvd hqdvd
  have hqone : q = 1 := orderOf_eq_one_iff.mp hqoneord
  exact (QuotientGroup.eq_one_iff x).mp hqone


/-- The prime-power elements of a finite group. -/
abbrev PrimePowerElement (r : ℕ) (G : Type*) [Group G] :=
  {y : G // ∃ i : ℕ, orderOf y = r ^ i}

/-- Overcounting element orders by the commuting primary decomposition.  Every
element is represented by its `r`-part and the part of coprime order, and the
coprime part lies in the Burnside normal complement. -/
theorem psi_le_sum_primePower_centralizer {r : ℕ} (hr : r.Prime)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    psi G ≤ ∑ y : PrimePowerElement r G,
      orderOf (y : G) * psi (centralizerIn (Subgroup.zpowers (y : G))
        ((MonoidHom.transferSylow P hNC).ker)) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let REl := PrimePowerElement r G
  let Cent (y : REl) := centralizerIn (Subgroup.zpowers (y : G)) M
  let D := Σ y : REl, Cent y
  let Fmap : D → G := fun d => (d.1 : G) * ((d.2 : M) : G)
  have hMnot : ¬ r ∣ Nat.card M :=
    MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hrM : r.Coprime (Nat.card M) := hr.coprime_iff_not_dvd.mpr hMnot
  have horder (d : D) :
      orderOf (Fmap d) = orderOf (d.1 : G) * orderOf (((d.2 : M) : G)) := by
    obtain ⟨i, hi⟩ := d.1.2
    have hcomm : Commute (d.1 : G) (((d.2 : M) : G)) := by
      exact (mem_centralizerIn.mp d.2.2) ⟨(d.1 : G), Subgroup.mem_zpowers _⟩
    have hcoporders : (orderOf (d.1 : G)).Coprime (orderOf (((d.2 : M) : G))) := by
      have hdivM : orderOf (((d.2 : M) : G)) ∣ Nat.card M := by
        rw [Subgroup.orderOf_coe (H := M) ((d.2 : M))]
        exact orderOf_dvd_natCard _
      have hrcop : r.Coprime (orderOf (((d.2 : M) : G))) :=
        Nat.Coprime.coprime_dvd_right hdivM hrM
      rw [hi]
      exact hrcop.pow_left i
    exact hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcoporders
  have hsurj : Function.Surjective Fmap := by
    intro g
    obtain ⟨y, c, hypow, hccop, _hcomm, hyc, hyzg, hczg⟩ :=
      exists_prime_coprime_zpow_decomposition (G := G) hr g
    have hcM : c ∈ M := mem_ker_transferSylow_of_coprime_order (G := G) hr P hNC hccop
    let yy : REl := ⟨y, hypow⟩
    have hzy_le : Subgroup.zpowers y ≤ Subgroup.zpowers g :=
      Subgroup.zpowers_le.mpr hyzg
    have hcent : (⟨c, hcM⟩ : M) ∈ Cent yy := by
      rw [mem_centralizerIn]
      intro x
      have hxg : (x : G) ∈ Subgroup.zpowers g := hzy_le x.2
      exact commute_of_mem_zpowers_of_commute (Commute.refl g) hxg hczg
    refine ⟨⟨yy, ⟨⟨c, hcM⟩, hcent⟩⟩, ?_⟩
    exact hyc
  let sec : G → D := fun g => Classical.choose (hsurj g)
  have hsec : ∀ g, Fmap (sec g) = g := fun g => Classical.choose_spec (hsurj g)
  have hsecinj : Function.Injective sec := by
    intro a b hab
    have ha := hsec a
    have hb := hsec b
    rw [hab] at ha
    exact ha.symm.trans hb
  have hcompare : (∑ g : G, orderOf g) ≤ ∑ d : D, orderOf (Fmap d) := by
    exact sum_le_sum_of_injective (fun g : G => orderOf g) (fun d : D => orderOf (Fmap d))
      sec hsecinj (fun g => by rw [hsec g])
  have hsum : (∑ d : D, orderOf (Fmap d)) =
      ∑ y : REl, orderOf (y : G) * psi (Cent y) := by
    calc
      (∑ d : D, orderOf (Fmap d)) =
          ∑ y : REl, ∑ z : Cent y, orderOf (Fmap ⟨y, z⟩) := by
        rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
      _ = ∑ y : REl, ∑ z : Cent y,
            orderOf (y : G) * orderOf (((z : M) : G)) := by
        refine Finset.sum_congr rfl ?_
        intro y _
        refine Finset.sum_congr rfl ?_
        intro z _
        exact horder ⟨y, z⟩
      _ = ∑ y : REl, orderOf (y : G) * psi (Cent y) := by
        refine Finset.sum_congr rfl ?_
        intro y _
        calc
          (∑ z : Cent y, orderOf (y : G) * orderOf (((z : M) : G)))
              = orderOf (y : G) * (∑ z : Cent y, orderOf (((z : M) : G))) := by
            rw [Finset.mul_sum]
          _ = orderOf (y : G) * psi (Cent y) := by
            congr 1
            dsimp [psi]
            refine Finset.sum_congr rfl ?_
            intro z _
            exact (Subgroup.orderOf_coe (H := M) (z : M)).trans
              (Subgroup.orderOf_coe (H := Cent y) z)
  calc
    psi G = ∑ g : G, orderOf g := rfl
    _ ≤ ∑ d : D, orderOf (Fmap d) := hcompare
    _ = ∑ y : REl, orderOf (y : G) * psi (Cent y) := hsum
    _ = ∑ y : PrimePowerElement r G,
          orderOf (y : G) * psi (centralizerIn (Subgroup.zpowers (y : G)) M) := rfl


/-- The cyclic subgroup generated by an `r`-power-order element is an `r`-group. -/
lemma isPGroup_zpowers_of_primePower {r : ℕ} {y : G}
    (hy : ∃ i : ℕ, orderOf y = r ^ i) :
    IsPGroup r (Subgroup.zpowers y) := by
  obtain ⟨i, hi⟩ := hy
  rw [isPGroup_iff_orderOf_dvd_pow]
  intro z
  use i
  have hzdiv : orderOf (z : G) ∣ orderOf y := orderOf_dvd_of_mem_zpowers z.2
  rw [hi] at hzdiv
  rwa [Subgroup.orderOf_coe z] at hzdiv

/-- Overcounting the orders of all `r`-power elements by the Sylow
`r`-subgroups.  The cyclic-maximality theorem is applied to each Sylow
subgroup. -/
theorem sum_orderOf_primePower_le_cardSylow_mul_psiC {r : ℕ} (hr : r.Prime) :
    (∑ y : PrimePowerElement r G, orderOf (y : G)) ≤
      Nat.card (Sylow r G) *
        psiC (r ^ (Nat.card G).factorization r) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have : Finite (Sylow r G) :=
    Finite.of_injective (fun Q : Sylow r G => (Q : Subgroup G)) (fun x y h => Sylow.ext h)
  let T := Σ Q : Sylow r G, Q
  let a : ℕ := (Nat.card G).factorization r
  have chooseQspec : ∀ y : PrimePowerElement r G, ∃ Q : Sylow r G,
      Subgroup.zpowers (y : G) ≤ (Q : Subgroup G) := by
    intro y
    exact (isPGroup_zpowers_of_primePower (G := G) y.2).exists_le_sylow
  let chooseQ : PrimePowerElement r G → Sylow r G := fun y =>
    Classical.choose (chooseQspec y)
  have hchoose : ∀ y : PrimePowerElement r G,
      Subgroup.zpowers (y : G) ≤ ((chooseQ y : Sylow r G) : Subgroup G) := fun y =>
    Classical.choose_spec (chooseQspec y)
  let F : PrimePowerElement r G → T := fun y =>
    ⟨chooseQ y, ⟨(y : G), hchoose y (Subgroup.mem_zpowers _)⟩⟩
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : T => (z.2 : G)) hxy
  have hcompare := sum_le_sum_of_injective
    (fun y : PrimePowerElement r G => orderOf (y : G))
    (fun z : T => orderOf (z.2 : G)) F hFinj (fun y => le_rfl)
  have hsumT : (∑ z : T, orderOf (z.2 : G)) =
      ∑ Q : Sylow r G, psi (Q : Subgroup G) := by
    calc
      (∑ z : T, orderOf (z.2 : G)) =
          ∑ Q : Sylow r G, ∑ x : Q, orderOf (x : G) := by
        rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
      _ = ∑ Q : Sylow r G, psi (Q : Subgroup G) := by
        refine Finset.sum_congr rfl ?_
        intro Q _
        dsimp [psi]
        refine Finset.sum_congr rfl ?_
        intro x _
        exact Subgroup.orderOf_coe x
  have hboundQ : ∀ Q : Sylow r G, psi (Q : Subgroup G) ≤ psiC (r ^ a) := by
    intro Q
    have hcard : Nat.card (Q : Subgroup G) = r ^ a := by
      dsimp [a]
      exact Sylow.card_eq_multiplicity Q
    have hpsi := aaiStatement_proved (H := (Q : Subgroup G))
    rwa [← Nat.card_eq_fintype_card, hcard] at hpsi
  calc
    (∑ y : PrimePowerElement r G, orderOf (y : G)) ≤ ∑ z : T, orderOf (z.2 : G) := hcompare
    _ = ∑ Q : Sylow r G, psi (Q : Subgroup G) := hsumT
    _ ≤ ∑ _Q : Sylow r G, psiC (r ^ a) := Finset.sum_le_sum fun Q _ => hboundQ Q
    _ = Nat.card (Sylow r G) * psiC (r ^ a) := by
      rw [Finset.sum_const, Finset.card_univ]
      simp [Nat.card_eq_fintype_card]
    _ = Nat.card (Sylow r G) *
          psiC (r ^ (Nat.card G).factorization r) := rfl


/-- Central `r`-power elements are exactly the elements of the intersection of
the center with any chosen Sylow `r`-subgroup; in particular their order sum is
bounded by the sum over that intersection. -/
theorem sum_orderOf_central_primePower_le_psi_center_inf_sylow {r : ℕ} (hr : r.Prime)
    (P : Sylow r G) :
    (∑ y ∈ (Finset.univ : Finset (PrimePowerElement r G)).filter
          (fun y => ((y : PrimePowerElement r G) : G) ∈ Subgroup.center G),
        orderOf (y : G)) ≤
      psi ↥((Subgroup.center G) ⊓ (P : Subgroup G)) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let CE := {y : PrimePowerElement r G // ((y : PrimePowerElement r G) : G) ∈ Subgroup.center G}
  let Zr : Subgroup G := (Subgroup.center G) ⊓ (P : Subgroup G)
  have hrewrite :
      (∑ y ∈ (Finset.univ : Finset (PrimePowerElement r G)).filter
            (fun y => ((y : PrimePowerElement r G) : G) ∈ Subgroup.center G),
          orderOf (y : G)) =
        ∑ y : CE, orderOf ((y : PrimePowerElement r G) : G) := by
    exact Finset.sum_subtype _ (fun x => by simp) _
  let F : CE → Zr := fun y => ⟨(((y : PrimePowerElement r G) : G)), by
    have hycentral : ((y : PrimePowerElement r G) : G) ∈ Subgroup.center G := y.2
    have hzle : Subgroup.zpowers (((y : PrimePowerElement r G) : G)) ≤ Subgroup.center G :=
      Subgroup.zpowers_le.mpr hycentral
    have hnorm : (Subgroup.zpowers (((y : PrimePowerElement r G) : G))).Normal :=
      Subgroup.normal_of_le_center hzle
    haveI : (Subgroup.zpowers (((y : PrimePowerElement r G) : G))).Normal := hnorm
    have hpg : IsPGroup r (Subgroup.zpowers (((y : PrimePowerElement r G) : G))) :=
      isPGroup_zpowers_of_primePower (G := G) (y : PrimePowerElement r G).2
    have hleP : Subgroup.zpowers (((y : PrimePowerElement r G) : G)) ≤ (P : Subgroup G) :=
      hpg.le_sylow_of_normal P
    exact ⟨hycentral, hleP (Subgroup.mem_zpowers _)⟩⟩
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Zr => (z : G)) hxy
  have hcompare := sum_le_sum_of_injective
    (fun y : CE => orderOf ((y : PrimePowerElement r G) : G))
    (fun z : Zr => orderOf (z : G)) F hFinj (fun y => le_rfl)
  have htarget : (∑ z : Zr, orderOf (z : G)) = psi Zr := by
    dsimp [psi]
    refine Finset.sum_congr rfl ?_
    intro z _
    exact Subgroup.orderOf_coe z
  rw [hrewrite]
  exact hcompare.trans_eq htarget


/-- The central `r`-subgroup inside a non-normal Sylow subgroup has strictly
smaller exponent than the Sylow subgroup. -/
theorem exists_card_center_inf_sylow_pow_lt {r : ℕ} (hr : r.Prime)
    (P : Sylow r G) (hcount : Nat.card (Sylow r G) = 2 * r + 1) :
    ∃ e : ℕ, e < (Nat.card G).factorization r ∧
      Nat.card ↥((Subgroup.center G) ⊓ (P : Subgroup G)) = r ^ e := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have : Finite (Sylow r G) :=
    Finite.of_injective (fun Q : Sylow r G => (Q : Subgroup G)) (fun x y h => Sylow.ext h)
  let Zr : Subgroup G := (Subgroup.center G) ⊓ (P : Subgroup G)
  have hZne : Zr ≠ (P : Subgroup G) := by
    intro hZP
    have hPcenter : (P : Subgroup G) ≤ Subgroup.center G := by
      rw [← hZP]
      exact inf_le_left
    have hPnormal : (P : Subgroup G).Normal := Subgroup.normal_of_le_center hPcenter
    letI := Sylow.unique_of_normal P hPnormal
    have hone : Nat.card (Sylow r G) = 1 := Nat.card_unique
    rw [hcount] at hone
    have hrpos : 0 < r := hr.pos
    omega
  have hZle : Zr ≤ (P : Subgroup G) := inf_le_right
  have hZpg : IsPGroup r Zr :=
    P.isPGroup.of_injective (Subgroup.inclusion hZle) (Subgroup.inclusion_injective hZle)
  let a : ℕ := (Nat.card G).factorization r
  obtain ⟨e, he⟩ := hZpg.exists_card_eq
  use e
  have hcardP : Nat.card (P : Subgroup G) = r ^ a := by
    dsimp [a]
    exact Sylow.card_eq_multiplicity P
  have hdvd : Nat.card Zr ∣ Nat.card (P : Subgroup G) :=
    Subgroup.card_dvd_of_injective (Subgroup.inclusion hZle) (Subgroup.inclusion_injective hZle)
  have hcardle : Nat.card Zr ≤ Nat.card (P : Subgroup G) :=
    Nat.le_of_dvd (Nat.card_pos) hdvd
  have hcardne : Nat.card Zr ≠ Nat.card (P : Subgroup G) := by
    intro hcard
    exact hZne (Subgroup.eq_of_le_of_card_ge hZle (Nat.le_of_eq hcard.symm))
  have hcardlt : Nat.card Zr < Nat.card (P : Subgroup G) :=
    lt_of_le_of_ne hcardle hcardne
  constructor
  · rw [he, hcardP] at hcardlt
    exact (Nat.pow_lt_pow_iff_right hr.one_lt).mp hcardlt
  · exact he


/-- With the Burnside complement `M`, the conjugation action of `M` on the
Sylow `r`-subgroups is transitive.  Orbit-stabilizer therefore identifies the
number of Sylow subgroups with the index of the centralizing subgroup of `M`. -/
theorem centralizerIn_sylow_index_eq_card_sylow {r : ℕ} (hr : r.Prime)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    (centralizerIn (P : Subgroup G) ((MonoidHom.transferSylow P hNC).ker)).index =
      Nat.card (Sylow r G) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have : Finite (Sylow r G) :=
    Finite.of_injective (fun Q : Sylow r G => (Q : Subgroup G)) (fun x y h => Sylow.ext h)
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  have hcomp : Subgroup.IsComplement' M P :=
    MonoidHom.ker_transferSylow_isComplement' P hNC
  letI : MulAction M (Sylow r G) := MulAction.compHom (Sylow r G) M.subtype
  have horbit : MulAction.orbit M P = ⊤ := by
    apply top_le_iff.mp
    intro Q _
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    obtain ⟨⟨m, x⟩, hmx⟩ := hcomp.2 g
    have hxfix : (x : G) • P = P := by
      rw [Sylow.smul_eq_iff_mem_normalizer]
      exact Subgroup.le_normalizer x.2
    use m
    change ((m : M) : G) • P = Q
    calc
      ((m : M) : G) • P = ((m : M) : G) • ((x : G) • P) := by rw [hxfix]
      _ = ((((m : M) : G) * (x : G)) : G) • P := by rw [mul_smul]
      _ = g • P := by
        have hmx : (((m : M) : G) * (x : G)) = g := hmx
        rw [hmx]
      _ = Q := hg
  have hstab : MulAction.stabilizer M P = centralizerIn (P : Subgroup G) M := by
    ext m
    constructor
    · intro hm
      have hmG : ((m : M) : G) ∈ Subgroup.normalizer (P : Set G) := by
        rw [← Sylow.smul_eq_iff_mem_normalizer]
        exact hm
      have hcent : ((m : M) : G) ∈ Subgroup.centralizer (P : Set G) := hNC hmG
      change m ∈ centralizerIn (P : Subgroup G) M
      unfold centralizerIn
      exact hcent
    · intro hm
      have hcent : ((m : M) : G) ∈ Subgroup.centralizer (P : Set G) := by
        change m ∈ centralizerIn (P : Subgroup G) M at hm
        unfold centralizerIn at hm
        exact hm
      have hnG : ((m : M) : G) ∈ Subgroup.normalizer (P : Set G) :=
        Subgroup.centralizer_le_normalizer (P : Set G) hcent
      rw [← Sylow.smul_eq_iff_mem_normalizer] at hnG
      exact hnG
  have hcardorbit : Nat.card (MulAction.orbit M P) = Nat.card (Sylow r G) := by
    rw [horbit]
    exact Nat.card_congr (Equiv.Set.univ (Sylow r G))
  calc
    (centralizerIn (P : Subgroup G) M).index
        = Nat.card (M ⧸ centralizerIn (P : Subgroup G) M) := rfl
    _ = Nat.card (M ⧸ MulAction.stabilizer M P) := by rw [hstab]
    _ = Nat.card (MulAction.orbit M P) :=
          (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer M P).symm)
    _ = Nat.card (Sylow r G) := hcardorbit
    _ = Nat.card (Sylow r G) := rfl


/-- For the conjugation action of the cyclic `r`-subgroup generated by `y` on
the coprime normal complement, the fixed-point congruence gives centralizer
index congruent to one modulo `r`. -/
theorem centralizerIn_zpowers_index_modEq_one {r : ℕ} (hr : r.Prime)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    {y : G} (hy : ∃ i : ℕ, orderOf y = r ^ i) :
    (centralizerIn (Subgroup.zpowers y) ((MonoidHom.transferSylow P hNC).ker)).index ≡ 1 [MOD r] := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let Z : Subgroup G := Subgroup.zpowers y
  let C : Subgroup M := centralizerIn Z M
  let φ : Z →* MulAut M :=
    (MulAut.conjNormal (G := G) (H := M)).comp Z.subtype
  letI : MulAction Z M := MulAction.compHom M φ
  have hZpg : IsPGroup r Z := isPGroup_zpowers_of_primePower (G := G) hy
  have hcongr : Nat.card M ≡
      Nat.card (MulAction.fixedPoints Z M) [MOD r] :=
    hZpg.card_modEq_card_fixedPoints M
  have hfixed : MulAction.fixedPoints Z M = (C : Set M) := by
    ext m
    constructor
    · intro hm
      change m ∈ C
      rw [mem_centralizerIn]
      intro z
      have hz := (MulAction.mem_fixedPoints.mp hm) z
      have hzG : ((z : Z) : G) * (m : G) * ((z : Z) : G)⁻¹ = (m : G) := by
        have hv := congrArg Subtype.val hz
        change (((φ z) m : M) : G) = (m : G) at hv
        rw [show ((φ z) m : M) = MulAut.conjNormal ((z : Z) : G) m from rfl] at hv
        exact hv
      calc
        ((z : Z) : G) * (m : G) =
            (((z : Z) : G) * (m : G) * ((z : Z) : G)⁻¹) * ((z : Z) : G) := by group
        _ = (m : G) * ((z : Z) : G) := by rw [hzG]
    · intro hm
      rw [MulAction.mem_fixedPoints]
      intro z
      have hcomm : ((z : Z) : G) * (m : G) = (m : G) * ((z : Z) : G) := by
        exact (mem_centralizerIn.mp hm) z
      apply Subtype.ext
      change (((φ z) m : M) : G) = (m : G)
      rw [show ((φ z) m : M) = MulAut.conjNormal ((z : Z) : G) m from rfl]
      calc
        ↑(MulAut.conjNormal ((z : Z) : G) m) =
            ((z : Z) : G) * (m : G) * ((z : Z) : G)⁻¹ :=
          MulAut.conjNormal_apply _ _
        _ = (m : G) := by
          rw [hcomm]
          group
  rw [hfixed] at hcongr
  have hMnot : ¬ r ∣ Nat.card M :=
    MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hrM : r.Coprime (Nat.card M) := hr.coprime_iff_not_dvd.mpr hMnot
  have hCcarddvd : Nat.card C ∣ Nat.card M :=
    Subgroup.card_subgroup_dvd_card C
  have hrC : r.Coprime (Nat.card C) := Nat.Coprime.coprime_dvd_right hCcarddvd hrM
  have hcard : Nat.card C * C.index = Nat.card M := C.card_mul_index
  have hmul : Nat.card C * C.index ≡ Nat.card C * 1 [MOD r] := by
    rw [hcard, mul_one]
    exact hcongr
  exact Nat.ModEq.cancel_left_of_coprime (c := Nat.card C) (a := C.index) (b := 1)
    (Nat.coprime_iff_gcd_eq_one.mp hrC) hmul


/-- The Burnside normalizer-centralizer hypothesis is invariant under
conjugation, hence holds at every Sylow `r`-subgroup. -/
theorem normalizer_le_centralizer_sylow_smul {r : ℕ}
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (g : G) :
    (Subgroup.normalizer ((g • P : Sylow r G) : Set G) : Subgroup G) ≤
      Subgroup.centralizer ((g • P : Sylow r G) : Set G) := by
  intro n hn x hx
  let Q : Sylow r G := g • P
  have hnQ : n • Q = Q := by
    rw [Sylow.smul_eq_iff_mem_normalizer]
    exact hn
  let n0 : G := g⁻¹ * n * g
  have hn0norm : n0 ∈ Subgroup.normalizer (P : Set G) := by
    rw [← Sylow.smul_eq_iff_mem_normalizer]
    calc
      n0 • P = (g⁻¹ • (n • (g • P))) := by
        dsimp [n0]
        rw [mul_smul, mul_smul]
      _ = g⁻¹ • (n • Q) := rfl
      _ = g⁻¹ • Q := by rw [hnQ]
      _ = P := by
        dsimp [Q]
        rw [← mul_smul, inv_mul_cancel, one_smul]
  have hn0cent := hNC hn0norm
  let x0 : G := g⁻¹ * x * g
  have hx0mem : x0 ∈ (P : Subgroup G) := by
    have hx' : x ∈ (Q : Subgroup G) := hx
    dsimp [Q] at hx'
    rw [Sylow.coe_subgroup_smul] at hx'
    have hx0' := (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx')
    change x0 ∈ (P : Subgroup G)
    exact hx0'
  have hx0comm : x0 * n0 = n0 * x0 :=
    (Subgroup.mem_centralizer_iff.mp hn0cent) x0 hx0mem
  have hxeq : x = g * x0 * g⁻¹ := by
    dsimp [x0]
    group
  have hneq : n = g * n0 * g⁻¹ := by
    dsimp [n0]
    group
  calc
    x * n = g * (x0 * n0) * g⁻¹ := by
      rw [hxeq, hneq]
      group
    _ = g * (n0 * x0) * g⁻¹ := by rw [hx0comm]
    _ = n * x := by
      rw [hxeq, hneq]
      group

theorem normalizer_le_centralizer_of_sylow {r : ℕ} (hr : r.Prime)
    (P Q : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    (Subgroup.normalizer (Q : Set G) : Subgroup G) ≤ Subgroup.centralizer (Q : Set G) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have : Finite (Sylow r G) :=
    Finite.of_injective (fun R : Sylow r G => (R : Subgroup G)) (fun x y h => Sylow.ext h)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  rw [← hg]
  exact normalizer_le_centralizer_sylow_smul P hNC g


/-- Orbit-stabilizer for the Burnside complement, at an arbitrary Sylow
subgroup. -/
theorem centralizerIn_index_eq_card_sylow_of_sylow {r : ℕ} (hr : r.Prime)
    (P Q : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    (centralizerIn (Q : Subgroup G) ((MonoidHom.transferSylow P hNC).ker)).index =
      Nat.card (Sylow r G) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have : Finite (Sylow r G) :=
    Finite.of_injective (fun R : Sylow r G => (R : Subgroup G)) (fun x y h => Sylow.ext h)
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  have hcomp : Subgroup.IsComplement' M P :=
    MonoidHom.ker_transferSylow_isComplement' P hNC
  have hNCQ := normalizer_le_centralizer_of_sylow (G := G) hr P Q hNC
  letI : MulAction M (Sylow r G) := MulAction.compHom (Sylow r G) M.subtype
  have horbit : MulAction.orbit M P = ⊤ := by
    apply top_le_iff.mp
    intro R _
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P R
    obtain ⟨⟨m, x⟩, hmx⟩ := hcomp.2 g
    have hxfix : (x : G) • P = P := by
      rw [Sylow.smul_eq_iff_mem_normalizer]
      exact Subgroup.le_normalizer x.2
    use m
    change ((m : M) : G) • P = R
    calc
      ((m : M) : G) • P = ((m : M) : G) • ((x : G) • P) := by rw [hxfix]
      _ = ((((m : M) : G) * (x : G)) : G) • P := by rw [mul_smul]
      _ = g • P := by
        have hmx' : (((m : M) : G) * (x : G)) = g := hmx
        rw [hmx']
      _ = R := hg
  have hstab : MulAction.stabilizer M Q = centralizerIn (Q : Subgroup G) M := by
    ext m
    constructor
    · intro hm
      have hmG : ((m : M) : G) ∈ Subgroup.normalizer (Q : Set G) := by
        rw [← Sylow.smul_eq_iff_mem_normalizer]
        exact hm
      have hcent : ((m : M) : G) ∈ Subgroup.centralizer (Q : Set G) := hNCQ hmG
      change m ∈ centralizerIn (Q : Subgroup G) M
      unfold centralizerIn
      exact hcent
    · intro hm
      have hcent : ((m : M) : G) ∈ Subgroup.centralizer (Q : Set G) := by
        change m ∈ centralizerIn (Q : Subgroup G) M at hm
        unfold centralizerIn at hm
        exact hm
      have hnG : ((m : M) : G) ∈ Subgroup.normalizer (Q : Set G) :=
        Subgroup.centralizer_le_normalizer (Q : Set G) hcent
      rw [← Sylow.smul_eq_iff_mem_normalizer] at hnG
      exact hnG
  have hcardorbit : Nat.card (MulAction.orbit M P) = Nat.card (Sylow r G) := by
    rw [horbit]
    exact Nat.card_congr (Equiv.Set.univ (Sylow r G))
  calc
    (centralizerIn (Q : Subgroup G) M).index
        = Nat.card (M ⧸ centralizerIn (Q : Subgroup G) M) := rfl
    _ = Nat.card (M ⧸ MulAction.stabilizer M Q) := by rw [hstab]
    _ = Nat.card (MulAction.orbit M Q) :=
          (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer M Q).symm)
    _ = Nat.card (Sylow r G) := by
          have htrans : MulAction.IsPretransitive M (Sylow r G) := by
            constructor
            intro A B
            have hA : A ∈ MulAction.orbit M P := by rw [horbit]; trivial
            have hB : B ∈ MulAction.orbit M P := by rw [horbit]; trivial
            rcases hA with ⟨mA, hmA⟩
            rcases hB with ⟨mB, hmB⟩
            refine ⟨mB * mA⁻¹, ?_⟩
            have hinvA : mA⁻¹ • A = P := ((smul_eq_iff_eq_inv_smul mA).mp hmA).symm
            calc
              (mB * mA⁻¹) • A = mB • (mA⁻¹ • A) := by rw [mul_smul]
              _ = mB • P := by rw [hinvA]
              _ = B := hmB
          haveI := htrans
          have horbitQ : MulAction.orbit M Q = ⊤ := MulAction.orbit_eq_univ M Q
          rw [horbitQ]
          exact Nat.card_congr (Equiv.Set.univ (Sylow r G))


/-- The Burnside kernel is a complement to every Sylow `r`-subgroup, not just
the one used in the transfer homomorphism. -/
theorem isComplement_ker_transferSylow_of_sylow {r : ℕ} (hr : r.Prime)
    (P Q : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    Subgroup.IsComplement' ((MonoidHom.transferSylow P hNC).ker) Q := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  have hcompP : Subgroup.IsComplement' M P :=
    MonoidHom.ker_transferSylow_isComplement' P hNC
  have hMnot : ¬ r ∣ Nat.card M :=
    MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hrM : r.Coprime (Nat.card M) := hr.coprime_iff_not_dvd.mpr hMnot
  let a : ℕ := (Nat.card G).factorization r
  have hcardP : Nat.card (P : Subgroup G) = r ^ a := Sylow.card_eq_multiplicity P
  have hcardQ : Nat.card (Q : Subgroup G) = r ^ a := Sylow.card_eq_multiplicity Q
  have hcop : (Nat.card M).Coprime (Nat.card (Q : Subgroup G)) := by
    rw [hcardQ]
    exact hrM.symm.pow_right a
  have hmul : Nat.card M * Nat.card (Q : Subgroup G) = Nat.card G := by
    have hcardQP : Nat.card (Q : Subgroup G) = Nat.card (P : Subgroup G) := by
      rw [hcardQ, hcardP]
    rw [hcardQP]
    exact hcompP.card_mul_card
  exact Subgroup.isComplement'_of_coprime hmul hcop


/-- If the centralizer in the Burnside complement of a noncentral `r`-power
element were the whole complement, that element would be central. -/
theorem centralizerIn_zpowers_ne_top_of_not_mem_center {r : ℕ} (hr : r.Prime)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    {y : G} (hy : ∃ i : ℕ, orderOf y = r ^ i)
    (hyNC : y ∉ Subgroup.center G) :
    centralizerIn (Subgroup.zpowers y) ((MonoidHom.transferSylow P hNC).ker) ≠ ⊤ := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  intro htop
  obtain ⟨Q, hQle⟩ := (isPGroup_zpowers_of_primePower (G := G) hy).exists_le_sylow
  have hymemQ : y ∈ (Q : Subgroup G) := hQle (Subgroup.mem_zpowers y)
  have hNCQ := normalizer_le_centralizer_of_sylow (G := G) hr P Q hNC
  have hcompMQ : Subgroup.IsComplement' M Q :=
    isComplement_ker_transferSylow_of_sylow (G := G) hr P Q hNC
  have hycentralM : ∀ m : M, Commute y ((m : M) : G) := by
    intro m
    have hm : m ∈ centralizerIn (Subgroup.zpowers y) M := by
      rw [htop]
      exact Subgroup.mem_top m
    have hEq := (mem_centralizerIn.mp hm) ⟨y, Subgroup.mem_zpowers y⟩
    exact hEq
  have hycentralQ : ∀ x : Q, Commute y ((x : Q) : G) := by
    intro x
    have hxnormal : ((x : Q) : G) ∈ Subgroup.normalizer (Q : Set G) :=
      Subgroup.le_normalizer x.2
    have hxcentral := hNCQ hxnormal
    have hEq := (Subgroup.mem_centralizer_iff.mp hxcentral) y hymemQ
    exact hEq
  have ycentral : y ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨⟨m, x⟩, hmx⟩ := hcompMQ.2 g
    have hcomm : Commute y (((m : M) : G) * ((x : Q) : G)) :=
      (hycentralM m).mul_right (hycentralQ x)
    have hcommg : Commute y g := by
      have hmx' : (((m : M) : G) * ((x : Q) : G)) = g := hmx
      rwa [hmx'] at hcomm
    exact hcommg.symm
  exact hyNC ycentral


/-- The arithmetic divisor argument in the non-normal Sylow case. -/
lemma eq_two_mul_add_one_of_modEq_one_dvd_odd {r d : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hmod : d ≡ 1 [MOD r]) (hdvd : d ∣ 2 * r + 1)
    (hdne1 : d ≠ 1) (hdodd : ¬ 2 ∣ d) :
    d = 2 * r + 1 := by
  have hrpos : 0 < r := hr.pos
  have htargetpos : 0 < 2 * r + 1 := by omega
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd htargetpos
  have hdgt1 : 1 < d := by omega
  have hdle : d ≤ 2 * r + 1 := Nat.le_of_dvd htargetpos hdvd
  have hrdvd : r ∣ d - 1 := hmod.symm.dvd'
  obtain ⟨c, hc⟩ := hrdvd
  have hcpos : 0 < c := by
    have hpos : 0 < r * c := by
      rw [← hc]
      omega
    exact Nat.pos_of_mul_pos_left hpos
  have hcle : c ≤ 2 := by
    have hsuble : d - 1 ≤ 2 * r := by omega
    have hmullle : r * c ≤ r * 2 := by
      rw [← hc, mul_comm r 2]
      exact hsuble
    exact Nat.le_of_mul_le_mul_left hmullle hrpos
  have hc12 : c = 1 ∨ c = 2 := by omega
  rcases hc12 with hc1 | hc2
  · exfalso
    have hd_eq : d = r + 1 := by
      rw [hc1, mul_one] at hc
      omega
    obtain ⟨w, hw⟩ := hr.odd_of_ne_two hr2
    have h2dvd : 2 ∣ d := by
      use w + 1
      omega
    exact hdodd h2dvd
  · rw [hc2] at hc
    omega


/-- In the non-normal Sylow case, every noncentral `r`-power element has
centralizer index exactly `2r+1` in the Burnside complement. -/
theorem centralizerIn_zpowers_index_eq_two_mul_add_one {r : ℕ} (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G) (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (hcount : Nat.card (Sylow r G) = 2 * r + 1)
    {y : G} (hy : ∃ i : ℕ, orderOf y = r ^ i)
    (hyNC : y ∉ Subgroup.center G) :
    (centralizerIn (Subgroup.zpowers y) ((MonoidHom.transferSylow P hNC).ker)).index =
      2 * r + 1 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let Cy : Subgroup M := centralizerIn (Subgroup.zpowers y) M
  obtain ⟨Q, hQle⟩ := (isPGroup_zpowers_of_primePower (G := G) hy).exists_le_sylow
  let CQ : Subgroup M := centralizerIn (Q : Subgroup G) M
  have hCQle : CQ ≤ Cy := by
    intro m hm
    rw [mem_centralizerIn] at hm ⊢
    intro x
    exact hm ⟨(x : G), hQle x.2⟩
  have hmod : Cy.index ≡ 1 [MOD r] :=
    centralizerIn_zpowers_index_modEq_one (G := G) hr P hNC hy
  have hproper : Cy ≠ ⊤ :=
    centralizerIn_zpowers_ne_top_of_not_mem_center (G := G) hr P hNC hy hyNC
  have hdne1 : Cy.index ≠ 1 := by
    intro h1
    exact hproper (Subgroup.index_eq_one.mp h1)
  have hdiv : Cy.index ∣ CQ.index := Subgroup.index_dvd_of_le hCQle
  have hCQindex : CQ.index = Nat.card (Sylow r G) :=
    centralizerIn_index_eq_card_sylow_of_sylow (G := G) hr P Q hNC
  have hdvd : Cy.index ∣ 2 * r + 1 := by
    rw [hCQindex, hcount] at hdiv
    exact hdiv
  have hdvdM : Cy.index ∣ Nat.card M := by
    use Nat.card Cy
    exact Cy.index_mul_card.symm
  have hMdvdG : Nat.card M ∣ Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card M
  have hdodd : ¬ 2 ∣ Cy.index := by
    intro h2
    exact hodd ((h2.trans hdvdM).trans hMdvdG)
  have hr2 : r ≠ 2 := by
    intro hreq
    subst hreq
    exact hodd hrdvd
  exact eq_two_mul_add_one_of_modEq_one_dvd_odd hr hr2 hmod hdvd hdne1 hdodd


/-- The natural-number element-sum estimate in the non-normal Sylow case. -/
theorem psi_le_nonnormal_sylow_terms {r : ℕ} (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G) (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (hcount : Nat.card (Sylow r G) = 2 * r + 1) :
    psi G ≤
      psi ↥((Subgroup.center G) ⊓ (P : Subgroup G)) *
          psi ((MonoidHom.transferSylow P hNC).ker) +
        (2 * r + 1) * psiC (r ^ (Nat.card G).factorization r) *
          psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker) / (2 * r + 1)) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let Zr : Subgroup G := (Subgroup.center G) ⊓ (P : Subgroup G)
  let REl := PrimePowerElement r G
  let t : ℕ := 2 * r + 1
  let a : ℕ := (Nat.card G).factorization r
  let s : ℕ := Nat.card M
  let C (y : REl) : Subgroup M := centralizerIn (Subgroup.zpowers (y : G)) M
  have hover : psi G ≤ ∑ y : REl, orderOf (y : G) * psi (C y) := by
    simpa [M, C] using psi_le_sum_primePower_centralizer (G := G) hr P hNC
  let central (y : REl) : Prop := (y : G) ∈ Subgroup.center G
  have hsplit : (∑ y : REl, orderOf (y : G) * psi (C y)) =
      (∑ y ∈ (Finset.univ : Finset REl).filter central, orderOf (y : G) * psi (C y)) +
        (∑ y ∈ (Finset.univ : Finset REl).filter (fun y => ¬ central y),
          orderOf (y : G) * psi (C y)) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ central
      (fun y => orderOf (y : G) * psi (C y))).symm
  have hcentral_eq : (∑ y ∈ (Finset.univ : Finset REl).filter central,
      orderOf (y : G) * psi (C y)) =
        (∑ y ∈ (Finset.univ : Finset REl).filter central, orderOf (y : G)) * psi M := by
    calc
      (∑ y ∈ (Finset.univ : Finset REl).filter central,
          orderOf (y : G) * psi (C y))
          = ∑ y ∈ (Finset.univ : Finset REl).filter central,
            orderOf (y : G) * psi M := by
        refine Finset.sum_congr rfl ?_
        intro y hyf
        have hyc : central y := (Finset.mem_filter.mp hyf).2
        have htop : C y = ⊤ := by
          apply top_le_iff.mp
          intro m _
          rw [mem_centralizerIn]
          intro x
          have hxcentral : (x : G) ∈ Subgroup.center G :=
            Subgroup.zpowers_le.mpr hyc x.2
          exact ((Subgroup.mem_center_iff.mp hxcentral) ((m : M) : G)).symm
        rw [htop, psi_mulEquiv (Subgroup.topEquiv (G := M))]
      _ = (∑ y ∈ (Finset.univ : Finset REl).filter central, orderOf (y : G)) * psi M := by
        rw [Finset.sum_mul]
  have hcentral_order_bound :
      (∑ y ∈ (Finset.univ : Finset REl).filter central, orderOf (y : G)) ≤ psi Zr := by
    simpa [REl, Zr, central] using
      sum_orderOf_central_primePower_le_psi_center_inf_sylow (G := G) hr P
  have hcentral_bound : (∑ y ∈ (Finset.univ : Finset REl).filter central,
      orderOf (y : G) * psi (C y)) ≤ psi Zr * psi M := by
    rw [hcentral_eq]
    exact Nat.mul_le_mul_right (psi M) hcentral_order_bound
  have hnoncentral_term : ∀ y ∈ (Finset.univ : Finset REl).filter (fun y => ¬ central y),
      orderOf (y : G) * psi (C y) ≤ orderOf (y : G) * psiC (s / t) := by
    intro y hyf
    have hync : ¬ central y := (Finset.mem_filter.mp hyf).2
    have hidx : (C y).index = t := by
      dsimp [C, t, M, central] at hync ⊢
      exact centralizerIn_zpowers_index_eq_two_mul_add_one (G := G) hr hodd hrdvd P hNC hcount y.2 hync
    have hcardrel : Nat.card (C y) * t = s := by
      dsimp [s]
      rw [← hidx]
      exact (C y).card_mul_index
    have htne : t ≠ 0 := by
      dsimp [t]
      omega
    have hcardC : Nat.card (C y) = s / t :=
      Nat.eq_div_of_mul_eq_left htne hcardrel
    have hpsiAAI : psi (C y) ≤ psiC (Nat.card (C y)) := by
      have h := aaiStatement_proved (H := C y)
      rwa [← Nat.card_eq_fintype_card] at h
    rw [hcardC] at hpsiAAI
    exact Nat.mul_le_mul_left (orderOf (y : G)) hpsiAAI
  have hnoncentral_order_bound :
      (∑ y ∈ (Finset.univ : Finset REl).filter (fun y => ¬ central y), orderOf (y : G)) ≤
        t * psiC (r ^ a) := by
    have hsubset := Finset.filter_subset (fun y => ¬ central y)
      (Finset.univ : Finset REl)
    have hle_total :
        (∑ y ∈ (Finset.univ : Finset REl).filter (fun y => ¬ central y), orderOf (y : G)) ≤
          ∑ y : REl, orderOf (y : G) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset fun x _ _ => Nat.zero_le _
    have htotal := sum_orderOf_primePower_le_cardSylow_mul_psiC (G := G) hr
    rw [hcount] at htotal
    exact hle_total.trans htotal
  have hnoncentral_bound : (∑ y ∈ (Finset.univ : Finset REl).filter (fun y => ¬ central y),
      orderOf (y : G) * psi (C y)) ≤
        t * psiC (r ^ a) * psiC (s / t) := by
    calc
      (∑ y ∈ (Finset.univ : Finset REl).filter (fun y => ¬ central y),
          orderOf (y : G) * psi (C y))
          ≤ ∑ y ∈ (Finset.univ : Finset REl).filter (fun y => ¬ central y),
            orderOf (y : G) * psiC (s / t) :=
        Finset.sum_le_sum hnoncentral_term
      _ = (∑ y ∈ (Finset.univ : Finset REl).filter (fun y => ¬ central y),
            orderOf (y : G)) * psiC (s / t) := by
        rw [Finset.sum_mul]
      _ ≤ (t * psiC (r ^ a)) * psiC (s / t) :=
        Nat.mul_le_mul_right (psiC (s / t)) hnoncentral_order_bound
      _ = t * psiC (r ^ a) * psiC (s / t) := rfl
  calc
    psi G ≤ ∑ y : REl, orderOf (y : G) * psi (C y) := hover
    _ = (∑ y ∈ (Finset.univ : Finset REl).filter central, orderOf (y : G) * psi (C y)) +
          (∑ y ∈ (Finset.univ : Finset REl).filter (fun y => ¬ central y),
            orderOf (y : G) * psi (C y)) := hsplit
    _ ≤ psi Zr * psi M + t * psiC (r ^ a) * psiC (s / t) :=
      Nat.add_le_add hcentral_bound hnoncentral_bound
    _ = psi ↥((Subgroup.center G) ⊓ (P : Subgroup G)) *
          psi ((MonoidHom.transferSylow P hNC).ker) +
        (2 * r + 1) * psiC (r ^ (Nat.card G).factorization r) *
          psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker) / (2 * r + 1)) := rfl


/-! ### Arithmetic weighted-divisor estimate -/


/-- Exact rational formula for cyclic prime-power values. -/
lemma psiC_prime_pow_rat_nn {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (psiC (p ^ n) : ℚ) = ((p : ℚ) ^ (2 * n + 1) + 1) / ((p : ℚ) + 1) := by
  have hf : ((p : ℚ) + 1) * (psiC (p ^ n) : ℚ) = (p : ℚ) ^ (2 * n + 1) + 1 := by
    exact_mod_cast psiC_prime_pow hp n
  have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
  rw [← hf]
  field_simp

/-- Exact rational ratio of cyclic prime-power values. -/
lemma psiC_prime_pow_div_eq_nn {p a b : ℕ} (hp : p.Prime) :
    (psiC (p ^ b) : ℚ) / psiC (p ^ a) =
      ((p : ℚ) ^ (2 * b + 1) + 1) / ((p : ℚ) ^ (2 * a + 1) + 1) := by
  rw [psiC_prime_pow_rat_nn hp a, psiC_prime_pow_rat_nn hp b]
  have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
  have hdena : ((p : ℚ) ^ (2 * a + 1) + 1) ≠ 0 := by positivity
  have hdenb : ((p : ℚ) ^ (2 * b + 1) + 1) ≠ 0 := by positivity
  field_simp


/-- The local weighted drop at one prime power. -/
lemma psiC_prime_pow_weighted_drop_le {p b j : ℕ} (hp : p.Prime) (hjb : j ≤ b) :
    ((p : ℚ) ^ j) * (psiC (p ^ (b - j)) : ℚ) / psiC (p ^ b) ≤
      ((p : ℚ) + 1) / (p : ℚ) ^ (j + 1) := by
  let x : ℚ := p
  have hx1 : 1 < x := by
    dsimp [x]
    exact_mod_cast hp.one_lt
  have hxpos : 0 < x := by linarith
  have hBpos : 0 < x ^ (2 * b + 1) + 1 := by positivity
  have hPpos : 0 < x ^ (j + 1) := by positivity
  have hratio := psiC_prime_pow_div_eq_nn (p := p) (a := b) (b := b - j) hp
  rw [mul_div_assoc, hratio]
  have hmain : ((x : ℚ) ^ j * ((x ^ (2 * (b - j) + 1) + 1) /
      (x ^ (2 * b + 1) + 1))) ≤ (x + 1) / x ^ (j + 1) := by
    rw [← mul_div_assoc]
    rw [div_le_div_iff₀ hBpos hPpos]
    have hexp : (x ^ j * (x ^ (2 * (b - j) + 1) + 1)) * x ^ (j + 1) =
        x ^ (2 * j + 1) * (x ^ (2 * (b - j) + 1) + 1) := by
      calc
        (x ^ j * (x ^ (2 * (b - j) + 1) + 1)) * x ^ (j + 1)
            = (x ^ j * x ^ (j + 1)) * (x ^ (2 * (b - j) + 1) + 1) := by ring
        _ = x ^ (j + (j + 1)) * (x ^ (2 * (b - j) + 1) + 1) := by rw [← pow_add]
        _ = x ^ (2 * j + 1) * (x ^ (2 * (b - j) + 1) + 1) := by
          have hExpNat : j + (j + 1) = 2 * j + 1 := by omega
          rw [hExpNat]
    rw [hexp]
    have hpowsum : x ^ (2 * j + 1) * x ^ (2 * (b - j) + 1) = x ^ (2 * b + 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hexpand : x ^ (2 * j + 1) * (x ^ (2 * (b - j) + 1) + 1) =
        x ^ (2 * b + 2) + x ^ (2 * j + 1) := by
      rw [mul_add, hpowsum, mul_one]
    rw [hexpand]
    have hexpandR : (x + 1) * (x ^ (2 * b + 1) + 1) =
        x ^ (2 * b + 2) + x ^ (2 * b + 1) + x + 1 := by
      rw [add_mul, one_mul]
      rw [mul_add, mul_one]
      have hs : x * x ^ (2 * b + 1) = x ^ (2 * b + 2) := by
        calc
          x * x ^ (2 * b + 1) = x ^ 1 * x ^ (2 * b + 1) := by rw [pow_one]
          _ = x ^ (1 + (2 * b + 1)) := by rw [← pow_add]
          _ = x ^ (2 * b + 2) := by
            have hExpNat : 1 + (2 * b + 1) = 2 * b + 2 := by omega
            rw [hExpNat]
      rw [hs]
      ring
    rw [hexpandR]
    have hmono : x ^ (2 * j + 1) ≤ x ^ (2 * b + 1) :=
      pow_le_pow_right₀ hx1.le (by omega)
    have hxnonneg : 0 ≤ x := hxpos.le
    nlinarith
  exact hmain


/-- Prime-factor product form of the weighted cyclic-ratio drop by `t`. -/
lemma weighted_psiC_ratio_eq_prod_primeFactors {s t : ℕ}
    (hs0 : s ≠ 0) (htdvd : t ∣ s) :
    (t : ℚ) * (psiC (s / t) : ℚ) / psiC s =
      ∏ ℓ ∈ t.primeFactors,
        ((ℓ : ℚ) ^ t.factorization ℓ) *
          (psiC (ℓ ^ (s.factorization ℓ - t.factorization ℓ)) : ℚ) /
            (psiC (ℓ ^ s.factorization ℓ) : ℚ) := by
  classical
  let d : ℕ := s / t
  let E : Finset ℕ := s.primeFactors
  let F : Finset ℕ := t.primeFactors
  have ht0 : t ≠ 0 := by
    intro ht
    subst t
    exact hs0 (Nat.eq_zero_of_zero_dvd htdvd)
  have hd0 : d ≠ 0 := by
    intro hdz
    have hs_eq : t * d = s := Nat.mul_div_cancel' htdvd
    have : s = 0 := by
      rw [← hs_eq, hdz, mul_zero]
    exact hs0 this
  have hs_eq : t * d = s := Nat.mul_div_cancel' htdvd
  have hfac_rel : ∀ p, s.factorization p = t.factorization p + d.factorization p := by
    intro p
    have hf := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_mul ht0 hd0)
    have hsym : s = t * d := hs_eq.symm
    rw [hsym]
    simpa [Finsupp.add_apply] using hf
  have hfac_d : ∀ p, d.factorization p = s.factorization p - t.factorization p := by
    intro p
    have h := hfac_rel p
    omega
  have hFE : F ⊆ E := by
    dsimp [F, E]
    exact Nat.primeFactors_mono htdvd hs0
  have hpsiS : (psiC s : ℚ) =
      ∏ p ∈ E, (psiC (p ^ s.factorization p) : ℚ) := by
    exact_mod_cast psiC_eq_prod_primeFactors hs0
  have hsuppD : d.primeFactors ⊆ E := by
    have hdvd : d ∣ s := by
      use t
      rw [mul_comm]
      exact hs_eq.symm
    dsimp [E]
    exact Nat.primeFactors_mono hdvd hs0
  have hpsiDnat : psiC d =
      ∏ p ∈ E, psiC (p ^ d.factorization p) := by
    calc
      psiC d = ∏ p ∈ d.primeFactors, psiC (p ^ d.factorization p) :=
        psiC_eq_prod_primeFactors hd0
      _ = ∏ p ∈ E, psiC (p ^ d.factorization p) := by
        refine Finset.prod_subset hsuppD ?_
        intro p hpE hpnotD
        have hzero : d.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hpnotD
        rw [hzero, pow_zero]
        exact psiC_one
  have hpsiD : (psiC d : ℚ) =
      ∏ p ∈ E, (psiC (p ^ d.factorization p) : ℚ) := by
    exact_mod_cast hpsiDnat
  have htextend : t = ∏ p ∈ E, p ^ t.factorization p := by
    calc
      t = ∏ p ∈ F, p ^ t.factorization p :=
        Nat.prod_primeFactors_pow_factorization ht0
      _ = ∏ p ∈ E, p ^ t.factorization p := by
        refine Finset.prod_subset hFE ?_
        intro p hpE hpnotF
        have hzero : t.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hpnotF
        rw [hzero, pow_zero]
  have htQ : (t : ℚ) = ∏ p ∈ E, ((p : ℚ) ^ t.factorization p) := by
    exact_mod_cast htextend
  rw [htQ, hpsiD, hpsiS]
  have hbig : (∏ p ∈ E, ((p : ℚ) ^ t.factorization p)) *
        (∏ p ∈ E, (psiC (p ^ d.factorization p) : ℚ)) /
          (∏ p ∈ E, (psiC (p ^ s.factorization p) : ℚ)) =
      ∏ p ∈ E,
        ((p : ℚ) ^ t.factorization p) *
          (psiC (p ^ d.factorization p) : ℚ) /
            (psiC (p ^ s.factorization p) : ℚ) := by
    rw [← Finset.prod_mul_distrib]
    rw [← Finset.prod_div_distrib]
  rw [hbig]
  have hEsub : (∏ p ∈ E,
        ((p : ℚ) ^ t.factorization p) *
          (psiC (p ^ d.factorization p) : ℚ) /
            (psiC (p ^ s.factorization p) : ℚ)) =
      ∏ p ∈ E,
        ((p : ℚ) ^ t.factorization p) *
          (psiC (p ^ (s.factorization p - t.factorization p)) : ℚ) /
            (psiC (p ^ s.factorization p) : ℚ) := by
    refine Finset.prod_congr rfl ?_
    intro p hp
    rw [← hfac_d p]
  rw [hEsub]
  symm
  refine Finset.prod_subset hFE ?_
  intro p hpE hpnotF
  have htzero : t.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
    exact hpnotF
  have hdifeq : d.factorization p = s.factorization p := by
    have h := hfac_rel p
    omega
  rw [htzero, pow_zero]
  simp
  exact (psiC_pos (pow_pos (Nat.prime_of_mem_primeFactors hpE).pos _).ne').ne'


/-- Monotonicity of the one-prime weighted factor. -/
lemma prime_weighted_factor_le_base {q ℓ j : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hqle : q ≤ ℓ) (hj : 1 ≤ j) :
    ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ (j + 1) ≤ ((q : ℚ) + 1) / (q : ℚ) ^ 2 := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hℓpos : (0 : ℚ) < ℓ := by exact_mod_cast hℓ.pos
  have hnum_nonneg : (0 : ℚ) ≤ ℓ + 1 := by positivity
  have hpow2pos : (0 : ℚ) < (ℓ : ℚ) ^ 2 := by positivity
  have hpowjpos : (0 : ℚ) < (ℓ : ℚ) ^ (j + 1) := by positivity
  have hpowle : (ℓ : ℚ) ^ 2 ≤ (ℓ : ℚ) ^ (j + 1) := by
    have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast hℓ.one_lt.le
    exact pow_le_pow_right₀ hℓ1 (by omega)
  have hfirst : ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ (j + 1) ≤
      ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ 2 :=
    div_le_div_of_nonneg_left hnum_nonneg hpow2pos hpowle
  have hq2pos : (0 : ℚ) < (q : ℚ) ^ 2 := by positivity
  have hsecond : ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ 2 ≤
      ((q : ℚ) + 1) / (q : ℚ) ^ 2 := by
    rw [div_le_div_iff₀ hpow2pos hq2pos]
    have hqleQ : (q : ℚ) ≤ ℓ := by exact_mod_cast hqle
    have hdiff : ((q : ℚ) + 1) * (ℓ : ℚ) ^ 2 - ((ℓ : ℚ) + 1) * (q : ℚ) ^ 2 =
        ((ℓ : ℚ) - q) * ((q : ℚ) * ℓ + ℓ + q) := by ring
    have hnonneg : 0 ≤ ((ℓ : ℚ) - q) * ((q : ℚ) * ℓ + ℓ + q) := by
      have h1 : 0 ≤ (ℓ : ℚ) - q := by linarith
      have h2 : 0 ≤ (q : ℚ) * ℓ + ℓ + q := by positivity
      exact mul_nonneg h1 h2
    nlinarith
  exact hfirst.trans hsecond


/-- A composite integer either has a repeated prime factor or two distinct
prime factors. -/
lemma composite_primeFactor_cases {t : ℕ} (ht1 : 1 < t) (htnp : ¬ t.Prime) :
    (∃ ℓ, ℓ ∈ t.primeFactors ∧ 2 ≤ t.factorization ℓ) ∨
      (∃ ℓ₁ ℓ₂, ℓ₁ ∈ t.primeFactors ∧ ℓ₂ ∈ t.primeFactors ∧ ℓ₁ ≠ ℓ₂) := by
  have ht0 : t ≠ 0 := by omega
  obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  let u : ℕ := t / ℓ
  have htu : ℓ * u = t := Nat.mul_div_cancel' hℓdvd
  have hℓmem : ℓ ∈ t.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hℓprime, hℓdvd, ht0⟩
  by_cases hu1 : u = 1
  · have ht_eq : t = ℓ := by
      rw [← htu, hu1, mul_one]
    exfalso
    exact htnp (ht_eq ▸ hℓprime)
  · obtain ⟨ℓ₂, hℓ₂prime, hℓ₂dvd_u⟩ := Nat.exists_prime_and_dvd hu1
    have hudvd : u ∣ t := by
      use ℓ
      rw [mul_comm u ℓ]
      exact htu.symm
    have hℓ₂dvd_t : ℓ₂ ∣ t := hℓ₂dvd_u.trans hudvd
    by_cases hEq : ℓ₂ = ℓ
    · subst ℓ₂
      obtain ⟨v, hv⟩ := hℓ₂dvd_u
      have hsqdvd : ℓ ^ 2 ∣ t := by
        use v
        calc
          t = ℓ * u := htu.symm
          _ = ℓ * (ℓ * v) := by rw [hv]
          _ = ℓ ^ 2 * v := by ring
      have hle : 2 ≤ t.factorization ℓ :=
        (hℓprime.pow_dvd_iff_le_factorization ht0).mp hsqdvd
      exact Or.inl ⟨ℓ, hℓmem, hle⟩
    · have hℓ₂mem : ℓ₂ ∈ t.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hℓ₂prime, hℓ₂dvd_t, ht0⟩
      exact Or.inr ⟨ℓ, ℓ₂, hℓmem, hℓ₂mem, fun h => hEq h.symm⟩


/-- A nonempty product of nonnegative factors bounded by a constant `B ≤ 1`
is at most `B`. -/
lemma finset_prod_le_const_of_nonempty {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → ℚ} {B : ℚ}
    (hs : s.Nonempty) (hB1 : B ≤ 1)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfB : ∀ i ∈ s, f i ≤ B) :
    ∏ i ∈ s, f i ≤ B := by
  obtain ⟨a, ha⟩ := hs
  have hsplit : f a * ∏ i ∈ s.erase a, f i = ∏ i ∈ s, f i :=
    Finset.mul_prod_erase s f ha
  have herase0 : ∀ i ∈ s.erase a, 0 ≤ f i := by
    intro i hi
    exact hf0 i (Finset.mem_of_mem_erase hi)
  have herasele1 : ∏ i ∈ s.erase a, f i ≤ 1 := by
    calc
      ∏ i ∈ s.erase a, f i ≤ ∏ i ∈ s.erase a, 1 := by
        refine Finset.prod_le_prod₀ herase0 ?_
        intro i hi
        exact (hfB i (Finset.mem_of_mem_erase hi)).trans hB1
      _ = 1 := by simp
  have herase_nonneg : 0 ≤ ∏ i ∈ s.erase a, f i :=
    Finset.prod_nonneg herase0
  calc
    ∏ i ∈ s, f i = f a * ∏ i ∈ s.erase a, f i := hsplit.symm
    _ ≤ B * ∏ i ∈ s.erase a, f i := by
      exact mul_le_mul_of_nonneg_right (hfB a ha) herase_nonneg
    _ ≤ B * 1 := by
      have hB0 : 0 ≤ B := (hf0 a ha).trans (hfB a ha)
      exact mul_le_mul_of_nonneg_left herasele1 hB0
    _ = B := mul_one B


/-- A repeated prime factor already costs at least the square of the base
one-prime factor. -/
lemma repeated_prime_weighted_factor_le_base_sq {q ℓ j : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hqle : q ≤ ℓ) (hj : 2 ≤ j) :
    ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ (j + 1) ≤
      (((q : ℚ) + 1) / (q : ℚ) ^ 2) ^ 2 := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hℓpos : (0 : ℚ) < ℓ := by exact_mod_cast hℓ.pos
  have hnum_nonneg : (0 : ℚ) ≤ ℓ + 1 := by positivity
  have hpow3pos : (0 : ℚ) < (ℓ : ℚ) ^ 3 := by positivity
  have hpowle : (ℓ : ℚ) ^ 3 ≤ (ℓ : ℚ) ^ (j + 1) := by
    have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast hℓ.one_lt.le
    exact pow_le_pow_right₀ hℓ1 (by omega)
  have hfirst : ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ (j + 1) ≤
      ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ 3 :=
    div_le_div_of_nonneg_left hnum_nonneg hpow3pos hpowle
  have hsecond0 : ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ 3 ≤
      ((q : ℚ) + 1) / (q : ℚ) ^ 3 := by
    rw [div_le_div_iff₀ hpow3pos (by positivity : (0 : ℚ) < (q : ℚ) ^ 3)]
    have hqleQ : (q : ℚ) ≤ ℓ := by exact_mod_cast hqle
    have hdiff : ((q : ℚ) + 1) * (ℓ : ℚ) ^ 3 - ((ℓ : ℚ) + 1) * (q : ℚ) ^ 3 =
        ((ℓ : ℚ) - q) *
          ((ℓ : ℚ) ^ 2 * q + (ℓ : ℚ) ^ 2 + ℓ * q ^ 2 + ℓ * q + q ^ 2) := by ring
    have hnonneg : 0 ≤ ((ℓ : ℚ) - q) *
        ((ℓ : ℚ) ^ 2 * q + (ℓ : ℚ) ^ 2 + ℓ * q ^ 2 + ℓ * q + q ^ 2) := by
      have h1 : 0 ≤ (ℓ : ℚ) - q := by linarith
      have h2 : 0 ≤ (ℓ : ℚ) ^ 2 * q + (ℓ : ℚ) ^ 2 + ℓ * q ^ 2 + ℓ * q + q ^ 2 := by positivity
      exact mul_nonneg h1 h2
    nlinarith
  have hq3pos : (0 : ℚ) < (q : ℚ) ^ 3 := by positivity
  have hq4pos : (0 : ℚ) < (q : ℚ) ^ 4 := by positivity
  have hthird : ((q : ℚ) + 1) / (q : ℚ) ^ 3 ≤
      ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 := by
    rw [div_le_div_iff₀ hq3pos hq4pos]
    nlinarith [sq_nonneg ((q : ℚ) + 1), hqpos]
  have hsq : (((q : ℚ) + 1) / (q : ℚ) ^ 2) ^ 2 =
      ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 := by
    field_simp
  exact (hfirst.trans hsecond0).trans (by simpa [hsq] using hthird)


/-- The composite-prime-factor product is bounded by the square of the base
one-prime factor. -/
lemma prod_prime_weighted_factor_le_base_sq {q s t : ℕ}
    (hq : q.Prime) (hs0 : s ≠ 0) (htdvd : t ∣ s)
    (ht1 : 1 < t) (htnp : ¬ t.Prime)
    (hqmin : ∀ ℓ, ℓ.Prime → ℓ ∣ s → q ≤ ℓ) :
    ∏ ℓ ∈ t.primeFactors, ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ (t.factorization ℓ + 1) ≤
      (((q : ℚ) + 1) / (q : ℚ) ^ 2) ^ 2 := by
  classical
  let F : Finset ℕ := t.primeFactors
  let g : ℕ → ℚ := fun ℓ => ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ (t.factorization ℓ + 1)
  let B : ℚ := ((q : ℚ) + 1) / (q : ℚ) ^ 2
  have ht0 : t ≠ 0 := by omega
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have hB1 : B ≤ 1 := by
    dsimp [B]
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < (q : ℚ) ^ 2)]
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
    nlinarith [sq_nonneg ((q : ℚ) - 1)]
  have hgprops : ∀ ℓ ∈ F,
      0 ≤ g ℓ ∧ g ℓ ≤ B := by
    intro ℓ hmem
    have hℓprime : ℓ.Prime := Nat.prime_of_mem_primeFactors hmem
    have hℓdvd_t : ℓ ∣ t := Nat.dvd_of_mem_primeFactors hmem
    have hℓdvd_s : ℓ ∣ s := hℓdvd_t.trans htdvd
    have hqle : q ≤ ℓ := hqmin ℓ hℓprime hℓdvd_s
    have hj : 1 ≤ t.factorization ℓ := by
      have hmemsupp : ℓ ∈ t.factorization.support := by
        rw [Nat.support_factorization]
        exact hmem
      have hpos : 0 < t.factorization ℓ :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmemsupp)
      omega
    constructor
    · dsimp [g]
      positivity
    · dsimp [g, B]
      exact prime_weighted_factor_le_base hq hℓprime hqle hj
  rcases composite_primeFactor_cases ht1 htnp with hrep | htwo
  · obtain ⟨ℓ, hmem, hj2⟩ := hrep
    have hℓprime : ℓ.Prime := Nat.prime_of_mem_primeFactors hmem
    have hℓdvd_s : ℓ ∣ s := (Nat.dvd_of_mem_primeFactors hmem).trans htdvd
    have hqle : q ≤ ℓ := hqmin ℓ hℓprime hℓdvd_s
    have hmain : g ℓ ≤ B ^ 2 := by
      dsimp [g, B]
      exact repeated_prime_weighted_factor_le_base_sq hq hℓprime hqle hj2
    have hsplit : g ℓ * ∏ x ∈ F.erase ℓ, g x = ∏ x ∈ F, g x :=
      Finset.mul_prod_erase F g hmem
    have herasele1 : ∏ x ∈ F.erase ℓ, g x ≤ 1 := by
      calc
        ∏ x ∈ F.erase ℓ, g x ≤ ∏ x ∈ F.erase ℓ, 1 := by
          refine Finset.prod_le_prod₀ (fun x hx => (hgprops x (Finset.mem_of_mem_erase hx)).1) ?_
          intro x hx
          exact ((hgprops x (Finset.mem_of_mem_erase hx)).2).trans hB1
        _ = 1 := by simp
    have herase_nonneg : 0 ≤ ∏ x ∈ F.erase ℓ, g x :=
      Finset.prod_nonneg (fun x hx => (hgprops x (Finset.mem_of_mem_erase hx)).1)
    calc
      ∏ x ∈ F, g x = g ℓ * ∏ x ∈ F.erase ℓ, g x := hsplit.symm
      _ ≤ B ^ 2 * ∏ x ∈ F.erase ℓ, g x := by
        exact mul_le_mul_of_nonneg_right hmain herase_nonneg
      _ ≤ B ^ 2 * 1 := by
        have hB20 : 0 ≤ B ^ 2 := sq_nonneg B
        exact mul_le_mul_of_nonneg_left herasele1 hB20
      _ = B ^ 2 := mul_one _
  · obtain ⟨ℓ₁, ℓ₂, hmem1, hmem2, hne⟩ := htwo
    have hsplit : g ℓ₁ * ∏ x ∈ F.erase ℓ₁, g x = ∏ x ∈ F, g x :=
      Finset.mul_prod_erase F g hmem1
    have hmem2erase : ℓ₂ ∈ F.erase ℓ₁ := by
      rw [Finset.mem_erase]
      exact ⟨fun h => hne h.symm, hmem2⟩
    have herase_ne : (F.erase ℓ₁).Nonempty := ⟨ℓ₂, hmem2erase⟩
    have heraseleB : ∏ x ∈ F.erase ℓ₁, g x ≤ B := by
      apply finset_prod_le_const_of_nonempty herase_ne hB1
      · intro x hx
        exact (hgprops x (Finset.mem_of_mem_erase hx)).1
      · intro x hx
        exact (hgprops x (Finset.mem_of_mem_erase hx)).2
    have herase_nonneg : 0 ≤ ∏ x ∈ F.erase ℓ₁, g x :=
      Finset.prod_nonneg (fun x hx => (hgprops x (Finset.mem_of_mem_erase hx)).1)
    have hmain : g ℓ₁ ≤ B := (hgprops ℓ₁ hmem1).2
    calc
      ∏ x ∈ F, g x = g ℓ₁ * ∏ x ∈ F.erase ℓ₁, g x := hsplit.symm
      _ ≤ B * ∏ x ∈ F.erase ℓ₁, g x := by
        exact mul_le_mul_of_nonneg_right hmain herase_nonneg
      _ ≤ B * B := by
        exact mul_le_mul_of_nonneg_left heraseleB hB0
      _ = B ^ 2 := by ring


/-- **Arithmetic non-normal Sylow estimate.**  If `t` is a composite divisor
of `s` and all prime divisors of `s` are at least `q`, division by `t` costs
at least the squared smallest-prime factor in the weighted cyclic ratio. -/
theorem weighted_psiC_ratio_le_base_sq {q s t : ℕ}
    (hq : q.Prime) (hs0 : s ≠ 0) (htdvd : t ∣ s)
    (ht1 : 1 < t) (htnp : ¬ t.Prime)
    (hqmin : ∀ ℓ, ℓ.Prime → ℓ ∣ s → q ≤ ℓ) :
    (t : ℚ) * (psiC (s / t) : ℚ) / psiC s ≤
      ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 := by
  classical
  have ht0 : t ≠ 0 := by omega
  have htprod : (t : ℚ) * (psiC (s / t) : ℚ) / psiC s =
      ∏ ℓ ∈ t.primeFactors,
        ((ℓ : ℚ) ^ t.factorization ℓ) *
          (psiC (ℓ ^ (s.factorization ℓ - t.factorization ℓ)) : ℚ) /
            (psiC (ℓ ^ s.factorization ℓ) : ℚ) :=
    weighted_psiC_ratio_eq_prod_primeFactors hs0 htdvd
  rw [htprod]
  have hfacle : t.factorization ≤ s.factorization :=
    (Nat.factorization_le_iff_dvd ht0 hs0).mpr htdvd
  let f : ℕ → ℚ := fun ℓ =>
    ((ℓ : ℚ) ^ t.factorization ℓ) *
      (psiC (ℓ ^ (s.factorization ℓ - t.factorization ℓ)) : ℚ) /
        (psiC (ℓ ^ s.factorization ℓ) : ℚ)
  let g : ℕ → ℚ := fun ℓ =>
    ((ℓ : ℚ) + 1) / (ℓ : ℚ) ^ (t.factorization ℓ + 1)
  have hfg : ∏ ℓ ∈ t.primeFactors, f ℓ ≤ ∏ ℓ ∈ t.primeFactors, g ℓ := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro ℓ hmem
      dsimp [f]
      positivity
    · intro ℓ hmem
      have hℓprime : ℓ.Prime := Nat.prime_of_mem_primeFactors hmem
      have hjb : t.factorization ℓ ≤ s.factorization ℓ := hfacle ℓ
      dsimp [f, g]
      exact psiC_prime_pow_weighted_drop_le hℓprime hjb
  have hgprod := prod_prime_weighted_factor_le_base_sq (q := q) (s := s) (t := t)
    hq hs0 htdvd ht1 htnp hqmin
  have hsquare : (((q : ℚ) + 1) / (q : ℚ) ^ 2) ^ 2 =
      ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 := by
    field_simp
  calc
    ∏ ℓ ∈ t.primeFactors, f ℓ ≤ ∏ ℓ ∈ t.primeFactors, g ℓ := hfg
    _ ≤ (((q : ℚ) + 1) / (q : ℚ) ^ 2) ^ 2 := hgprod
    _ = ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 := hsquare


/-- Dropping a positive prime-power exponent costs at least the inverse prime
cyclotomic factor. -/
lemma psiC_prime_pow_div_le_inv_quad_nn {p a b : ℕ} (hp : p.Prime) (hba : b < a) :
    (psiC (p ^ b) : ℚ) / psiC (p ^ a) ≤
      1 / ((p : ℚ) ^ 2 - p + 1) := by
  rw [psiC_prime_pow_div_eq_nn hp]
  have hp1q : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hLpos : (0 : ℚ) < (p : ℚ) ^ 2 - p + 1 := by nlinarith
  have hdenpos : (0 : ℚ) < (p : ℚ) ^ (2 * a + 1) + 1 := by positivity
  rw [div_le_div_iff₀ hdenpos hLpos]
  have hexp : (p : ℚ) ^ (2 * b + 3) = (p : ℚ) ^ 2 * (p : ℚ) ^ (2 * b + 1) := by
    rw [show 2 * b + 3 = 2 + (2 * b + 1) by omega, pow_add]
  have hxge : (p : ℚ) ≤ (p : ℚ) ^ (2 * b + 1) := by
    have hmono : (p : ℚ) ^ 1 ≤ (p : ℚ) ^ (2 * b + 1) :=
      pow_le_pow_right₀ hp1q.le (by omega)
    simpa using hmono
  have key : ((p : ℚ) ^ (2 * b + 1) + 1) * ((p : ℚ) ^ 2 - p + 1) ≤
      (p : ℚ) ^ (2 * b + 3) + 1 := by
    have hdiff : (p : ℚ) ^ (2 * b + 3) + 1 -
        (((p : ℚ) ^ (2 * b + 1) + 1) * ((p : ℚ) ^ 2 - p + 1)) =
        ((p : ℚ) - 1) * ((p : ℚ) ^ (2 * b + 1) - p) := by
      rw [hexp]
      ring
    have hnonneg : 0 ≤ ((p : ℚ) - 1) * ((p : ℚ) ^ (2 * b + 1) - p) := by
      have h1 : 0 ≤ (p : ℚ) - 1 := by linarith
      have h2 : 0 ≤ (p : ℚ) ^ (2 * b + 1) - p := by linarith
      exact mul_nonneg h1 h2
    linarith
  have hmono : (p : ℚ) ^ (2 * b + 3) ≤ (p : ℚ) ^ (2 * a + 1) := by
    exact pow_le_pow_right₀ hp1q.le (by omega)
  calc
    ((p : ℚ) ^ (2 * b + 1) + 1) * ((p : ℚ) ^ 2 - p + 1)
        ≤ (p : ℚ) ^ (2 * b + 3) + 1 := key
    _ ≤ (p : ℚ) ^ (2 * a + 1) + 1 := by linarith
    _ = 1 * ((p : ℚ) ^ (2 * a + 1) + 1) := by ring


/-- **The non-normal Sylow estimate.**  In the exceptional case with
`2r+1` Sylow `r`-subgroups and a cyclic normalizer, the Burnside complement
decomposition gives the displayed strict-case upper bound. -/
theorem psiRatio_le_of_card_sylow_eq_two_mul_add_one
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card G → q ≤ ℓ ∧ ℓ ≤ r)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (hcount : Nat.card (Sylow r G) = 2 * r + 1) :
    psiRatio G ≤ 1 / ((r : ℚ) ^ 2 - r + 1) +
      ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let Zr : Subgroup G := (Subgroup.center G) ⊓ (P : Subgroup G)
  let t : ℕ := 2 * r + 1
  let a : ℕ := (Nat.card G).factorization r
  let s : ℕ := Nat.card M
  let A : ℚ := psi Zr
  let B : ℚ := psi M
  let X : ℚ := psiC (r ^ a)
  let Y : ℚ := psiC s
  let Z : ℚ := psiC (s / t)
  have hnat : psi G ≤ psi Zr * psi M + t * psiC (r ^ a) * psiC (s / t) := by
    simpa [M, Zr, t, a, s] using
      psi_le_nonnormal_sylow_terms (G := G) hr hodd hrdvd P hNC hcount
  have hcomp : Subgroup.IsComplement' M P :=
    MonoidHom.ker_transferSylow_isComplement' P hNC
  have hcardP : Nat.card (P : Subgroup G) = r ^ a := by
    have : Fact r.Prime := ⟨hr⟩
    simpa [a] using Sylow.card_eq_multiplicity P
  have hcardNat : s * r ^ a = Nat.card G := by
    have hmul := hcomp.card_mul_card
    rwa [hcardP] at hmul
  have hcardFintype : Fintype.card G = s * r ^ a :=
    (Nat.card_eq_fintype_card (α := G)).symm.trans hcardNat.symm
  have hMnot : ¬ r ∣ s := by
    simpa [s, M] using MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hrM : r.Coprime s := hr.coprime_iff_not_dvd.mpr hMnot
  have hcop : s.Coprime (r ^ a) := hrM.symm.pow_right a
  have hpsiCden : psiC (Fintype.card G) = psiC s * psiC (r ^ a) := by
    rw [hcardFintype]
    exact psiC_mul_coprime hcop
  have hspos_nat : 0 < s := by
    dsimp [s]
    exact Finite.card_pos
  have hs0 : s ≠ 0 := hspos_nat.ne'
  have hXpos : 0 < X := by
    dsimp [X]
    exact_mod_cast psiC_pos (pow_pos hr.pos a).ne'
  have hYpos : 0 < Y := by
    dsimp [Y]
    exact_mod_cast psiC_pos hs0
  have hXnonneg : 0 ≤ X := hXpos.le
  have hYnonneg : 0 ≤ Y := hYpos.le
  have hDnonneg : 0 ≤ (psiC (Fintype.card G) : ℚ) := by positivity
  have hNq : (psi G : ℚ) ≤
      (psi Zr : ℚ) * psi M + (t : ℚ) * psiC (r ^ a) * psiC (s / t) := by
    exact_mod_cast hnat
  have hmaindiv : psiRatio G ≤
      ((psi Zr : ℚ) * psi M + (t : ℚ) * psiC (r ^ a) * psiC (s / t)) /
        ((psiC s : ℚ) * psiC (r ^ a)) := by
    rw [psiRatio, hpsiCden, Nat.cast_mul]
    have hdennonneg : 0 ≤ (psiC s : ℚ) * psiC (r ^ a) := by positivity
    exact div_le_div_of_nonneg_right hNq hdennonneg
  have hdecomp :
      ((psi Zr : ℚ) * psi M + (t : ℚ) * psiC (r ^ a) * psiC (s / t)) /
        ((psiC s : ℚ) * psiC (r ^ a)) =
      ((psi Zr : ℚ) / psiC (r ^ a)) * ((psi M : ℚ) / psiC s) +
        (t : ℚ) * psiC (s / t) / psiC s := by
    have hxne : (psiC (r ^ a) : ℚ) ≠ 0 := by
      exact_mod_cast (psiC_pos (pow_pos hr.pos a).ne').ne'
    have hyne : (psiC s : ℚ) ≠ 0 := by
      exact_mod_cast (psiC_pos hs0).ne'
    field_simp [hxne, hyne]
  have hBle1 : (psi M : ℚ) / psiC s ≤ 1 := by
    have haai : psi M ≤ psiC (Nat.card M) := by
      have h := aaiStatement_proved (H := M)
      rwa [← Nat.card_eq_fintype_card] at h
    have haai' : psi M ≤ psiC s := by
      simpa [s] using haai
    exact div_le_one_of_le₀ (by exact_mod_cast haai') (by positivity)
  have hAoverXnonneg : 0 ≤ (psi Zr : ℚ) / psiC (r ^ a) := by positivity
  have hfirstweak :
      ((psi Zr : ℚ) / psiC (r ^ a)) * ((psi M : ℚ) / psiC s) ≤
        (psi Zr : ℚ) / psiC (r ^ a) := by
    calc
      ((psi Zr : ℚ) / psiC (r ^ a)) * ((psi M : ℚ) / psiC s)
          ≤ ((psi Zr : ℚ) / psiC (r ^ a)) * 1 :=
        mul_le_mul_of_nonneg_left hBle1 hAoverXnonneg
      _ = (psi Zr : ℚ) / psiC (r ^ a) := by ring
  obtain ⟨e, helt, hcardZ⟩ :=
    exists_card_center_inf_sylow_pow_lt (G := G) hr P hcount
  have hfirst : (psi Zr : ℚ) / psiC (r ^ a) ≤
      1 / ((r : ℚ) ^ 2 - r + 1) := by
    have hZrdef : Zr = (Subgroup.center G) ⊓ (P : Subgroup G) := rfl
    have hAaI : psi Zr ≤ psiC (r ^ e) := by
      have h0 : psi Zr ≤ psiC (Nat.card Zr) := by
        have h := aaiStatement_proved (H := Zr)
        rwa [← Nat.card_eq_fintype_card] at h
      have hcardZ' : Nat.card Zr = r ^ e := by
        simpa [Zr] using hcardZ
      rwa [hcardZ'] at h0
    have hstep1 : (psi Zr : ℚ) / psiC (r ^ a) ≤
        (psiC (r ^ e) : ℚ) / psiC (r ^ a) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hAaI) (by positivity)
    exact hstep1.trans (psiC_prime_pow_div_le_inv_quad_nn hr helt)
  have hCQindex : (centralizerIn (P : Subgroup G) M).index = Nat.card (Sylow r G) :=
    centralizerIn_index_eq_card_sylow_of_sylow (G := G) hr P P hNC
  have htdvd : t ∣ s := by
    let C0 : Subgroup M := centralizerIn (P : Subgroup G) M
    have hlag : C0.index * Nat.card C0 = s := by
      dsimp [s, C0]
      exact C0.index_mul_card
    have hidx : C0.index = t := by
      dsimp [C0, t]
      rw [hCQindex, hcount]
    rw [hidx] at hlag
    exact ⟨Nat.card C0, hlag.symm⟩
  have hMdvdG : s ∣ Fintype.card G := by
    have hnatdvd : Nat.card M ∣ Fintype.card G := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card M
    simpa [s] using hnatdvd
  have ht1 : 1 < t := by
    dsimp [t]
    have hrpos := hr.pos
    omega
  have htnp : ¬ t.Prime := by
    intro htprime
    have htdvdG : t ∣ Fintype.card G := htdvd.trans hMdvdG
    have htbound := (hmin t htprime htdvdG).2
    dsimp [t] at htbound
    omega
  have hqmin : ∀ ℓ, ℓ.Prime → ℓ ∣ s → q ≤ ℓ := by
    intro ℓ hℓ hdvd
    exact (hmin ℓ hℓ (hdvd.trans hMdvdG)).1
  have hsecond : (t : ℚ) * psiC (s / t) / psiC s ≤
      ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 :=
    weighted_psiC_ratio_le_base_sq hq hs0 htdvd ht1 htnp hqmin
  calc
    psiRatio G ≤ ((psi Zr : ℚ) * psi M + (t : ℚ) * psiC (r ^ a) * psiC (s / t)) /
        ((psiC s : ℚ) * psiC (r ^ a)) := hmaindiv
    _ = ((psi Zr : ℚ) / psiC (r ^ a)) * ((psi M : ℚ) / psiC s) +
          (t : ℚ) * psiC (s / t) / psiC s := hdecomp
    _ ≤ (psi Zr : ℚ) / psiC (r ^ a) +
          (t : ℚ) * psiC (s / t) / psiC s := by
      linarith
    _ ≤ (1 / ((r : ℚ) ^ 2 - r + 1)) +
          (t : ℚ) * psiC (s / t) / psiC s := by
      linarith
    _ ≤ 1 / ((r : ℚ) ^ 2 - r + 1) +
          ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 := by
      linarith

end PsiQ2
