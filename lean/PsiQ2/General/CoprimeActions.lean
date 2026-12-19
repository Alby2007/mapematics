import PsiQ2.General.ElementOrderSums
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Card

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

lemma exists_fixed_pow_orderOf_eq_prime {K : Type*} [Group K] [Fintype K] [IsCyclic K]
    {p a : ℕ} (hp : p.Prime) (hcard : Nat.card K = p ^ a)
    (φ : MulAut K) {x : K} (hx1 : x ≠ 1) (hxfix : φ x = x) :
    ∃ z : K, φ z = z ∧ orderOf z = p := by
  have hxdvd : orderOf x ∣ p ^ a := by
    rw [← hcard]
    exact orderOf_dvd_natCard x
  obtain ⟨b, hb_le, hb⟩ := (Nat.dvd_prime_pow hp).mp hxdvd
  have hbpos : 0 < b := by
    by_contra hb0
    have : b = 0 := by omega
    subst b
    simp at hb
    exact hx1 hb
  use x ^ (p ^ (b - 1))
  constructor
  · rw [map_pow, hxfix]
  · have hfin : Finite K := inferInstance
    rw [orderOf_pow]
    have hgcd : Nat.gcd (orderOf x) (p ^ (b - 1)) = p ^ (b - 1) := by
      rw [hb]
      exact Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega : b - 1 ≤ b))
    rw [hgcd, hb]
    have hppos : 0 < p := hp.pos
    have hdiv : p ^ b / p ^ (b - 1) = p := by
      have hexp : b - (b - 1) = 1 := by omega
      rw [Nat.pow_div (by omega : b - 1 ≤ b) hppos, hexp, pow_one]
    exact hdiv

end PsiQ2

namespace PsiQ2

instance powMonoidHom_range_characteristic {K : Type*} [CommGroup K] (d : ℕ) :
    ((powMonoidHom d : K →* K).range).Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]
  intro φ y hy
  rw [Subgroup.mem_map] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  subst y
  rw [MonoidHom.mem_range] at hx ⊢
  obtain ⟨u, hu⟩ := hx
  use φ u
  rw [← hu]
  simp [powMonoidHom]

end PsiQ2

namespace PsiQ2

lemma mulAut_pow_apply {K : Type*} [Group K] (φ : MulAut K) (n : ℕ) (x : K) :
    (φ ^ n) x = φ^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, MulAut.mul_apply, ih, Function.iterate_succ_apply]

end PsiQ2

namespace PsiQ2

lemma iterate_eq_pow_mul_of_fixed {K : Type*} [CommGroup K]
    (φ : MulAut K) {x g : K} (hx : φ x = x) (hg : φ g = x * g) (n : ℕ) :
    φ^[n] g = x ^ n * g := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        φ^[n + 1] g = φ (φ^[n] g) := by
          rw [Function.iterate_succ_apply']
        _ = φ (x ^ n * g) := by rw [ih]
        _ = x ^ n * (x * g) := by simp [map_mul, map_pow, hx, hg]
        _ = x ^ (n + 1) * g := by rw [pow_succ, mul_assoc]

end PsiQ2

namespace PsiQ2

lemma card_powMonoidHom_range_prime_pow {K : Type*} [Group K] [Fintype K] [IsCyclic K]
    {p a : ℕ} (hp : p.Prime) (hcard : Nat.card K = p ^ (a + 1)) :
    letI := IsCyclic.commGroup (α := K)
    Nat.card ((powMonoidHom p : K →* K).range) = p ^ a := by
  letI := IsCyclic.commGroup (α := K)
  have hr := IsCyclic.card_powMonoidHom_range K p
  rw [hcard] at hr
  have hdvd : p ∣ p ^ (a + 1) := by
    use p ^ a
    rw [pow_succ, mul_comm]
  have hgcd : Nat.gcd (p ^ (a + 1)) p = p := Nat.gcd_eq_right hdvd
  rw [hgcd] at hr
  have hdiv : p ^ (a + 1) / p = p ^ a := by
    have hexp : a + 1 - 1 = a := by omega
    have hdiv0 : p ^ (a + 1) / p ^ 1 = p ^ (a + 1 - 1) :=
      Nat.pow_div (by omega : 1 ≤ a + 1) hp.pos
    simpa [hexp] using hdiv0
  exact hr.trans hdiv

end PsiQ2

namespace PsiQ2

/-- Coprime-order automorphisms of cyclic prime-power groups which fix the
`p`-torsion are trivial.  This is the inductive core of HLM Lemma 2.3(7). -/
lemma mulAut_eq_one_of_card_prime_pow_of_fixes_p_torsion {p : ℕ} (hp : p.Prime) :
    ∀ a : ℕ, ∀ {K : Type*} [CommGroup K] [Fintype K] [IsCyclic K],
      Nat.card K = p ^ a →
      ∀ φ : MulAut K, (orderOf φ).Coprime p →
      (∀ z : K, z ^ p = 1 → φ z = z) → φ = 1 := by
  intro a
  induction a with
  | zero =>
      intro K instComm instFin instCyc hcard φ hcop hfix
      have hcard1F : Fintype.card K = 1 := by
        rw [← Nat.card_eq_fintype_card]
        simpa using hcard
      obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hcard1F
      have hu1 : u = 1 := (hu 1).symm
      ext x
      have hx1 : x = 1 := (hu x).trans hu1
      simp [hx1]
  | succ a ih =>
      intro K instComm instFin instCyc hcard φ hcop hfix
      let H : Subgroup K := (powMonoidHom p : K →* K).range
      have hsurj : Function.Surjective (powMonoidHom p : K →* K).rangeRestrict :=
        MonoidHom.rangeRestrict_surjective _
      haveI : IsCyclic H := by
        change IsCyclic ((powMonoidHom p : K →* K).range)
        exact isCyclic_of_surjective (powMonoidHom p : K →* K).rangeRestrict hsurj
      have hHcard : Nat.card H = p ^ a := by
        change Nat.card ((powMonoidHom p : K →* K).range) = p ^ a
        have hr := IsCyclic.card_powMonoidHom_range K p
        rw [hcard] at hr
        have hdvd : p ∣ p ^ (a + 1) := by
          use p ^ a
          rw [pow_succ, mul_comm]
        have hgcd : Nat.gcd (p ^ (a + 1)) p = p := Nat.gcd_eq_right hdvd
        rw [hgcd] at hr
        have hdiv : p ^ (a + 1) / p = p ^ a := by
          have hexp : a + 1 - 1 = a := by omega
          have hdiv0 : p ^ (a + 1) / p ^ 1 = p ^ (a + 1 - 1) :=
            Nat.pow_div (by omega : 1 ≤ a + 1) hp.pos
          simpa [hexp] using hdiv0
        exact hr.trans hdiv
      let φH : MulAut H := MulAut.characteristic H φ
      have hcopH : (orderOf φH).Coprime p := by
        have hdvd : orderOf φH ∣ orderOf φ :=
          orderOf_map_dvd (MulAut.characteristic H) φ
        exact Nat.Coprime.coprime_dvd_left hdvd hcop
      have hfixH : ∀ z : H, z ^ p = 1 → φH z = z := by
        intro z hz
        apply Subtype.ext
        change φ (z : K) = (z : K)
        apply hfix
        have hzval : (((z ^ p : H) : K)) = (((1 : H) : K)) := congrArg Subtype.val hz
        simpa using hzval
      have hH1 : φH = 1 := ih hHcard φH hcopH hfixH
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp instCyc
      have hgmem : φ g ∈ Subgroup.zpowers g := by
        rw [hg]
        exact Subgroup.mem_top _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgmem
      have hgpH : g ^ p ∈ H := by
        change g ^ p ∈ (powMonoidHom p : K →* K).range
        exact MonoidHom.mem_range.mpr ⟨g, rfl⟩
      have hfixgpH : φ (g ^ p) = g ^ p := by
        have hz : φH ⟨g ^ p, hgpH⟩ = ⟨g ^ p, hgpH⟩ := by
          rw [hH1]
          rfl
        have hzval := congrArg Subtype.val hz
        simpa [φH] using hzval
      have hkexp : g ^ (k * (p : ℤ)) = g ^ (p : ℤ) := by
        calc
          g ^ (k * (p : ℤ)) = (g ^ k) ^ (p : ℤ) := zpow_mul g k (p : ℤ)
          _ = (g ^ k) ^ p := zpow_natCast (g ^ k) p
          _ = (φ g) ^ p := by rw [hk]
          _ = φ (g ^ p) := by rw [map_pow]
          _ = g ^ p := hfixgpH
          _ = g ^ (p : ℤ) := (zpow_natCast g p).symm
      have hmodeq : k * (p : ℤ) ≡ (p : ℤ) [ZMOD (orderOf g : ℤ)] :=
        zpow_eq_zpow_iff_modEq.mp hkexp
      rw [orderOf_eq_card_of_zpowers_eq_top hg, hcard] at hmodeq
      have hdN : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (k - 1) * (p : ℤ) := by
        have hd := hmodeq.symm.dvd
        have hexpand : k * (p : ℤ) - (p : ℤ) = (k - 1) * (p : ℤ) := by ring
        rwa [hexpand] at hd
      have hpcast_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hdvd : ((p ^ a : ℕ) : ℤ) ∣ k - 1 := by
        have hd := hdN
        have hfac : ((p ^ (a + 1) : ℕ) : ℤ) = ((p ^ a : ℕ) : ℤ) * (p : ℤ) := by
          simp [pow_succ]
        have hrewrite : ((p ^ a : ℕ) : ℤ) * (p : ℤ) ∣ (k - 1) * (p : ℤ) := by
          rwa [hfac] at hd
        exact Int.dvd_of_mul_dvd_mul_right hpcast_ne hrewrite
      let x : K := g ^ (k - 1)
      have hxp : x ^ p = 1 := by
        have hdvdN : (orderOf g : ℤ) ∣ (k - 1) * (p : ℤ) := by
          rw [orderOf_eq_card_of_zpowers_eq_top hg, hcard]
          exact hdN
        have hzpow : x ^ (p : ℤ) = 1 := by
          calc
            x ^ (p : ℤ) = (g ^ (k - 1)) ^ (p : ℤ) := rfl
            _ = g ^ ((k - 1) * (p : ℤ)) := (zpow_mul g (k - 1) (p : ℤ)).symm
            _ = 1 := orderOf_dvd_iff_zpow_eq_one.mp hdvdN
        simpa [zpow_natCast] using hzpow
      have hfx : φ x = x := hfix x hxp
      have hgx : φ g = x * g := by
        calc
          φ g = g ^ k := hk.symm
          _ = g ^ ((k - 1) + 1) := by congr 1; ring
          _ = g ^ (k - 1) * g ^ (1 : ℤ) := zpow_add g (k - 1) 1
          _ = x * g := by simp [x]
      let m : ℕ := orderOf φ
      have hiter := iterate_eq_pow_mul_of_fixed φ hfx hgx m
      have hphim : φ^[m] g = g := by
        have hpowφ : φ ^ m = 1 := by
          dsimp [m]
          exact pow_orderOf_eq_one φ
        have happly := congrArg (fun ψ : MulAut K => ψ g) hpowφ
        rw [mulAut_pow_apply] at happly
        simpa using happly
      have hxg : x ^ m * g = g := by
        have h := hiter
        rw [hphim] at h
        exact h.symm
      have hxm : x ^ m = 1 := by
        have hxg': x ^ m * g = 1 * g := by simpa using hxg
        exact mul_right_cancel hxg'
      have hodivp : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one hxp
      have hodivm : orderOf x ∣ m := orderOf_dvd_of_pow_eq_one hxm
      have hodivgcd : orderOf x ∣ Nat.gcd m p := Nat.dvd_gcd hodivm hodivp
      have hgcd1 : Nat.gcd m p = 1 := by
        dsimp [m]
        exact hcop
      have ho1 : orderOf x = 1 := by
        rw [hgcd1] at hodivgcd
        exact Nat.dvd_one.mp hodivgcd
      have hx1 : x = 1 := orderOf_eq_one_iff.mp ho1
      have hgfix : φ g = g := by
        simpa [hx1] using hgx
      ext y
      have hymem : y ∈ Subgroup.zpowers g := by
        rw [hg]
        exact Subgroup.mem_top _
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hymem
      calc
        φ y = φ (g ^ j) := by rw [← hj]
        _ = (φ g) ^ j := by simp
        _ = g ^ j := by rw [hgfix]
        _ = y := hj

end PsiQ2

namespace PsiQ2

lemma fixes_p_torsion_of_fixed_order_prime {K : Type*} [CommGroup K] [Fintype K] [IsCyclic K]
    {p a : ℕ} (_hp : p.Prime) (ha : 0 < a) (hcard : Nat.card K = p ^ a)
    (φ : MulAut K) {z : K} (hzorder : orderOf z = p) (hzfix : φ z = z) :
    ∀ w : K, w ^ p = 1 → φ w = w := by
  let T : Subgroup K := (powMonoidHom p : K →* K).ker
  have hTcard : Nat.card T = p := by
    change Nat.card (powMonoidHom p : K →* K).ker = p
    have hk := IsCyclic.card_powMonoidHom_ker K p
    rw [hcard] at hk
    have hdvd : p ∣ p ^ a := by
      have h := Nat.pow_dvd_pow p (show 1 ≤ a by omega)
      simpa using h
    have hgcd : Nat.gcd (p ^ a) p = p := Nat.gcd_eq_right hdvd
    rw [hgcd] at hk
    exact hk
  have hzcard : Nat.card (Subgroup.zpowers z) = p := by
    rw [Nat.card_zpowers, hzorder]
  have hT_eq : Subgroup.zpowers z = T := by
    have hceq : Nat.card (Subgroup.zpowers z) = Nat.card T := by
      rw [hzcard, hTcard]
    exact (IsCyclic.subgroup_eq_iff_card_eq).mpr hceq
  intro w hw
  have hwT : w ∈ T := by
    change (powMonoidHom p : K →* K) w = 1
    exact hw
  have hwz : w ∈ Subgroup.zpowers z := by
    rw [hT_eq]
    exact hwT
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hwz
  calc
    φ w = φ (z ^ j) := by rw [← hj]
    _ = (φ z) ^ j := by simp
    _ = z ^ j := by rw [hzfix]
    _ = w := hj

end PsiQ2

namespace PsiQ2

/-- A coprime-order automorphism of a cyclic `p`-group with a nontrivial fixed
point is trivial. -/
lemma mulAut_eq_one_of_fixed_nontrivial {K : Type*} [CommGroup K] [Fintype K] [IsCyclic K]
    {p a : ℕ} (hp : p.Prime) (hcard : Nat.card K = p ^ a)
    (φ : MulAut K) (hcop : (orderOf φ).Coprime p)
    {x : K} (hx1 : x ≠ 1) (hxfix : φ x = x) : φ = 1 := by
  have hxdvd : orderOf x ∣ p ^ a := by
    rw [← hcard]
    exact orderOf_dvd_natCard x
  have ha : 0 < a := by
    by_contra hna
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at hxdvd
    have ho1 : orderOf x = 1 := Nat.dvd_one.mp hxdvd
    exact hx1 (orderOf_eq_one_iff.mp ho1)
  obtain ⟨z, hzfix, hzorder⟩ :=
    exists_fixed_pow_orderOf_eq_prime hp hcard φ hx1 hxfix
  have hfixall : ∀ w : K, w ^ p = 1 → φ w = w :=
    fixes_p_torsion_of_fixed_order_prime hp ha hcard φ hzorder hzfix
  exact mulAut_eq_one_of_card_prime_pow_of_fixes_p_torsion hp a hcard φ hcop hfixall

/-- **HLM Lemma 2.3(7), automorphism form.** A coprime-order automorphism of a
cyclic `p`-group is either trivial or fixed-point-free. -/
lemma mulAut_trivial_or_fixedPointFree {K : Type*} [CommGroup K] [Fintype K] [IsCyclic K]
    {p a : ℕ} (hp : p.Prime) (hcard : Nat.card K = p ^ a)
    (φ : MulAut K) (hcop : (orderOf φ).Coprime p) :
    φ = 1 ∨ MonoidHom.FixedPointFree ⇑φ := by
  by_cases hφ : φ = 1
  · exact Or.inl hφ
  · right
    intro x hxfix
    by_contra hx1
    exact hφ (mulAut_eq_one_of_fixed_nontrivial hp hcard φ hcop hx1 hxfix)

end PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

/-- The part of a complement `F` centralizing a normal subgroup `P`, viewed as a
subgroup of `F`. -/
def centralizerIn (P F : Subgroup G) : Subgroup F :=
  (Subgroup.centralizer (P : Set G)).comap F.subtype

lemma mem_centralizerIn {P F : Subgroup G} {f : F} :
    f ∈ centralizerIn P F ↔ ∀ x : P, (x : G) * (f : G) = (f : G) * (x : G) := by
  unfold centralizerIn
  constructor
  · intro hf x
    exact (Subgroup.mem_centralizer_iff.mp hf) x x.2
  · intro hf
    change (f : G) ∈ Subgroup.centralizer (P : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro x hxP
    exact hf ⟨x, hxP⟩

/-- **S3**. If `f` centralizes a coprime-order subgroup `P`, multiplication by `f`
multiplies element orders. -/
theorem orderOf_mul_of_mem_centralizerIn {P F : Subgroup G}
    (hcop : (Fintype.card P).Coprime (Fintype.card F))
    (x : P) {f : F} (hf : f ∈ centralizerIn P F) :
    orderOf ((x : G) * (f : G)) = orderOf x * orderOf f := by
  have hcomm : Commute (x : G) (f : G) := by
    exact (mem_centralizerIn.mp hf) x
  have hxco : (orderOf (x : G)).Coprime (orderOf (f : G)) := by
    have hxdvd : orderOf (x : G) ∣ Fintype.card P := by
      rw [Subgroup.orderOf_coe]
      exact orderOf_dvd_card
    have hfdvd : orderOf (f : G) ∣ Fintype.card F := by
      rw [Subgroup.orderOf_coe]
      exact orderOf_dvd_card
    exact Nat.Coprime.coprime_dvd_right hfdvd (Nat.Coprime.coprime_dvd_left hxdvd hcop)
  simpa [Subgroup.orderOf_coe] using
    hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hxco

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

/-- **S2**. Under a fixed-point-free coprime action, every element of the coset
`P * f` is conjugate to `f`. -/
theorem isConj_mul_of_fixedPointFree {P F : Subgroup G} [P.Normal] (f : F)
    (hfp : MonoidHom.FixedPointFree ⇑(MulAut.conjNormal (G := G) (H := P) (f : G))) (x : P) :
    IsConj ((x : G) * (f : G)) (f : G) := by
  let φ : MulAut P := MulAut.conjNormal (G := G) (H := P) (f : G)
  have hsurj : Function.Surjective (MonoidHom.commutatorMap ⇑φ) :=
    hfp.commutatorMap_surjective
  obtain ⟨y, hy⟩ := hsurj x
  rw [isConj_iff]
  use (y : G)⁻¹
  have hy' : MonoidHom.commutatorMap ⇑φ y = x := hy
  dsimp [MonoidHom.commutatorMap] at hy'
  have hyG : (x : G) = (y : G) * ((φ y : P) : G)⁻¹ := by
    have hycoe : ((y / φ y : P) : G) = (x : G) := congrArg Subtype.val hy'
    simpa [div_eq_mul_inv] using hycoe.symm
  have hφyG : ((φ y : P) : G) = (f : G) * (y : G) * (f : G)⁻¹ := by
    exact MulAut.conjNormal_apply (f : G) y
  rw [hyG, hφyG]
  simp
  group

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

/-- Reindexing the element-order sum over the canonical decomposition of a complement. -/
theorem psi_eq_sum_prod_of_isComplement {P F : Subgroup G}
    (hcomp : Subgroup.IsComplement' P F) :
    psi G = ∑ x : P, ∑ f : F, orderOf ((x : G) * (f : G)) := by
  let e : P × F ≃ G := Equiv.ofBijective (fun xf : P × F => (xf.1 : G) * (xf.2 : G)) hcomp
  dsimp [psi]
  calc
    ∑ g : G, orderOf g = ∑ xf : P × F, orderOf (e xf) := by
      exact (Equiv.sum_comp e (fun g : G => orderOf g)).symm
    _ = ∑ xf : P × F, orderOf ((xf.1 : G) * (xf.2 : G)) := rfl
    _ = ∑ x : P, ∑ f : F, orderOf ((x : G) * (f : G)) := by
      exact Fintype.sum_prod_type _

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

theorem orderOf_mul_eq_orderOf_of_fixedPointFree {P F : Subgroup G} [P.Normal] (f : F)
    (hfp : MonoidHom.FixedPointFree ⇑(MulAut.conjNormal (G := G) (H := P) (f : G))) (x : P) :
    orderOf ((x : G) * (f : G)) = orderOf (f : G) := by
  have hc := isConj_mul_of_fixedPointFree (P := P) (F := F) f hfp x
  rw [isConj_iff] at hc
  obtain ⟨c, hc⟩ := hc
  have hs : SemiconjBy c ((x : G) * (f : G)) (f : G) := by
    change c * ((x : G) * (f : G)) = (f : G) * c
    calc
      c * ((x : G) * (f : G)) = (c * ((x : G) * (f : G)) * c⁻¹) * c := by
        group
      _ = (f : G) * c := by rw [hc]
  exact SemiconjBy.orderOf_eq c hs

/-- The sum over one fixed-point-free coset is constant. -/
theorem sum_orderOf_coset_eq_card_mul_of_fixedPointFree {P F : Subgroup G} [P.Normal] (f : F)
    (hfp : MonoidHom.FixedPointFree ⇑(MulAut.conjNormal (G := G) (H := P) (f : G))) :
    (∑ x : P, orderOf ((x : G) * (f : G))) = Fintype.card P * orderOf (f : G) := by
  calc
    (∑ x : P, orderOf ((x : G) * (f : G))) = ∑ x : P, orderOf (f : G) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      exact orderOf_mul_eq_orderOf_of_fixedPointFree (P := P) (F := F) f hfp x
    _ = Fintype.card P * orderOf (f : G) := by
      simp [Finset.sum_const, Finset.card_univ]

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

/-- The sum over one centralizing coset. -/
theorem sum_orderOf_coset_eq_psi_mul_of_mem_centralizerIn {P F : Subgroup G}
    (hcop : (Fintype.card P).Coprime (Fintype.card F))
    {f : F} (hf : f ∈ centralizerIn P F) :
    (∑ x : P, orderOf ((x : G) * (f : G))) = psi P * orderOf (f : G) := by
  calc
    (∑ x : P, orderOf ((x : G) * (f : G))) = ∑ x : P, orderOf x * orderOf f := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      exact orderOf_mul_of_mem_centralizerIn (P := P) (F := F) hcop x hf
    _ = (∑ x : P, orderOf x) * orderOf f := by
      rw [Finset.sum_mul]
    _ = psi P * orderOf (f : G) := by
      dsimp [psi]
      rw [Subgroup.orderOf_coe]

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

lemma sum_orderOf_filter_centralizerIn_eq_psi (P F : Subgroup G) :
    (∑ f ∈ (Finset.univ : Finset F) with f ∈ centralizerIn P F, orderOf (f : G)) =
      psi (centralizerIn P F) := by
  classical
  rw [Finset.sum_subtype (p := fun f => f ∈ centralizerIn P F) ((Finset.univ : Finset F).filter (fun f => f ∈ centralizerIn P F)) (fun f => by simp) (fun f => orderOf (f : G))]
  dsimp [psi]
  refine Finset.sum_congr rfl ?_
  intro z hz
  exact (Subgroup.orderOf_coe (H := F) (z : F)).trans
    (Subgroup.orderOf_coe (H := centralizerIn P F) z)

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

lemma sum_filter_centralizer_cosets {P F : Subgroup G}
    (hcop : (Fintype.card P).Coprime (Fintype.card F)) :
    (∑ f ∈ (Finset.univ : Finset F) with f ∈ centralizerIn P F,
        ∑ x : P, orderOf ((x : G) * (f : G))) =
      psi P * psi (centralizerIn P F) := by
  calc
    (∑ f ∈ (Finset.univ : Finset F) with f ∈ centralizerIn P F,
        ∑ x : P, orderOf ((x : G) * (f : G)))
        = ∑ f ∈ (Finset.univ : Finset F) with f ∈ centralizerIn P F,
          psi P * orderOf (f : G) := by
          refine Finset.sum_congr rfl ?_
          intro f hf
          have hmem : f ∈ centralizerIn P F := by
            simpa using Finset.mem_filter.mp hf |>.2
          exact sum_orderOf_coset_eq_psi_mul_of_mem_centralizerIn
            (P := P) (F := F) hcop hmem
    _ = psi P * (∑ f ∈ (Finset.univ : Finset F) with f ∈ centralizerIn P F,
          orderOf (f : G)) := by
          rw [Finset.mul_sum]
    _ = psi P * psi (centralizerIn P F) := by
          rw [sum_orderOf_filter_centralizerIn_eq_psi]

lemma sum_filter_noncentralizer_cosets {P F : Subgroup G} [P.Normal]
    (hfpall : ∀ f : F, f ∉ centralizerIn P F →
      MonoidHom.FixedPointFree ⇑(MulAut.conjNormal (G := G) (H := P) (f : G))) :
    (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
        ∑ x : P, orderOf ((x : G) * (f : G))) =
      Fintype.card P * (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
        orderOf (f : G)) := by
  calc
    (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
        ∑ x : P, orderOf ((x : G) * (f : G)))
        = ∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
          Fintype.card P * orderOf (f : G) := by
          refine Finset.sum_congr rfl ?_
          intro f hf
          have hmem : f ∉ centralizerIn P F := by
            simpa using Finset.mem_filter.mp hf |>.2
          exact sum_orderOf_coset_eq_card_mul_of_fixedPointFree
            (P := P) (F := F) f (hfpall f hmem)
    _ = Fintype.card P * (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
          orderOf (f : G)) := by
          rw [Finset.mul_sum]

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

/-- **S4, conditional form.** The semidirect element-order identity, proved from the
complement decomposition and the additional hypothesis that every noncentralising
element acts fixed-point-freely. The missing fixed-point-free alternative (S1) is
therefore isolated exactly as `hfpall`. -/
theorem psi_eq_of_isComplement_and_fixedPointFree {P F : Subgroup G} [P.Normal]
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Fintype.card P).Coprime (Fintype.card F))
    (hfpall : ∀ f : F, f ∉ centralizerIn P F →
      MonoidHom.FixedPointFree ⇑(MulAut.conjNormal (G := G) (H := P) (f : G))) :
    psi G = psi P * psi (centralizerIn P F) +
      Fintype.card P * (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
        orderOf (f : G)) := by
  calc
    psi G = ∑ x : P, ∑ f : F, orderOf ((x : G) * (f : G)) :=
      psi_eq_sum_prod_of_isComplement (P := P) (F := F) hcomp
    _ = ∑ f : F, ∑ x : P, orderOf ((x : G) * (f : G)) := by
      exact Finset.sum_comm
    _ = (∑ f ∈ (Finset.univ : Finset F) with f ∈ centralizerIn P F,
          ∑ x : P, orderOf ((x : G) * (f : G))) +
        (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
          ∑ x : P, orderOf ((x : G) * (f : G))) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset F))
          (p := fun f => f ∈ centralizerIn P F)
          (f := fun f => ∑ x : P, orderOf ((x : G) * (f : G)))]
    _ = psi P * psi (centralizerIn P F) +
        Fintype.card P * (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
          orderOf (f : G)) := by
        rw [sum_filter_centralizer_cosets (P := P) (F := F) hcop,
          sum_filter_noncentralizer_cosets (P := P) (F := F) hfpall]

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

lemma conj_aut_coprime_order {P F : Subgroup G} [P.Normal]
    {p a : ℕ} (_hp : p.Prime) (ha : 0 < a) (hcard : Nat.card P = p ^ a)
    (hcop : (Nat.card P).Coprime (Nat.card F)) (f : F) :
    (orderOf (MulAut.conjNormal (G := G) (H := P) (f : G))).Coprime p := by
  have hpdvd : p ∣ p ^ a := by
    have h := Nat.pow_dvd_pow p (show 1 ≤ a by omega)
    simpa using h
  have hcardP_nat : Nat.card P = Fintype.card P := Nat.card_eq_fintype_card
  have hcardF_nat : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hp_cop_cardF : p.Coprime (Nat.card F) := by
    rw [hcard] at hcop
    exact Nat.Coprime.coprime_dvd_left hpdvd hcop
  have horddvdF : orderOf (MulAut.conjNormal (G := G) (H := P) (f : G)) ∣ Nat.card F := by
    have h1 := orderOf_map_dvd (MulAut.conjNormal (G := G) (H := P)) (f : G)
    rw [Subgroup.orderOf_coe] at h1
    exact h1.trans (orderOf_dvd_natCard (f : F))
  exact (Nat.Coprime.coprime_dvd_right horddvdF hp_cop_cardF).symm

/-- **S1**. In the coprime cyclic prime-power setting, conjugation by a complement
element is either trivial on `P` or fixed-point-free. -/
theorem conj_action_trivial_or_fixedPointFree {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcard : Nat.card P = p ^ a)
    (hcop : (Nat.card P).Coprime (Nat.card F)) (f : F) :
    (∀ x : P, MulAut.conjNormal (G := G) (H := P) (f : G) x = x) ∨
      MonoidHom.FixedPointFree ⇑(MulAut.conjNormal (G := G) (H := P) (f : G)) := by
  letI : CommGroup P := IsCyclic.commGroup (α := P)
  let φ : MulAut P := MulAut.conjNormal (G := G) (H := P) (f : G)
  have hcopφ : (orderOf φ).Coprime p :=
    conj_aut_coprime_order (P := P) (F := F) hp ha hcard hcop f
  have h := mulAut_trivial_or_fixedPointFree (K := P) hp hcard φ hcopφ
  cases h with
  | inl hφ =>
      left
      intro x
      have hx := congrArg (fun ψ : MulAut P => ψ x) hφ
      dsimp [φ] at hx ⊢
      simpa using hx
  | inr hfp =>
      right
      exact hfp

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

theorem conj_action_fixedPointFree_of_not_mem_centralizerIn {P F : Subgroup G}
    [P.Normal] [IsCyclic P] {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcard : Nat.card P = p ^ a)
    (hcop : (Nat.card P).Coprime (Nat.card F)) {f : F}
    (hf : f ∉ centralizerIn P F) :
    MonoidHom.FixedPointFree ⇑(MulAut.conjNormal (G := G) (H := P) (f : G)) := by
  have hdich := conj_action_trivial_or_fixedPointFree
    (P := P) (F := F) hp ha hcard hcop f
  cases hdich with
  | inr hfp => exact hfp
  | inl htriv =>
      exfalso
      apply hf
      rw [mem_centralizerIn]
      intro x
      have hx : MulAut.conjNormal (G := G) (H := P) (f : G) x = x := htriv x
      have hxG : (f : G) * (x : G) * (f : G)⁻¹ = (x : G) := by
        have hv := congrArg Subtype.val hx
        simpa [MulAut.conjNormal_apply] using hv
      have hcomm : (f : G) * (x : G) = (x : G) * (f : G) := by
        calc
          (f : G) * (x : G) = ((f : G) * (x : G) * (f : G)⁻¹) * (f : G) := by group
          _ = (x : G) * (f : G) := by rw [hxG]
      exact hcomm.symm

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

/-- **HLM Lemma 2.3(6), internal complement form.** For a cyclic prime-power
normal subgroup with a coprime complement, the element-order sum splits into
centralizing and fixed-point-free cosets. -/
theorem psi_eq_of_prime_power_complement {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcard : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F)) :
    psi G = psi P * psi (centralizerIn P F) +
      Fintype.card P * (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
        orderOf f) := by
  have hcopFT : (Fintype.card P).Coprime (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hcop
  have hfpall : ∀ f : F, f ∉ centralizerIn P F →
      MonoidHom.FixedPointFree ⇑(MulAut.conjNormal (G := G) (H := P) (f : G)) := by
    intro f hf
    exact conj_action_fixedPointFree_of_not_mem_centralizerIn
      (P := P) (F := F) hp ha hcard hcop hf
  have h := psi_eq_of_isComplement_and_fixedPointFree
    (P := P) (F := F) hcomp hcopFT hfpall
  simpa [Subgroup.orderOf_coe] using h

end PsiQ2

namespace PsiQ2

universe u

variable {G : Type u} [Group G] [Fintype G]

lemma commute_of_mem_zpowers_of_commute {a b x y : G} (hcomm : Commute a b)
    (hx : x ∈ Subgroup.zpowers a) (hy : y ∈ Subgroup.zpowers b) :
    Commute x y := by
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [← hi, ← hj]
  exact hcomm.zpow_zpow i j

/-- The direct-product isomorphism induced by a complement whose elements all
centralise the normal factor. -/
noncomputable def mulEquivProdOfCentralisingComplement {P F : Subgroup G}
    (hcomp : Subgroup.IsComplement' P F)
    (hcentral : ∀ f : F, f ∈ centralizerIn P F) :
    P × F ≃* G := by
  let mhom : P × F →* G :=
    { toFun := fun x => (x.1 : G) * (x.2 : G)
      map_one' := by simp
      map_mul' := by
        intro x y
        have hcomm : (y.1 : G) * (x.2 : G) = (x.2 : G) * (y.1 : G) :=
          (mem_centralizerIn.mp (hcentral x.2)) y.1
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        calc
          ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G))
              = (x.1 : G) * ((y.1 : G) * (x.2 : G)) * (y.2 : G) := by group
          _ = (x.1 : G) * ((x.2 : G) * (y.1 : G)) * (y.2 : G) := by rw [hcomm]
          _ = ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G)) := by group }
  exact MulEquiv.ofBijective mhom hcomp

/-- In the fully centralising complement case, non-nilpotence of the ambient
group descends to non-nilpotence of the complement. -/
theorem not_nilpotent_of_centralising_complement {P F : Subgroup G} [IsCyclic P]
    (hcomp : Subgroup.IsComplement' P F)
    (hcentral : ∀ f : F, f ∈ centralizerIn P F)
    (hnonnil : ¬ Group.IsNilpotent G) :
    ¬ Group.IsNilpotent F := by
  intro hFnil
  apply hnonnil
  letI : CommGroup P := IsCyclic.commGroup (α := P)
  letI : Group.IsNilpotent F := hFnil
  exact Group.nilpotent_of_mulEquiv (mulEquivProdOfCentralisingComplement (G := G) hcomp hcentral)


lemma ker_conjNormal_comp_subtype_eq_centralizerIn {P F : Subgroup G} [P.Normal] :
    ((MulAut.conjNormal (G := G) (H := P)).comp F.subtype).ker = centralizerIn P F := by
  ext f
  constructor
  · intro hf
    rw [mem_centralizerIn]
    intro x
    have hx : (MulAut.conjNormal (G := G) (H := P) (f : G)) x = x := by
      have hf' : (MulAut.conjNormal (G := G) (H := P) (f : G)) = 1 := hf
      rw [hf']
      rfl
    have hxG : (f : G) * (x : G) * (f : G)⁻¹ = (x : G) := by
      have hv := congrArg Subtype.val hx
      simpa [MulAut.conjNormal_apply] using hv
    have hcomm : (f : G) * (x : G) = (x : G) * (f : G) := by
      calc
        (f : G) * (x : G) = ((f : G) * (x : G) * (f : G)⁻¹) * (f : G) := by group
        _ = (x : G) * (f : G) := by rw [hxG]
    exact hcomm.symm
  · intro hf
    change (MulAut.conjNormal (G := G) (H := P) (f : G)) = 1
    ext x
    have hcomm : (x : G) * (f : G) = (f : G) * (x : G) := (mem_centralizerIn.mp hf) x
    have hxG : (f : G) * (x : G) * (f : G)⁻¹ = (x : G) := by
      calc
        (f : G) * (x : G) * (f : G)⁻¹ = (x : G) * (f : G) * (f : G)⁻¹ := by rw [← hcomm]
        _ = (x : G) := by group
    simpa [MulAut.conjNormal_apply] using hxG

theorem exists_prime_dvd_index_centralizerIn_and_dvd_pred
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (ha : 0 < a) (hcard : Nat.card P = r ^ a)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hproper : centralizerIn P F ≠ ⊤) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ (centralizerIn P F).index ∧ ℓ ∣ r - 1 := by
  classical
  let Z : Subgroup F := centralizerIn P F
  let Φ : F →* MulAut P := (MulAut.conjNormal (G := G) (H := P)).comp F.subtype
  have hker : Φ.ker = Z := ker_conjNormal_comp_subtype_eq_centralizerIn
  have hindexrange : Z.index = Nat.card Φ.range := by
    rw [← hker]
    exact Subgroup.index_ker Φ
  have hrange_dvd_aut : Nat.card Φ.range ∣ Nat.card (MulAut P) :=
    Subgroup.card_subgroup_dvd_card Φ.range
  have hcardAut : Nat.card (MulAut P) = r ^ (a - 1) * (r - 1) := by
    rw [IsCyclic.card_mulAut P, hcard, Nat.totient_prime_pow hrprime ha]
  have hrange_dvd_prod : Nat.card Φ.range ∣ r ^ (a - 1) * (r - 1) := by
    rwa [hcardAut] at hrange_dvd_aut
  have hrange_coprime_r : (Nat.card Φ.range).Coprime r := by
    rw [Nat.coprime_comm, hrprime.coprime_iff_not_dvd]
    intro hrdvd
    haveI : Fact r.Prime := ⟨hrprime⟩
    obtain ⟨x, hxorder⟩ := exists_prime_orderOf_dvd_card' (G := Φ.range) r hrdvd
    obtain ⟨f, hf⟩ := x.2
    have hcopf : (orderOf (Φ f)).Coprime r :=
      conj_aut_coprime_order (P := P) (F := F) hrprime ha hcard hcop f
    have hxval : orderOf (x : MulAut P) = r := by
      rwa [Subgroup.orderOf_coe x]
    have hcopxval : (orderOf (x : MulAut P)).Coprime r := by
      rw [← hf]
      exact hcopf
    have hcopx : (orderOf x).Coprime r := by
      rw [← Subgroup.orderOf_coe x]
      exact hcopxval
    have hcoprr : r.Coprime r := by
      rwa [hxorder] at hcopx
    have hgcd : Nat.gcd r r = 1 := hcoprr
    have hr1 : r = 1 := by simpa using hgcd
    exact hrprime.one_lt.ne' hr1
  have hrange_dvd_pred : Nat.card Φ.range ∣ r - 1 :=
    (Nat.Coprime.pow_right (a - 1) hrange_coprime_r).dvd_of_dvd_mul_left hrange_dvd_prod
  have hindexne1 : Z.index ≠ 1 := by
    intro h1
    exact hproper ((Subgroup.index_eq_one).mp h1)
  let ℓ : ℕ := Z.index.minFac
  have hidxpos : 0 < Z.index := Subgroup.index_pos
  have hidxne0 : Z.index ≠ 0 := Nat.ne_of_gt hidxpos
  have hidxnot1 : Z.index ≠ 1 := hindexne1
  have hℓprime : ℓ.Prime := Nat.minFac_prime hidxnot1
  have hℓdvdidx : ℓ ∣ Z.index := Nat.minFac_dvd Z.index
  refine ⟨ℓ, hℓprime, hℓdvdidx, ?_⟩
  have hidxdvd : Z.index ∣ r - 1 := by
    rwa [hindexrange]
  exact hℓdvdidx.trans hidxdvd

end PsiQ2
