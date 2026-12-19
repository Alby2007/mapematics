import PsiQ2.General.Statements
import PsiQ2.General.CoprimeActions
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.Complement
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Semidirect-product element-order identities

First-principles proof of HLM Lemma 2.4 and the supporting zpower-pair and
fixed-point-free calculations.  The theorem-dependent assembly endpoint lives
in `PsiQ2.Parametric.Bounds`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

open scoped Pointwise

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- The multiplication homomorphism out of the commuting pair of cyclic
factors in case (iii). -/
def zpowerPairHom {a b : G} (hcomm : Commute a b) :
    Subgroup.zpowers a × Subgroup.zpowers b →* G where
  toFun x := (x.1 : G) * (x.2 : G)
  map_one' := by simp
  map_mul' := by
    intro x y
    have hxy : Commute (y.1 : G) (x.2 : G) :=
      commute_of_mem_zpowers_of_commute hcomm y.1.2 x.2.2
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    calc
      ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G))
          = (x.1 : G) * ((y.1 : G) * (x.2 : G)) * (y.2 : G) := by group
      _ = (x.1 : G) * ((x.2 : G) * (y.1 : G)) * (y.2 : G) := by rw [hxy.eq]
      _ = ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G)) := by group

/-- The internal direct product of the two cyclic factors in case (iii), as a
multiplicative equivalence onto their common supremum. -/
noncomputable def zpowerPairMulEquiv {a b : G} {P : Subgroup G}
    (hcomm : Commute a b)
    (hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = P)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    Subgroup.zpowers a × Subgroup.zpowers b ≃* P := by
  classical
  let A : Subgroup G := Subgroup.zpowers a
  let B : Subgroup G := Subgroup.zpowers b
  have hAP : A ≤ P := by
    rw [← hsup]
    exact le_sup_left
  have hBP : B ≤ P := by
    rw [← hsup]
    exact le_sup_right
  let m := zpowerPairHom hcomm
  have hrange : m.range ≤ P := by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    exact P.mul_mem (hAP x.1.2) (hBP x.2.2)
  let mh : Subgroup.zpowers a × Subgroup.zpowers b →* P := m.codRestrict P (fun x => hrange ⟨x, rfl⟩)
  have hinj : Function.Injective mh := by
    intro x y hxy
    have hxyG : (x.1 : G) * (x.2 : G) = (y.1 : G) * (y.2 : G) := by
      exact congrArg Subtype.val hxy
    exact Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hinter) hxyG
  have hsurj : Function.Surjective mh := by
    intro z
    have hAnormalizerB : A ≤ Subgroup.normalizer (B : Set G) := by
      intro x hx
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      intro w hw
      exact (commute_of_mem_zpowers_of_commute hcomm hx hw).symm
    have hset : (↑P : Set G) = (A : Set G) * (B : Set G) := by
      have h := Subgroup.coe_mul_of_left_le_normalizer_right A B hAnormalizerB
      rwa [hsup] at h
    have hzprod : (z : G) ∈ (A : Set G) * (B : Set G) := by
      rw [← hset]
      exact z.2
    obtain ⟨u, hu, v, hv, huv⟩ := hzprod
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩
    apply Subtype.ext
    exact huv
  exact MulEquiv.ofBijective mh ⟨hinj, hsurj⟩


/-- If two commuting elements generate trivially intersecting cyclic
subgroups, the order of their product is the lcm of their orders. -/
theorem orderOf_mul_eq_lcm_of_commute_zpowers_inf_bot {x y : G}
    (hcomm : Commute x y)
    (hinter : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥) :
    orderOf (x * y) = Nat.lcm (orderOf x) (orderOf y) := by
  let n : ℕ := orderOf (x * y)
  have hzpow : (x * y) ^ n = 1 := pow_orderOf_eq_one (x * y)
  have hsplit : x ^ n * y ^ n = 1 := by
    rwa [hcomm.mul_pow] at hzpow
  have hxeq : x ^ n = (y ^ n)⁻¹ := eq_inv_of_mul_eq_one_left hsplit
  have hxmem : x ^ n ∈ Subgroup.zpowers x :=
    Subgroup.pow_mem _ (Subgroup.mem_zpowers x) n
  have hymeminv : (y ^ n)⁻¹ ∈ Subgroup.zpowers y :=
    inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) n)
  have hboth : x ^ n ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y := by
    exact ⟨hxmem, by rwa [hxeq]⟩
  have hxpow1 : x ^ n = 1 := by
    rw [hinter] at hboth
    simpa using hboth
  have hypow1 : y ^ n = 1 := by
    rw [hxpow1, one_mul] at hsplit
    exact hsplit
  have hxdvd : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hxpow1
  have hydvd : orderOf y ∣ n := orderOf_dvd_of_pow_eq_one hypow1
  have hlcmn : Nat.lcm (orderOf x) (orderOf y) ∣ n := Nat.lcm_dvd hxdvd hydvd
  have hnlcm : n ∣ Nat.lcm (orderOf x) (orderOf y) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hcomm.mul_pow]
    have hxl : x ^ Nat.lcm (orderOf x) (orderOf y) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
    have hyl : y ^ Nat.lcm (orderOf x) (orderOf y) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
    rw [hxl, hyl, one_mul]
  change n = Nat.lcm (orderOf x) (orderOf y)
  exact Nat.dvd_antisymm hnlcm hlcmn


lemma prime_dvd_orderOf_of_mem_zpowers_prime_power_ne_one
    {r α : ℕ} (hrprime : r.Prime) {a : G} (hoa : orderOf a = r ^ (α - 1))
    {x : G} (hx : x ∈ Subgroup.zpowers a) (hx1 : x ≠ 1) :
    r ∣ orderOf x := by
  have hdvd : orderOf x ∣ r ^ (α - 1) := by
    have h := orderOf_dvd_of_mem_zpowers hx
    rwa [hoa] at h
  obtain ⟨t, _htle, hteq⟩ := (Nat.dvd_prime_pow hrprime).mp hdvd
  have htne : t ≠ 0 := by
    intro ht0
    have horder1 : orderOf x = 1 := by
      rw [hteq, ht0, pow_zero]
    exact hx1 ((orderOf_eq_one_iff).mp horder1)
  rw [hteq]
  exact dvd_pow_self r htne

/-- In the internal direct product of case (iii), multiplication by an
element of the order-`r` factor does not change the order attached to a
nonidentity element of the larger cyclic factor. -/
theorem orderOf_zpower_pair_eq_left_of_ne_one
    {r α : ℕ} (hrprime : r.Prime) {a b : G}
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥)
    (x : Subgroup.zpowers a) (z : Subgroup.zpowers b) (hx1 : x ≠ 1) :
    orderOf ((x : G) * (z : G)) = orderOf (x : G) := by
  have hcomm : Commute (x : G) (z : G) :=
    commute_of_mem_zpowers_of_commute hcommab x.2 z.2
  have hzxle : Subgroup.zpowers (x : G) ≤ Subgroup.zpowers a :=
    Subgroup.zpowers_le.mpr x.2
  have hzzle : Subgroup.zpowers (z : G) ≤ Subgroup.zpowers b :=
    Subgroup.zpowers_le.mpr z.2
  have hzinter : Subgroup.zpowers (x : G) ⊓ Subgroup.zpowers (z : G) = ⊥ := by
    apply le_bot_iff.mp
    exact (inf_le_inf hzxle hzzle).trans (le_of_eq hinter)
  have hlcm := orderOf_mul_eq_lcm_of_commute_zpowers_inf_bot hcomm hzinter
  have hx1G : (x : G) ≠ 1 := by
    intro hxg
    exact hx1 (Subtype.ext hxg)
  have hrdvdx : r ∣ orderOf (x : G) :=
    prime_dvd_orderOf_of_mem_zpowers_prime_power_ne_one hrprime hoa x.2 hx1G
  have hzdvdr : orderOf (z : G) ∣ r := by
    have h := orderOf_dvd_of_mem_zpowers z.2
    rwa [hob] at h
  have hzdvdx : orderOf (z : G) ∣ orderOf (x : G) := hzdvdr.trans hrdvdx
  rw [hlcm]
  exact Nat.lcm_eq_left hzdvdx


/-- The sum of element orders in the internal direct product
`⟨a⟩ × ⟨b⟩`, expressed in the form used in HLM's proof of Lemma 2.4. -/
theorem psi_zpower_pair_eq
    {r α : ℕ} (hrprime : r.Prime) {a b : G} {P : Subgroup G}
    (hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = P)
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    psi P = psi (Subgroup.zpowers b) + r * (psi (Subgroup.zpowers a) - 1) := by
  classical
  let A : Subgroup G := Subgroup.zpowers a
  let B : Subgroup G := Subgroup.zpowers b
  let e : A × B ≃* P := zpowerPairMulEquiv hcommab hsup hinter
  have hPambient : psi P = ∑ x : P, orderOf (x : G) := by
    dsimp [psi]
    refine Finset.sum_congr rfl ?_
    intro x _hx
    exact (Subgroup.orderOf_coe x).symm
  have hreindex :
      (∑ x : P, orderOf (x : G)) =
        ∑ xz : A × B, orderOf (((e xz : P) : G)) := by
    exact (Equiv.sum_comp e.toEquiv (fun x : P => orderOf (x : G))).symm
  have happ : ∀ x : A, ∀ z : B,
      (((e (x, z) : P) : G)) = (x : G) * (z : G) := by
    intro x z
    rfl
  have hpairtotal :
      (∑ xz : A × B, orderOf (((e xz : P) : G))) =
        ∑ x : A, ∑ z : B, orderOf ((x : G) * (z : G)) := by
    calc
      (∑ xz : A × B, orderOf (((e xz : P) : G)))
          = ∑ xz : A × B, orderOf ((xz.1 : G) * (xz.2 : G)) := by
            refine Finset.sum_congr rfl ?_
            intro xz _hxz
            rcases xz with ⟨x, z⟩
            rw [happ x z]
      _ = ∑ x : A, ∑ z : B, orderOf ((x : G) * (z : G)) := by
            exact Fintype.sum_prod_type _
  let inner : A → ℕ := fun x => ∑ z : B, orderOf ((x : G) * (z : G))
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset A) inner (Finset.mem_univ 1)
  have hinner_one : inner 1 = psi B := by
    dsimp [inner, psi]
    calc
      (∑ z : B, orderOf (((1 : A) : G) * (z : G))) =
          ∑ z : B, orderOf (z : G) := by
            refine Finset.sum_congr rfl ?_
            intro z _hz
            rw [Subgroup.coe_one, one_mul]
      _ = ∑ z : B, orderOf z := by
            refine Finset.sum_congr rfl ?_
            intro z _hz
            exact Subgroup.orderOf_coe z
  have hcardB : Fintype.card B = r := by
    dsimp [B]
    rw [Fintype.card_zpowers, hob]
  have hinner_ne {x : A} (hx : x ≠ 1) : inner x = r * orderOf (x : G) := by
    dsimp [inner]
    calc
      (∑ z : B, orderOf ((x : G) * (z : G))) =
          ∑ z : B, orderOf (x : G) := by
            refine Finset.sum_congr rfl ?_
            intro z _hz
            exact orderOf_zpower_pair_eq_left_of_ne_one hrprime hoa hob hcommab hinter x z hx
      _ = Fintype.card B * orderOf (x : G) := by
            simp [Finset.sum_const, Finset.card_univ]
      _ = r * orderOf (x : G) := by rw [hcardB]
  have herase_inner :
      (∑ x ∈ (Finset.univ : Finset A).erase 1, inner x) =
        r * (∑ x ∈ (Finset.univ : Finset A).erase 1, orderOf (x : G)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hxne : x ≠ 1 := (Finset.mem_erase.mp hx).1
    exact hinner_ne hxne
  have hAambient : (∑ x : A, orderOf (x : G)) = psi A := by
    dsimp [psi]
    refine Finset.sum_congr rfl ?_
    intro x _hx
    exact Subgroup.orderOf_coe x
  have hAsplit := Finset.add_sum_erase (Finset.univ : Finset A)
    (fun x => orderOf (x : G)) (Finset.mem_univ 1)
  have honeorder : orderOf (((1 : A) : G)) = 1 := by
    rw [Subgroup.coe_one]
    exact orderOf_one
  have herase_order :
      (∑ x ∈ (Finset.univ : Finset A).erase 1, orderOf (x : G)) = psi A - 1 := by
    rw [honeorder] at hAsplit
    rw [hAambient] at hAsplit
    omega
  have htotal : (∑ x : A, inner x) = psi B + r * (psi A - 1) := by
    have hs := hsplit
    rw [hinner_one, herase_inner, herase_order] at hs
    omega
  calc
    psi P = ∑ x : A, inner x := by
      rw [hPambient, hreindex, hpairtotal]
    _ = psi B + r * (psi A - 1) := htotal


lemma psi_pos (K : Type*) [Group K] [Fintype K] : 0 < psi K := by
  dsimp [psi]
  exact Finset.sum_pos (fun x _hx => orderOf_pos x) Finset.univ_nonempty

lemma psi_pair_arithmetic (r X : ℕ) (hr : 0 < r) (hX : 0 < X) :
    r^2 - r + 1 + r * (X - 1) = (r - 1)^2 + r * X := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hX)
  have hsq : (q + 1)^2 - (q + 1) = q^2 + q := by
    ring_nf
    omega
  rw [hsq]
  simp
  nlinarith

lemma psiC_prime_eq {r : ℕ} (hr : r.Prime) :
    psiC r = r ^ 2 - r + 1 := by
  have h := psiC_prime_pow hr 1
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
  have hsq : (q + 1)^2 - (q + 1) + 1 = q^2 + q + 1 := by
    ring_nf
    omega
  have hmul : (q + 1 + 1) * ((q + 1)^2 - (q + 1) + 1) = (q + 1)^3 + 1 := by
    rw [hsq]
    ring
  apply Nat.mul_left_cancel (show 0 < q + 1 + 1 by omega)
  calc
    (q + 1 + 1) * psiC (q + 1) = (q + 1)^3 + 1 := by
      simpa using h
    _ = (q + 1 + 1) * ((q + 1)^2 - (q + 1) + 1) := hmul.symm

/-- HLM's displayed form of the cyclic-factor sum:
`ψ(⟨a⟩ × ⟨b⟩) = (r-1)^2 + r ψ(⟨a⟩)`. -/
theorem psi_zpower_pair_eq_hlm
    {r α : ℕ} (hrprime : r.Prime) {a b : G} {P : Subgroup G}
    (hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = P)
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    psi P = (r - 1)^2 + r * psi (Subgroup.zpowers a) := by
  let A : Subgroup G := Subgroup.zpowers a
  let B : Subgroup G := Subgroup.zpowers b
  have hbase := psi_zpower_pair_eq hrprime hsup hoa hob hcommab hinter
  have hcardB : Fintype.card B = r := by
    dsimp [B]
    rw [Fintype.card_zpowers, hob]
  have hpsiB : psi B = r^2 - r + 1 := by
    have hcyc : psi B = psiC (Fintype.card B) := psi_of_cyclic B
    rw [hcardB, psiC_prime_eq hrprime] at hcyc
    exact hcyc
  have hrpos : 0 < r := hrprime.pos
  rw [hpsiB] at hbase
  calc
    psi P = r^2 - r + 1 + r * (psi A - 1) := hbase
    _ = (r - 1)^2 + r * psi A :=
      psi_pair_arithmetic r (psi A) hrprime.pos (psi_pos A)


/-- The order-sum of a proper subgroup is strictly smaller, since element
orders are positive and at least one element is missing. -/
theorem psi_lt_of_subgroup_ne_top {K : Type u} [Group K] [Fintype K]
    {Z : Subgroup K} (hproper : Z ≠ ⊤) :
    psi Z < psi K := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : K, f ∉ Z := by
    by_contra hnone
    apply hproper
    rw [Subgroup.eq_top_iff']
    intro x
    by_contra hx
    exact hnone ⟨x, hx⟩
  let s : Finset K := (Finset.univ : Finset Z).image fun z : Z => (z : K)
  have hlt_image : (∑ x ∈ s, orderOf x) < ∑ x : K, orderOf x := by
    refine Finset.sum_lt_sum_of_subset (Finset.subset_univ s) (Finset.mem_univ f) ?_ (orderOf_pos f) ?_
    · intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨z, _hz, hzf⟩ := hmem
      have hzin : f ∈ Z := by
        rw [← hzf]
        exact z.2
      exact hf hzin
    · intro j _hj _hjs
      exact (orderOf_pos j).le
  have himage : (∑ x ∈ s, orderOf x) = psi Z := by
    dsimp [s, psi]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl ?_
      intro z _hz
      exact Subgroup.orderOf_coe z
    · intro x _hx y _hy hxy
      exact Subtype.ext hxy
  rwa [himage] at hlt_image


/-- Conjugation by an element of the normalizer of a subgroup, viewed as an
automorphism of that subgroup.  This is the normalizer-level analogue of
`MulAut.conjNormal`; it does not require the subgroup to be normal in the
whole ambient group. -/
def conjNormalizerHom (B : Subgroup G) :
    Subgroup.normalizer (B : Set G) →* MulAut B where
  toFun n :=
    { toFun := fun x =>
        ⟨(n : G) * (x : G) * (n : G)⁻¹,
          ((Subgroup.mem_normalizer_iff.mp n.2) (x : G)).mp x.2⟩
      invFun := fun x =>
        ⟨(n : G)⁻¹ * (x : G) * ((n : G)⁻¹)⁻¹,
          ((Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ n.2)) (x : G)).mp x.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        group
      right_inv := by
        intro x
        apply Subtype.ext
        group
      map_mul' := by
        intro x y
        apply Subtype.ext
        simp only [Subgroup.coe_mul]
        group }
  map_one' := by
    ext x : 2
    simp
  map_mul' := by
    intro m n
    ext x : 2
    rw [MulAut.mul_apply]
    change (m : G) * (n : G) * (x : G) * ((m : G) * (n : G))⁻¹ =
      (m : G) * ((n : G) * (x : G) * (n : G)⁻¹) * (m : G)⁻¹
    group

@[simp]
lemma conjNormalizerHom_apply (B : Subgroup G)
    (n : Subgroup.normalizer (B : Set G)) (x : B) :
    ((conjNormalizerHom B n x : B) : G) = (n : G) * (x : G) * (n : G)⁻¹ :=
  rfl


lemma zpowers_pow_eq_self_of_order_eq {x : G} (k : ℕ)
    (horder : orderOf (x ^ k) = orderOf x) :
    Subgroup.zpowers (x ^ k) = Subgroup.zpowers x := by
  have hle : Subgroup.zpowers (x ^ k) ≤ Subgroup.zpowers x :=
    Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) k)
  apply Subgroup.eq_of_le_of_card_ge hle
  rw [Nat.card_zpowers, Nat.card_zpowers, horder]

lemma mem_normalizer_zpowers_of_conj_pow {x y : G} (k : ℕ)
    (hconj : y * x * y⁻¹ = x ^ k) :
    y ∈ Subgroup.normalizer ((Subgroup.zpowers x : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hsemi : SemiconjBy y x (x ^ k) := by
    change y * x = x ^ k * y
    calc
      y * x = (y * x * y⁻¹) * y := by group
      _ = x ^ k * y := by rw [hconj]
  have horder : orderOf (x ^ k) = orderOf x :=
    (SemiconjBy.orderOf_eq y hsemi).symm
  calc
    (Subgroup.zpowers x).map (MulAut.conj y)
        = Subgroup.zpowers ((MulAut.conj y) x) := MonoidHom.map_zpowers _ _
    _ = Subgroup.zpowers (x ^ k) := by
          change Subgroup.zpowers (y * x * y⁻¹) = Subgroup.zpowers (x ^ k)
          rw [hconj]
    _ = Subgroup.zpowers x := zpowers_pow_eq_self_of_order_eq k horder

lemma zpowers_subset_normalizer_of_conj_pow {x y : G} (k : ℕ)
    (hconj : y * x * y⁻¹ = x ^ k) :
    Subgroup.zpowers y ≤
      Subgroup.normalizer ((Subgroup.zpowers x : Subgroup G) : Set G) := by
  rw [Subgroup.zpowers_le]
  exact mem_normalizer_zpowers_of_conj_pow k hconj


/-- The conjugation action of the cyclic complement on the order-`r` factor.
No normality of that factor in the whole group is needed: the complement lies
in its normalizer because the generator does. -/
def zpowerConjAction {b y : G} {F : Subgroup G} (k : ℕ)
    (hF : Subgroup.zpowers y = F)
    (hyb : y * b * y⁻¹ = b ^ k) :
    F →* MulAut (Subgroup.zpowers b) := by
  let B : Subgroup G := Subgroup.zpowers b
  let N : Subgroup G := Subgroup.normalizer (B : Set G)
  have hzle : Subgroup.zpowers y ≤ N :=
    zpowers_subset_normalizer_of_conj_pow k hyb
  have hFle : F ≤ N := by
    rw [← hF]
    exact hzle
  exact (conjNormalizerHom B).comp (Subgroup.inclusion hFle)

@[simp]
lemma zpowerConjAction_apply {b y : G} {F : Subgroup G} (k : ℕ)
    (hF : Subgroup.zpowers y = F)
    (hyb : y * b * y⁻¹ = b ^ k)
    (f : F) (x : Subgroup.zpowers b) :
    ((zpowerConjAction k hF hyb f x : Subgroup.zpowers b) : G) =
      (f : G) * (x : G) * (f : G)⁻¹ := by
  rfl

lemma zpowerConjAction_coprime_order {b y : G} {F : Subgroup G} {r : ℕ} (k : ℕ)
    (hF : Subgroup.zpowers y = F)
    (hyb : y * b * y⁻¹ = b ^ k)
    (hcop : r.Coprime (Nat.card F)) (f : F) :
    (orderOf (zpowerConjAction k hF hyb f)).Coprime r := by
  have horddvdF : orderOf (zpowerConjAction k hF hyb f) ∣ Nat.card F := by
    have h1 := orderOf_map_dvd (zpowerConjAction k hF hyb) f
    exact h1.trans (orderOf_dvd_natCard f)
  exact (Nat.Coprime.coprime_dvd_right horddvdF hcop).symm

lemma zpowerConjAction_fixedPointFree_of_not_centralizing
    {b y : G} {F : Subgroup G} {r : ℕ} (hrprime : r.Prime) (k : ℕ)
    (hF : Subgroup.zpowers y = F)
    (hyb : y * b * y⁻¹ = b ^ k)
    (hcardB : Nat.card (Subgroup.zpowers b) = r)
    (hcop : r.Coprime (Nat.card F))
    {f : F} (hf : f ∉ centralizerIn (Subgroup.zpowers b) F) :
    MonoidHom.FixedPointFree ⇑(zpowerConjAction k hF hyb f) := by
  let B : Subgroup G := Subgroup.zpowers b
  letI : CommGroup B := IsCyclic.commGroup (α := B)
  let φ : MulAut B := zpowerConjAction k hF hyb f
  have hcopφ : (orderOf φ).Coprime r := by
    dsimp [φ]
    exact zpowerConjAction_coprime_order k hF hyb hcop f
  have hcardpow : Nat.card B = r ^ 1 := by
    rw [pow_one]
    exact hcardB
  have hdich := mulAut_trivial_or_fixedPointFree (K := B) hrprime hcardpow φ hcopφ
  cases hdich with
  | inr hfp => exact hfp
  | inl hφ =>
      exfalso
      apply hf
      rw [mem_centralizerIn]
      intro x
      have hx : zpowerConjAction k hF hyb f x = x := by
        have hx0 := congrArg (fun ψ : MulAut B => ψ x) hφ
        dsimp [φ] at hx0
        simpa using hx0
      have hxG : (f : G) * (x : G) * (f : G)⁻¹ = (x : G) := by
        have hv := congrArg Subtype.val hx
        change ((zpowerConjAction k hF hyb f x : Subgroup.zpowers b) : G) = (x : G) at hv
        simpa [zpowerConjAction_apply] using hv
      calc
        (x : G) * (f : G) = ((f : G) * (x : G) * (f : G)⁻¹) * (f : G) := by
          rw [hxG]
        _ = (f : G) * (x : G) := by group

/-- Fixed-point-free conjugation makes every element of the corresponding
coset conjugate to the coset representative.  Unlike the ambient-normal
version in `Semidirect.lean`, this form is parameterized by any conjugation
action satisfying the displayed pointwise formula. -/
theorem isConj_mul_of_fixedPointFree_of_action {B F : Subgroup G}
    (action : F →* MulAut B)
    (hact : ∀ f : F, ∀ x : B,
      ((action f x : B) : G) = (f : G) * (x : G) * (f : G)⁻¹)
    (f : F) (hfp : MonoidHom.FixedPointFree ⇑(action f)) (x : B) :
    IsConj ((x : G) * (f : G)) (f : G) := by
  let φ : MulAut B := action f
  have hsurj : Function.Surjective (MonoidHom.commutatorMap ⇑φ) :=
    hfp.commutatorMap_surjective
  obtain ⟨z, hz⟩ := hsurj x
  rw [isConj_iff]
  use (z : G)⁻¹
  have hz' : MonoidHom.commutatorMap ⇑φ z = x := hz
  dsimp [MonoidHom.commutatorMap] at hz'
  have hzG : (x : G) = (z : G) * ((φ z : B) : G)⁻¹ := by
    have hzcoe : ((z / φ z : B) : G) = (x : G) := congrArg Subtype.val hz'
    simpa [div_eq_mul_inv] using hzcoe.symm
  have hφzG : ((φ z : B) : G) = (f : G) * (z : G) * (f : G)⁻¹ := by
    dsimp [φ]
    exact hact f z
  rw [hzG, hφzG]
  simp
  group

theorem orderOf_mul_eq_orderOf_of_fixedPointFree_of_action {B F : Subgroup G}
    (action : F →* MulAut B)
    (hact : ∀ f : F, ∀ x : B,
      ((action f x : B) : G) = (f : G) * (x : G) * (f : G)⁻¹)
    (f : F) (hfp : MonoidHom.FixedPointFree ⇑(action f)) (x : B) :
    orderOf ((x : G) * (f : G)) = orderOf (f : G) := by
  have hc := isConj_mul_of_fixedPointFree_of_action action hact f hfp x
  rw [isConj_iff] at hc
  obtain ⟨c, hc⟩ := hc
  have hs : SemiconjBy c ((x : G) * (f : G)) (f : G) := by
    change c * ((x : G) * (f : G)) = (f : G) * c
    calc
      c * ((x : G) * (f : G)) = (c * ((x : G) * (f : G)) * c⁻¹) * c := by
        group
      _ = (f : G) * c := by rw [hc]
  exact SemiconjBy.orderOf_eq c hs


lemma commute_zpowers_of_conj_fixed {a y x f : G}
    (hya : y * a * y⁻¹ = a)
    (hx : x ∈ Subgroup.zpowers a) (hf : f ∈ Subgroup.zpowers y) :
    Commute x f := by
  have hya' : y * a = a * y := by
    calc
      y * a = (y * a * y⁻¹) * y := by group
      _ = a * y := by rw [hya]
  have hcomm_ay : Commute a y := hya'.symm
  exact commute_of_mem_zpowers_of_commute hcomm_ay hx hf

lemma coprime_orderOf_zpower_prime_power {a y x f : G} {r α : ℕ}
    (hoa : orderOf a = r ^ (α - 1))
    (hx : x ∈ Subgroup.zpowers a) (hf : f ∈ Subgroup.zpowers y)
    (hcop : (orderOf y).Coprime r) :
    (orderOf x).Coprime (orderOf f) := by
  have hdvdx : orderOf x ∣ r ^ (α - 1) := by
    have h := orderOf_dvd_of_mem_zpowers hx
    rwa [hoa] at h
  have hfdivy : orderOf f ∣ orderOf y := orderOf_dvd_of_mem_zpowers hf
  have hfcopr : (orderOf f).Coprime r :=
    Nat.Coprime.coprime_dvd_left hfdivy hcop
  have hrpowcop : (r ^ (α - 1)).Coprime (orderOf f) :=
    Nat.Coprime.pow_left _ hfcopr.symm
  exact Nat.Coprime.coprime_dvd_left hdvdx hrpowcop

lemma commute_zpowerA_zpowerF {a y : G} {F : Subgroup G}
    (hF : Subgroup.zpowers y = F)
    (hya : y * a * y⁻¹ = a)
    (x : Subgroup.zpowers a) (f : F) :
    Commute (x : G) (f : G) := by
  have hfmem : (f : G) ∈ Subgroup.zpowers y := by
    rw [hF]
    exact f.2
  exact commute_zpowers_of_conj_fixed hya x.2 hfmem

lemma coprime_orderOf_zpowerA_zpowerF {a y : G} {F : Subgroup G} {r α : ℕ}
    (hF : Subgroup.zpowers y = F)
    (hoa : orderOf a = r ^ (α - 1))
    (hcop : (orderOf y).Coprime r)
    (x : Subgroup.zpowers a) (f : F) :
    (orderOf (x : G)).Coprime (orderOf (f : G)) := by
  have hfmem : (f : G) ∈ Subgroup.zpowers y := by
    rw [hF]
    exact f.2
  exact coprime_orderOf_zpower_prime_power hoa x.2 hfmem hcop


lemma lcm_orderOf_zpower_pair_eq_left_of_ne_one
    {r α : ℕ} (hrprime : r.Prime) {a b : G}
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥)
    (x : Subgroup.zpowers a) (z : Subgroup.zpowers b) (hx1 : x ≠ 1) :
    Nat.lcm (orderOf (x : G)) (orderOf (z : G)) = orderOf (x : G) := by
  have hx1G : (x : G) ≠ 1 := by
    intro hxg
    exact hx1 (Subtype.ext hxg)
  have hrdvdx : r ∣ orderOf (x : G) :=
    prime_dvd_orderOf_of_mem_zpowers_prime_power_ne_one hrprime hoa x.2 hx1G
  have hzdvdr : orderOf (z : G) ∣ r := by
    have h := orderOf_dvd_of_mem_zpowers z.2
    rwa [hob] at h
  exact Nat.lcm_eq_left (hzdvdr.trans hrdvdx)

lemma orderOf_mem_zpowers_prime_ne_one {b : G} {r : ℕ}
    (hrprime : r.Prime) (hob : orderOf b = r)
    {z : Subgroup.zpowers b} (hz1 : z ≠ 1) :
    orderOf (z : G) = r := by
  have hzdvdr : orderOf (z : G) ∣ r := by
    have h := orderOf_dvd_of_mem_zpowers z.2
    rwa [hob] at h
  have hz1G : (z : G) ≠ 1 := by
    intro hzg
    exact hz1 (Subtype.ext hzg)
  rcases (Nat.dvd_prime hrprime).mp hzdvdr with h1 | hr
  · exact False.elim (hz1G ((orderOf_eq_one_iff).mp h1))
  · exact hr

lemma lcm_pair_sum_arithmetic (r X : ℕ) (hr : 0 < r) (hX : 0 < X) :
    X + (r - 1) * (r + (X - 1)) = r * X + (r - 1)^2 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hX)
  simp
  ring

/-- Sum of the lcm of the two independent cyclic orders.  This is the
`r`-primary factor in the case-(iii) order calculation. -/
theorem sum_lcm_zpower_pair_eq
    {r α : ℕ} (hrprime : r.Prime) {a b : G}
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    (∑ x : Subgroup.zpowers a, ∑ z : Subgroup.zpowers b,
      Nat.lcm (orderOf (x : G)) (orderOf (z : G))) =
      r * psi (Subgroup.zpowers a) + (r - 1)^2 := by
  classical
  let A : Subgroup G := Subgroup.zpowers a
  let B : Subgroup G := Subgroup.zpowers b
  let fpair : B → A → ℕ := fun z x =>
    Nat.lcm (orderOf (x : G)) (orderOf (z : G))
  have hcommute_sum :
      (∑ x : A, ∑ z : B, Nat.lcm (orderOf (x : G)) (orderOf (z : G))) =
        ∑ z : B, ∑ x : A, fpair z x := by
    rw [Finset.sum_comm]
  have hsplitz := Finset.add_sum_erase (Finset.univ : Finset B)
    (fun z => ∑ x : A, fpair z x) (Finset.mem_univ 1)
  have hin_one : (∑ x : A, fpair 1 x) = psi A := by
    dsimp [fpair, psi]
    calc
      (∑ x : A, Nat.lcm (orderOf (x : G)) (orderOf (((1 : B) : G)))) =
          ∑ x : A, orderOf (x : G) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [Subgroup.coe_one, orderOf_one, Nat.lcm_one_right]
      _ = ∑ x : A, orderOf x := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            exact Subgroup.orderOf_coe x
  have hcardB : Fintype.card B = r := by
    dsimp [B]
    rw [Fintype.card_zpowers, hob]
  have hAambient : (∑ x : A, orderOf (x : G)) = psi A := by
    dsimp [psi]
    refine Finset.sum_congr rfl ?_
    intro x _hx
    exact Subgroup.orderOf_coe x
  have hAsplit := Finset.add_sum_erase (Finset.univ : Finset A)
    (fun x => orderOf (x : G)) (Finset.mem_univ 1)
  have honeorder : orderOf (((1 : A) : G)) = 1 := by
    rw [Subgroup.coe_one]
    exact orderOf_one
  have herase_order :
      (∑ x ∈ (Finset.univ : Finset A).erase 1, orderOf (x : G)) = psi A - 1 := by
    rw [honeorder] at hAsplit
    rw [hAambient] at hAsplit
    omega
  have hin_ne {z : B} (hz : z ≠ 1) :
      (∑ x : A, fpair z x) = r + (psi A - 1) := by
    have hzorder : orderOf (z : G) = r :=
      orderOf_mem_zpowers_prime_ne_one hrprime hob hz
    have hsplitx := Finset.add_sum_erase (Finset.univ : Finset A)
      (fun x => fpair z x) (Finset.mem_univ 1)
    have hone : fpair z 1 = r := by
      dsimp [fpair]
      rw [orderOf_one, hzorder, Nat.lcm_one_left]
    have hrest :
        (∑ x ∈ (Finset.univ : Finset A).erase 1, fpair z x) = psi A - 1 := by
      calc
        (∑ x ∈ (Finset.univ : Finset A).erase 1, fpair z x)
            = ∑ x ∈ (Finset.univ : Finset A).erase 1, orderOf (x : G) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              have hxne : x ≠ 1 := (Finset.mem_erase.mp hx).1
              dsimp [fpair]
              exact lcm_orderOf_zpower_pair_eq_left_of_ne_one
                hrprime hoa hob hinter x z hxne
        _ = psi A - 1 := herase_order
    rw [hone, hrest] at hsplitx
    omega
  have hrestz :
      (∑ z ∈ (Finset.univ : Finset B).erase 1, ∑ x : A, fpair z x) =
        (r - 1) * (r + (psi A - 1)) := by
    calc
      (∑ z ∈ (Finset.univ : Finset B).erase 1, ∑ x : A, fpair z x)
          = ∑ z ∈ (Finset.univ : Finset B).erase 1, (r + (psi A - 1)) := by
            refine Finset.sum_congr rfl ?_
            intro z hz
            have hzne : z ≠ 1 := (Finset.mem_erase.mp hz).1
            exact hin_ne hzne
      _ = ((Finset.univ : Finset B).erase 1).card * (r + (psi A - 1)) := by
            simp [Finset.sum_const]
      _ = (r - 1) * (r + (psi A - 1)) := by
            have hcarderase : ((Finset.univ : Finset B).erase 1).card = r - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : B)), Finset.card_univ, hcardB]
            rw [hcarderase]
  have hrpos : 0 < r := hrprime.pos
  have hpsiApos : 0 < psi A := psi_pos A
  rw [hcommute_sum]
  have hs := hsplitz
  rw [hin_one, hrestz] at hs
  have harith := lcm_pair_sum_arithmetic r (psi A) hrpos hpsiApos
  rw [← harith]
  exact hs.symm


/-- Triple decomposition of the element-order sum in case (iii): first use
the complement decomposition `G = PF`, then the direct-product decomposition
`P = ⟨a⟩⟨b⟩`. -/
theorem psi_eq_sum_zpower_triple {a b : G} {P F : Subgroup G}
    (hcomp : Subgroup.IsComplement' P F)
    (hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = P)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    psi G = ∑ x : Subgroup.zpowers a, ∑ z : Subgroup.zpowers b, ∑ f : F,
      orderOf (((x : G) * (z : G)) * (f : G)) := by
  let A : Subgroup G := Subgroup.zpowers a
  let B : Subgroup G := Subgroup.zpowers b
  let e : A × B ≃* P := zpowerPairMulEquiv hcommab hsup hinter
  have h0 := psi_eq_sum_prod_of_isComplement (P := P) (F := F) hcomp
  rw [h0]
  calc
    (∑ x : P, ∑ f : F, orderOf ((x : G) * (f : G)))
        = ∑ xz : A × B, ∑ f : F,
            orderOf (((e xz : P) : G) * (f : G)) := by
          exact (Equiv.sum_comp e.toEquiv
            (fun x : P => ∑ f : F, orderOf ((x : G) * (f : G)))).symm
    _ = ∑ xz : A × B, ∑ f : F,
            orderOf (((xz.1 : G) * (xz.2 : G)) * (f : G)) := by
          refine Finset.sum_congr rfl ?_
          intro xz _hxz
          rcases xz with ⟨x, z⟩
          rfl
    _ = ∑ x : A, ∑ z : B, ∑ f : F,
            orderOf (((x : G) * (z : G)) * (f : G)) := by
          exact Fintype.sum_prod_type _


/-- The contribution of one noncentralizing complement element to the triple
sum.  Fixed-point-freeness on `⟨b⟩` makes the `(b,f)` part have the coprime
order of `f`; centrality of `⟨a⟩` then multiplies by the order of the
`a`-component. -/
theorem sum_zpower_triple_cosets_noncentral
    {r α k : ℕ} (hrprime : r.Prime) {a b y : G} {F : Subgroup G}
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hF : Subgroup.zpowers y = F)
    (hya : y * a * y⁻¹ = a)
    (hyb : y * b * y⁻¹ = b ^ k)
    (hcop : (orderOf y).Coprime r)
    (hcopBF : r.Coprime (Nat.card F))
    {f : F} (hf : f ∉ centralizerIn (Subgroup.zpowers b) F) :
    (∑ x : Subgroup.zpowers a, ∑ z : Subgroup.zpowers b,
      orderOf (((x : G) * (z : G)) * (f : G))) =
      r * psi (Subgroup.zpowers a) * orderOf (f : G) := by
  let A : Subgroup G := Subgroup.zpowers a
  let B : Subgroup G := Subgroup.zpowers b
  let action : F →* MulAut B := zpowerConjAction k hF hyb
  have hact : ∀ g : F, ∀ z : B,
      ((action g z : B) : G) = (g : G) * (z : G) * (g : G)⁻¹ := by
    intro g z
    rfl
  have hcardBnat : Nat.card B = r := by
    dsimp [B]
    rw [Nat.card_zpowers, hob]
  have hfp : MonoidHom.FixedPointFree ⇑(action f) :=
    zpowerConjAction_fixedPointFree_of_not_centralizing hrprime k hF hyb
      hcardBnat hcopBF hf
  have hterm : ∀ x : A, ∀ z : B,
      orderOf (((x : G) * (z : G)) * (f : G)) =
        orderOf (x : G) * orderOf (f : G) := by
    intro x z
    have hxz : Commute (x : G) (z : G) :=
      commute_of_mem_zpowers_of_commute hcommab x.2 z.2
    have hxf : Commute (x : G) (f : G) :=
      commute_zpowerA_zpowerF hF hya x f
    have hxzf : Commute (x : G) ((z : G) * (f : G)) := hxz.mul_right hxf
    have hcopxf : (orderOf (x : G)).Coprime (orderOf (f : G)) :=
      coprime_orderOf_zpowerA_zpowerF hF hoa hcop x f
    have hzf : orderOf ((z : G) * (f : G)) = orderOf (f : G) :=
      orderOf_mul_eq_orderOf_of_fixedPointFree_of_action action hact f hfp z
    have hcopxzf : (orderOf (x : G)).Coprime (orderOf ((z : G) * (f : G))) := by
      rw [hzf]
      exact hcopxf
    calc
      orderOf (((x : G) * (z : G)) * (f : G))
          = orderOf ((x : G) * ((z : G) * (f : G))) := by rw [mul_assoc]
      _ = orderOf (x : G) * orderOf ((z : G) * (f : G)) :=
            hxzf.orderOf_mul_eq_mul_orderOf_of_coprime hcopxzf
      _ = orderOf (x : G) * orderOf (f : G) := by rw [hzf]
  have hcardB : Fintype.card B = r := by
    dsimp [B]
    rw [Fintype.card_zpowers, hob]
  have hAambient : (∑ x : A, orderOf (x : G)) = psi A := by
    dsimp [psi]
    refine Finset.sum_congr rfl ?_
    intro x _hx
    exact Subgroup.orderOf_coe x
  have hbase : (∑ x : A, ∑ z : B, orderOf (x : G)) = r * psi A := by
    calc
      (∑ x : A, ∑ z : B, orderOf (x : G)) =
          ∑ x : A, Fintype.card B * orderOf (x : G) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        simp [Finset.sum_const, Finset.card_univ]
      _ = r * ∑ x : A, orderOf (x : G) := by
        rw [hcardB, Finset.mul_sum]
      _ = r * psi A := by rw [hAambient]
  calc
    (∑ x : A, ∑ z : B, orderOf (((x : G) * (z : G)) * (f : G)))
        = ∑ x : A, ∑ z : B, orderOf (x : G) * orderOf (f : G) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          refine Finset.sum_congr rfl ?_
          intro z _hz
          exact hterm x z
    _ = (∑ x : A, ∑ z : B, orderOf (x : G)) * orderOf (f : G) := by
          calc
            (∑ x : A, ∑ z : B, orderOf (x : G) * orderOf (f : G))
                = ∑ x : A, (∑ z : B, orderOf (x : G)) * orderOf (f : G) := by
                  refine Finset.sum_congr rfl ?_
                  intro x _hx
                  exact (Finset.sum_mul Finset.univ (fun z : B => orderOf (x : G))
                    (orderOf (f : G))).symm
            _ = (∑ x : A, ∑ z : B, orderOf (x : G)) * orderOf (f : G) := by
                  exact (Finset.sum_mul Finset.univ
                    (fun x : A => ∑ z : B, orderOf (x : G)) (orderOf (f : G))).symm
    _ = r * psi A * orderOf (f : G) := by rw [hbase]


/-- The contribution of one complement element centralizing `⟨b⟩`.  Since
`⟨a⟩` is central in the whole case-(iii) group, the order separates into the
coprime `f`-part and the `r`-primary lcm part. -/
theorem sum_zpower_triple_cosets_central
    {r α : ℕ} (hrprime : r.Prime) {a b y : G} {F : Subgroup G}
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥)
    (hF : Subgroup.zpowers y = F)
    (hya : y * a * y⁻¹ = a)
    (hcop : (orderOf y).Coprime r)
    {f : F} (hf : f ∈ centralizerIn (Subgroup.zpowers b) F) :
    (∑ x : Subgroup.zpowers a, ∑ z : Subgroup.zpowers b,
      orderOf (((x : G) * (z : G)) * (f : G))) =
      (r * psi (Subgroup.zpowers a) + (r - 1)^2) * orderOf (f : G) := by
  let A : Subgroup G := Subgroup.zpowers a
  let B : Subgroup G := Subgroup.zpowers b
  have hterm : ∀ x : A, ∀ z : B,
      orderOf (((x : G) * (z : G)) * (f : G)) =
        Nat.lcm (orderOf (x : G)) (orderOf (z : G)) * orderOf (f : G) := by
    intro x z
    have hxz : Commute (x : G) (z : G) :=
      commute_of_mem_zpowers_of_commute hcommab x.2 z.2
    have horderxz : orderOf ((x : G) * (z : G)) =
        Nat.lcm (orderOf (x : G)) (orderOf (z : G)) := by
      have hzxle : Subgroup.zpowers (x : G) ≤ Subgroup.zpowers a :=
        Subgroup.zpowers_le.mpr x.2
      have hzzle : Subgroup.zpowers (z : G) ≤ Subgroup.zpowers b :=
        Subgroup.zpowers_le.mpr z.2
      have hzinter : Subgroup.zpowers (x : G) ⊓ Subgroup.zpowers (z : G) = ⊥ := by
        apply le_bot_iff.mp
        exact (inf_le_inf hzxle hzzle).trans (le_of_eq hinter)
      exact orderOf_mul_eq_lcm_of_commute_zpowers_inf_bot hxz hzinter
    have hxf : Commute (x : G) (f : G) :=
      commute_zpowerA_zpowerF hF hya x f
    have hzf : Commute (z : G) (f : G) :=
      (mem_centralizerIn.mp hf) z
    have hxzf : Commute ((x : G) * (z : G)) (f : G) := hxf.mul_left hzf
    have hfmem : (f : G) ∈ Subgroup.zpowers y := by
      rw [hF]
      exact f.2
    have hfdivy : orderOf (f : G) ∣ orderOf y := orderOf_dvd_of_mem_zpowers hfmem
    have hfcopr : (orderOf (f : G)).Coprime r :=
      Nat.Coprime.coprime_dvd_left hfdivy hcop
    have hcopxf : (orderOf (x : G)).Coprime (orderOf (f : G)) :=
      coprime_orderOf_zpowerA_zpowerF hF hoa hcop x f
    have hzdvdr : orderOf (z : G) ∣ r := by
      have h := orderOf_dvd_of_mem_zpowers z.2
      rwa [hob] at h
    have hcopzf : (orderOf (z : G)).Coprime (orderOf (f : G)) := by
      have hrcopf : r.Coprime (orderOf (f : G)) := hfcopr.symm
      exact Nat.Coprime.coprime_dvd_left hzdvdr hrcopf
    have hprodcop : (orderOf (x : G) * orderOf (z : G)).Coprime (orderOf (f : G)) :=
      Nat.coprime_mul_iff_left.mpr ⟨hcopxf, hcopzf⟩
    have hlcddvdprod : Nat.lcm (orderOf (x : G)) (orderOf (z : G)) ∣
        orderOf (x : G) * orderOf (z : G) :=
      Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
    have hlcop : (Nat.lcm (orderOf (x : G)) (orderOf (z : G))).Coprime
        (orderOf (f : G)) :=
      Nat.Coprime.coprime_dvd_left hlcddvdprod hprodcop
    have hcopxzf : (orderOf ((x : G) * (z : G))).Coprime (orderOf (f : G)) := by
      rw [horderxz]
      exact hlcop
    calc
      orderOf (((x : G) * (z : G)) * (f : G))
          = orderOf ((x : G) * (z : G)) * orderOf (f : G) :=
            hxzf.orderOf_mul_eq_mul_orderOf_of_coprime hcopxzf
      _ = Nat.lcm (orderOf (x : G)) (orderOf (z : G)) * orderOf (f : G) := by
            rw [horderxz]
  calc
    (∑ x : A, ∑ z : B, orderOf (((x : G) * (z : G)) * (f : G)))
        = ∑ x : A, ∑ z : B,
            Nat.lcm (orderOf (x : G)) (orderOf (z : G)) * orderOf (f : G) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          refine Finset.sum_congr rfl ?_
          intro z _hz
          exact hterm x z
    _ = (∑ x : A, ∑ z : B,
            Nat.lcm (orderOf (x : G)) (orderOf (z : G))) * orderOf (f : G) := by
          calc
            (∑ x : A, ∑ z : B,
                Nat.lcm (orderOf (x : G)) (orderOf (z : G)) * orderOf (f : G))
                = ∑ x : A, (∑ z : B,
                    Nat.lcm (orderOf (x : G)) (orderOf (z : G))) * orderOf (f : G) := by
                  refine Finset.sum_congr rfl ?_
                  intro x _hx
                  exact (Finset.sum_mul Finset.univ
                    (fun z : B => Nat.lcm (orderOf (x : G)) (orderOf (z : G)))
                    (orderOf (f : G))).symm
            _ = (∑ x : A, ∑ z : B,
                    Nat.lcm (orderOf (x : G)) (orderOf (z : G))) * orderOf (f : G) := by
                  exact (Finset.sum_mul Finset.univ
                    (fun x : A => ∑ z : B,
                      Nat.lcm (orderOf (x : G)) (orderOf (z : G)))
                    (orderOf (f : G))).symm
    _ = (r * psi A + (r - 1)^2) * orderOf (f : G) := by
          rw [sum_lcm_zpower_pair_eq hrprime hoa hob hinter]


/-- The full order-sum formula underlying HLM Lemma 2.4:
`ψ(G) = (r-1)^2 ψ(Z) + r ψ(⟨a⟩) ψ(F)`, where `Z` is the centraliser of
`⟨b⟩` in the cyclic complement. -/
theorem psi_zpower_case3_eq_centralizer_formula
    {r α k : ℕ} (hrprime : r.Prime) {a b y : G} {P F : Subgroup G}
    (hcomp : Subgroup.IsComplement' P F)
    (hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = P)
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥)
    (hF : Subgroup.zpowers y = F)
    (hya : y * a * y⁻¹ = a)
    (hyb : y * b * y⁻¹ = b ^ k)
    (hcop : (orderOf y).Coprime r)
    (hcopBF : r.Coprime (Nat.card F)) :
    psi G = (r - 1)^2 * psi (centralizerIn (Subgroup.zpowers b) F) +
      r * psi (Subgroup.zpowers a) * psi F := by
  classical
  let A : Subgroup G := Subgroup.zpowers a
  let B : Subgroup G := Subgroup.zpowers b
  let Z : Subgroup F := centralizerIn B F
  let T : A → B → F → ℕ := fun x z f =>
    orderOf (((x : G) * (z : G)) * (f : G))
  have htriple := psi_eq_sum_zpower_triple (a := a) (b := b) (P := P) (F := F)
    hcomp hsup hcommab hinter
  have hgroup :
      (∑ x : A, ∑ z : B, ∑ f : F, T x z f) =
        ∑ f : F, ∑ x : A, ∑ z : B, T x z f := by
    calc
      (∑ x : A, ∑ z : B, ∑ f : F, T x z f)
          = ∑ x : A, ∑ f : F, ∑ z : B, T x z f := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            exact Finset.sum_comm
      _ = ∑ f : F, ∑ x : A, ∑ z : B, T x z f := by
            exact Finset.sum_comm
  have hsplit :
      (∑ f : F, ∑ x : A, ∑ z : B, T x z f) =
        (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, ∑ x : A, ∑ z : B, T x z f) +
        (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, ∑ x : A, ∑ z : B, T x z f) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset F))
      (p := fun f => f ∈ Z) (f := fun f => ∑ x : A, ∑ z : B, T x z f)]
  have hcentral :
      (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, ∑ x : A, ∑ z : B, T x z f) =
        (r * psi A + (r - 1)^2) *
          (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) := by
    calc
      (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, ∑ x : A, ∑ z : B, T x z f)
          = ∑ f ∈ (Finset.univ : Finset F) with f ∈ Z,
              (r * psi A + (r - 1)^2) * orderOf (f : G) := by
            refine Finset.sum_congr rfl ?_
            intro f hfmem
            have hfZ : f ∈ Z := by
              simpa using Finset.mem_filter.mp hfmem |>.2
            exact sum_zpower_triple_cosets_central hrprime hoa hob hcommab hinter
              hF hya hcop hfZ
      _ = (r * psi A + (r - 1)^2) *
            (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) := by
            rw [Finset.mul_sum]
  have hnoncentral :
      (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, ∑ x : A, ∑ z : B, T x z f) =
        (r * psi A) *
          (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf (f : G)) := by
    calc
      (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, ∑ x : A, ∑ z : B, T x z f)
          = ∑ f ∈ (Finset.univ : Finset F) with f ∉ Z,
              r * psi A * orderOf (f : G) := by
            refine Finset.sum_congr rfl ?_
            intro f hfmem
            have hfZ : f ∉ Z := by
              simpa using Finset.mem_filter.mp hfmem |>.2
            exact sum_zpower_triple_cosets_noncentral hrprime hoa hob hcommab
              hF hya hyb hcop hcopBF hfZ
      _ = (r * psi A) *
            (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf (f : G)) := by
            rw [Finset.mul_sum]
  have hsumZ :
      (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) = psi Z := by
    dsimp [Z]
    exact sum_orderOf_filter_centralizerIn_eq_psi B F
  have hFambient : (∑ f : F, orderOf (f : G)) = psi F := by
    dsimp [psi]
    refine Finset.sum_congr rfl ?_
    intro f _hf
    exact Subgroup.orderOf_coe f
  have hpartition :
      (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) +
        (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf (f : G)) = psi F := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset F))
      (p := fun f => f ∈ Z) (f := fun f => orderOf (f : G))
    rw [hFambient] at h
    exact h
  let C : ℕ := r * psi A
  let D : ℕ := (r - 1)^2
  have halgebra :
      (r * psi A + (r - 1)^2) *
          (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) +
        (r * psi A) *
          (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf (f : G)) =
        D * psi Z + C * psi F := by
    have hpartZ :
        (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) = psi Z := hsumZ
    calc
      (r * psi A + (r - 1)^2) *
          (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) +
        (r * psi A) *
          (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf (f : G))
          = C * ((∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) +
              (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf (f : G))) +
            D * (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) := by
            dsimp [C, D]
            ring
      _ = C * psi F + D * psi Z := by rw [hpartition, hpartZ]
      _ = D * psi Z + C * psi F := by rw [add_comm]
  calc
    psi G = ∑ x : A, ∑ z : B, ∑ f : F, T x z f := htriple
    _ = ∑ f : F, ∑ x : A, ∑ z : B, T x z f := hgroup
    _ = (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, ∑ x : A, ∑ z : B, T x z f) +
        (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, ∑ x : A, ∑ z : B, T x z f) := hsplit
    _ = (r * psi A + (r - 1)^2) *
          (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G)) +
        (r * psi A) *
          (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf (f : G)) := by
          rw [hcentral, hnoncentral]
    _ = D * psi Z + C * psi F := halgebra
    _ = (r - 1)^2 * psi Z + r * psi A * psi F := by dsimp [C, D]


/-- In case (iii) the exponent congruence `k ≢ 1 mod r` exactly says that
the generator `y` does not centralise `b`; since `F = ⟨y⟩`, its centraliser in
`F` is therefore proper. -/
lemma centralizerIn_zpowers_b_ne_top {b y : G} {F : Subgroup G} {r k : ℕ}
    (hF : Subgroup.zpowers y = F) (hob : orderOf b = r)
    (hyb : y * b * y⁻¹ = b ^ k)
    (hk : ¬ k ≡ 1 [MOD r]) :
    centralizerIn (Subgroup.zpowers b) F ≠ ⊤ := by
  intro htop
  have hyF : y ∈ F := by
    rw [← hF]
    exact Subgroup.mem_zpowers y
  let fy : F := ⟨y, hyF⟩
  have hfyZ : fy ∈ centralizerIn (Subgroup.zpowers b) F := by
    rw [htop]
    exact trivial
  have hcomm : b * y = y * b := (mem_centralizerIn.mp hfyZ) ⟨b, Subgroup.mem_zpowers b⟩
  have hconj_eq : y * b * y⁻¹ = b := by
    calc
      y * b * y⁻¹ = (y * b) * y⁻¹ := by rw [mul_assoc]
      _ = (b * y) * y⁻¹ := by rw [← hcomm]
      _ = b := by group
  have hbk : b ^ k = b := by
    rw [← hyb]
    exact hconj_eq
  have hbk1 : b ^ k = b ^ 1 := by
    rw [pow_one]
    exact hbk
  have hmod : k ≡ 1 [MOD orderOf b] := pow_eq_pow_iff_modEq.mp hbk1
  rw [hob] at hmod
  exact hk hmod


/-- HLM Lemma 2.4 in the internal `PrimeIndexCase3` encoding.  Unlike the
assembly hypothesis in `Main.lean`, this theorem is proved here from first
principles. -/
theorem lemma24_case3_proved {r : ℕ} (hrprime : r.Prime) (hr2 : r ≠ 2)
    {P F : Subgroup G} (hcase : PrimeIndexCase3 r P F) :
    psi G < psi P * psi F := by
  obtain ⟨hPnorm, hcomp, a, b, y, α, k, hsup, hF, hα, hoa, hob, hcop,
    hcommab, hinter, hya, hyb, hk⟩ := hcase
  let A : Subgroup G := Subgroup.zpowers a
  let B : Subgroup G := Subgroup.zpowers b
  let Z : Subgroup F := centralizerIn B F
  have hcopBF : r.Coprime (Nat.card F) := by
    have hcardF : Nat.card F = orderOf y := by
      rw [← hF]
      exact Nat.card_zpowers y
    rw [hcardF]
    exact hcop.symm
  have hformula := psi_zpower_case3_eq_centralizer_formula hrprime hcomp hsup
    hoa hob hcommab hinter hF hya hyb hcop hcopBF
  have hpsiP := psi_zpower_pair_eq_hlm hrprime hsup hoa hob hcommab hinter
  have hZproper : Z ≠ ⊤ := by
    dsimp [Z]
    exact centralizerIn_zpowers_b_ne_top hF hob hyb hk
  have hpsiZlt : psi Z < psi F := psi_lt_of_subgroup_ne_top hZproper
  have hrge3 : 3 ≤ r := by
    have hrge2 := hrprime.two_le
    omega
  have hDpos : 0 < (r - 1)^2 := by
    have h1 : 0 < r - 1 := by omega
    exact pow_pos h1 2
  have hmul : (r - 1)^2 * psi Z < (r - 1)^2 * psi F :=
    Nat.mul_lt_mul_of_pos_left hpsiZlt hDpos
  have hstrict :
      (r - 1)^2 * psi Z + r * psi A * psi F <
        (r - 1)^2 * psi F + r * psi A * psi F := by
    exact Nat.add_lt_add_right hmul (r * psi A * psi F)
  have hrhs : ((r - 1)^2 + r * psi A) * psi F =
      (r - 1)^2 * psi F + r * psi A * psi F := by
    rw [add_mul]
  calc
    psi G = (r - 1)^2 * psi Z + r * psi A * psi F := hformula
    _ < (r - 1)^2 * psi F + r * psi A * psi F := hstrict
    _ = ((r - 1)^2 + r * psi A) * psi F := hrhs.symm
    _ = psi P * psi F := by rw [hpsiP]


/-- **A10 (Step 4b ratio form).**  The semidirect sum identity rewritten as
`(1-u)z + uc`, with `u`, `z` and `c` as in the draft. -/
theorem psiRatio_eq_centralizer_ratio_form {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (ha : 0 < a) (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F)) :
    psiRatio G =
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi (centralizerIn P F) : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) := by
  classical
  let Z : Subgroup F := centralizerIn P F
  have hid := psi_eq_of_prime_power_complement
    (P := P) (F := F) hrprime ha hcard hcomp hcop
  have hsplit :
      (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf f) +
          (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f) = psi F := by
    simpa [psi] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset F) (fun f => f ∈ Z) (fun f => orderOf f)
  have hcent :
      (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf f) = psi Z := by
    have h := sum_orderOf_filter_centralizerIn_eq_psi P F
    have hsumeq :
        (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf f) =
          ∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G) := by
      refine Finset.sum_congr rfl ?_
      intro f hf
      exact (Subgroup.orderOf_coe f).symm
    rw [hsumeq]
    dsimp [Z]
    exact h
  have hsplitZ : (psi Z : ℕ) +
      (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f) = psi F := by
    rwa [← hcent]
  have hnonQ :
      ((∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f : ℕ) : ℚ) =
        (psi F : ℚ) - psi Z := by
    have hsplitQ : (psi Z : ℚ) +
        ((∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f : ℕ) : ℚ) = psi F := by
      exact_mod_cast hsplitZ
    linarith
  have hidQ :
      (psi G : ℚ) = (psi P : ℚ) * psi Z +
        (Fintype.card P : ℚ) * ((psi F : ℚ) - psi Z) := by
    have h0 : (psi G : ℚ) = (psi P : ℚ) * psi Z +
        (Fintype.card P : ℚ) *
          ((∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f : ℕ) : ℚ) := by
      dsimp [Z] at hid ⊢
      exact_mod_cast hid
    rw [hnonQ] at h0
    exact h0
  have hcardG : Fintype.card G = Fintype.card P * Fintype.card F := by
    have hnat := hcomp.card_mul_card
    repeat rw [Nat.card_eq_fintype_card] at hnat
    exact hnat.symm
  have hcopFT : (Fintype.card P).Coprime (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hcop
  have hpsiP : psi P = psiC (Fintype.card P) := psi_of_cyclic P
  have hdenPnat : 0 < psiC (Fintype.card P) := psiC_pos Fintype.card_ne_zero
  have hdenFnat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenP : (psiC (Fintype.card P) : ℚ) ≠ 0 := by
    exact_mod_cast hdenPnat.ne'
  have hdenF : (psiC (Fintype.card F) : ℚ) ≠ 0 := by
    exact_mod_cast hdenFnat.ne'
  rw [psiRatio, hidQ, hpsiP, hcardG, psiC_mul_coprime hcopFT]
  dsimp [Z]
  exact (by
    push_cast
    field_simp [hdenP, hdenF]
    ring)


/-- The published-input proposition `Lemma24Statement` itself, now proved
unconditionally at the pinned mathlib revision. -/
theorem lemma24Statement_proved : Lemma24Statement.{u} := by
  intro H _hgr _hfin r hrprime hr2 P F hcase
  exact lemma24_case3_proved (G := H) hrprime hr2 hcase

end PsiQ2
