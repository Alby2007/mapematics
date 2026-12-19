import PsiQ2.General.CyclicArithmetic
import PsiQ2.General.CoprimeActions
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Aut

/-!
# Reusable equality tools

This module collects equality-oriented results that are independent of the
`q = 3` constants: the equality case of the final linear arithmetic, the
multiplicative absorption of coprime direct factors (in particular cyclic
factors), a componentwise product-equality lemma, the general
conjugation-action/semidirect-product machinery used to reconstruct extremal
groups, and the uniqueness of prime-power cyclic semidirect actions.  The
latter uses the standard finite cyclic model `cyclicZMod n`: order-`q`
elements of the cyclic automorphism group of `C_p` are powers of one another,
so two actions of `C_{q²}` with kernel of order `q` differ by pullback through
a power automorphism of `C_{q²}`.  The equality case of AAI is already
parametric in `General/CyclicMaximality.lean` as
`psi_le_mul_complement_and_eq_iff_centralizer`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- Equality case of a positive linear combination `(1-u)z + u c` at the
corner of its independent bounds.  This is the reusable form of the final
arithmetic equality argument: once the linear combination attains the corner
value, all three factors are forced to their maxima. -/
theorem linear_combination_eq_corner {u z c umax zmax : ℚ}
    (hu0 : 0 ≤ u) (hu : u ≤ umax)
    (_hz0 : 0 ≤ z) (hz : z ≤ zmax) (hc : c ≤ 1)
    (humax_pos : 0 < umax) (humax_lt_one : umax < 1) (hzmax_lt_one : zmax < 1)
    (heq : (1 - u) * z + u * c = (1 - umax) * zmax + umax) :
    u = umax ∧ z = zmax ∧ c = 1 := by
  have hu1 : 0 < 1 - u := by linarith
  have hstep1 : (1 - u) * z ≤ (1 - u) * zmax :=
    mul_le_mul_of_nonneg_left hz hu1.le
  have hstep2 : u * c ≤ u * 1 := mul_le_mul_of_nonneg_left hc hu0
  have hstep3 : (1 - u) * zmax + u * 1 ≤ (1 - umax) * zmax + umax := by
    have hu9 : u * (1 - zmax) ≤ umax * (1 - zmax) :=
      mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hzmax_lt_one.le)
    linarith
  have hall : (1 - u) * z + u * c ≤ (1 - u) * zmax + u * 1 :=
    add_le_add hstep1 hstep2
  rw [heq] at hall
  have hu_eq : u = umax := by
    by_contra hne
    have hlt : u < umax := lt_of_le_of_ne hu hne
    have hstrict : (1 - u) * zmax + u * 1 < (1 - umax) * zmax + umax := by
      have h1 : u * (1 - zmax) < umax * (1 - zmax) :=
        mul_lt_mul_of_pos_right hlt (sub_pos.mpr hzmax_lt_one)
      linarith
    linarith
  have hc_eq : c = 1 := by
    by_contra hne
    have hlt : c < 1 := lt_of_le_of_ne hc hne
    have hu_pos : 0 < u := by rw [hu_eq]; exact humax_pos
    have hstrict : u * c < u * 1 := mul_lt_mul_of_pos_left hlt hu_pos
    have : (1 - u) * z + u * c < (1 - u) * zmax + u * 1 :=
      add_lt_add_of_le_of_lt hstep1 hstrict
    linarith
  have hz_eq : z = zmax := by
    by_contra hne
    have hlt : z < zmax := lt_of_le_of_ne hz hne
    have hstrict : (1 - u) * z < (1 - u) * zmax :=
      mul_lt_mul_of_pos_left hlt hu1
    have : (1 - u) * z + u * c < (1 - u) * zmax + u * 1 :=
      add_lt_add_of_lt_of_le hstrict hstep2
    linarith
  exact ⟨hu_eq, hz_eq, hc_eq⟩


/-- The sum of element orders of a direct product of coprime-order groups is
the product of the sums. -/
theorem psi_prod_of_coprime (A B : Type*) [Group A] [Fintype A] [Group B] [Fintype B]
    (hcop : (Fintype.card A).Coprime (Fintype.card B)) :
    psi (A × B) = psi A * psi B := by
  classical
  have hord : ∀ a : A, ∀ b : B, orderOf (a, b) = orderOf a * orderOf b := by
    intro a b
    rw [Prod.orderOf_mk]
    apply Nat.Coprime.lcm_eq_mul
    exact (hcop.coprime_dvd_left (orderOf_dvd_card (x := a))).coprime_dvd_right
      (orderOf_dvd_card (x := b))
  calc
    psi (A × B) = ∑ p : A × B, orderOf p := rfl
    _ = ∑ a : A, ∑ b : B, orderOf (a, b) := Fintype.sum_prod_type _
    _ = ∑ a : A, ∑ b : B, orderOf a * orderOf b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hord a b
    _ = (∑ a : A, orderOf a) * ∑ b : B, orderOf b :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ = psi A * psi B := rfl

/-- The normalised element-order sum of a direct product of coprime-order
groups is the product of the normalised sums. -/
theorem psiRatio_prod_of_coprime (A B : Type*) [Group A] [Fintype A] [Group B] [Fintype B]
    (hcop : (Fintype.card A).Coprime (Fintype.card B)) :
    psiRatio (A × B) = psiRatio A * psiRatio B := by
  simp only [psiRatio]
  rw [psi_prod_of_coprime A B hcop, Fintype.card_prod A B, psiC_mul_coprime hcop]
  push_cast
  rw [div_mul_div_comm]

/-- The normalised element-order sum of a nontrivial cyclic group is `1`. -/
theorem psiRatio_of_cyclic (H : Type*) [Group H] [Fintype H] [IsCyclic H] :
    psiRatio H = 1 := by
  have hd : (psiC (Fintype.card H) : ℚ) ≠ 0 := by
    exact_mod_cast (psiC_pos Fintype.card_ne_zero).ne'
  rw [psiRatio, psi_of_cyclic H]
  exact div_self hd

/-- If two componentwise-ordered finite families of positive rationals have
equal products, they agree componentwise. -/
lemma termwise_eq_of_prod_eq {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℚ} (hposf : ∀ i ∈ s, 0 < f i) (hposg : ∀ i ∈ s, 0 < g i)
    (hle : ∀ i ∈ s, f i ≤ g i)
    (heq : ∏ i ∈ s, f i = ∏ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hnot ih =>
      simp only [Finset.mem_insert] at hposf hposg hle
      rw [Finset.prod_insert hnot, Finset.prod_insert hnot] at heq
      have hfa : 0 < f a := hposf a (Or.inl rfl)
      have hga : 0 < g a := hposg a (Or.inl rfl)
      have hlea : f a ≤ g a := hle a (Or.inl rfl)
      have hposf' : ∀ i ∈ s, 0 < f i := fun i hi => hposf i (Or.inr hi)
      have hposg' : ∀ i ∈ s, 0 < g i := fun i hi => hposg i (Or.inr hi)
      have hle' : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Or.inr hi)
      have hrestfpos : 0 < ∏ i ∈ s, f i := Finset.prod_pos hposf'
      have hrestle : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        Finset.prod_le_prod₀ (fun i hi => (hposf' i hi).le) hle'
      have heq1 : f a = g a := by
        by_contra hne
        have hlt : f a < g a := lt_of_le_of_ne hlea hne
        have hs1 : f a * ∏ i ∈ s, f i < g a * ∏ i ∈ s, f i :=
          mul_lt_mul_of_pos_right hlt hrestfpos
        have hs2 : g a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, g i :=
          mul_le_mul_of_nonneg_left hrestle hga.le
        linarith
      have heq2 : ∏ i ∈ s, f i = ∏ i ∈ s, g i := by
        rw [heq1] at heq
        exact mul_left_cancel₀ hga.ne' heq
      intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | his
      · exact heq1
      · exact ih hposf' hposg' hle' heq2 i his

section ConjAct

variable {G : Type*} [Group G] [Fintype G]


/-- The conjugation action of a complement on a normal subgroup, as a
homomorphism out of the complement. -/
noncomputable def conjAct (P F : Subgroup G) [P.Normal] : F →* MulAut P :=
  (MulAut.conjNormal (G := G) (H := P)).comp F.subtype

lemma conjAct_apply_coe (P F : Subgroup G) [P.Normal] (f : F) (x : P) :
    ((conjAct P F f) x : G) = (f : G) * (x : G) * (f : G)⁻¹ := by
  rw [conjAct, MonoidHom.comp_apply]
  have := MulAut.conjNormal_apply (H := P) (f : G) x
  rw [← this]
  rfl

/-- The conjugation action is trivial exactly on the centraliser. -/
lemma conjAct_eq_one_iff_mem_centralizerIn {P F : Subgroup G} [P.Normal] (f : F) :
    conjAct P F f = 1 ↔ f ∈ centralizerIn P F := by
  rw [mem_centralizerIn]
  constructor
  · intro h x
    have hx : (conjAct P F f) x = x := by rw [h]; rfl
    have hxco := congrArg Subtype.val hx
    rw [conjAct_apply_coe] at hxco
    calc
      (x : G) * (f : G) = ((f : G) * (x : G) * (f : G)⁻¹) * (f : G) := by
        conv_lhs => rw [← hxco]
      _ = (f : G) * (x : G) := by group
  · intro h
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    rw [conjAct_apply_coe]
    have hcomm : (x : G) * (f : G) = (f : G) * (x : G) := h x
    calc
      (f : G) * (x : G) * (f : G)⁻¹ = (x : G) * (f : G) * (f : G)⁻¹ := by rw [← hcomm]
      _ = (x : G) := by group

/-- The kernel of the conjugation action is the centraliser subgroup. -/
lemma conjAct_ker_eq_centralizerIn (P F : Subgroup G) [P.Normal] :
    (conjAct P F).ker = centralizerIn P F := by
  ext f
  rw [MonoidHom.mem_ker, conjAct_eq_one_iff_mem_centralizerIn]



/-- The semidirect-product isomorphism for a complement, using the
conjugation action `conjAct` directly. -/
noncomputable def mulEquivSemidirectConjAct {P F : Subgroup G} [P.Normal]
    (hcomp : Subgroup.IsComplement' P F) :
    (P ⋊[conjAct P F] F) ≃* G := by
  let mhom : (P ⋊[conjAct P F] F) →* G :=
    { toFun := fun x => (x.1 : G) * (x.2 : G)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [SemidirectProduct.mul_def]
        have hconj : ((conjAct P F x.2) y.1 : G) =
            (x.2 : G) * (y.1 : G) * (x.2 : G)⁻¹ :=
          conjAct_apply_coe P F x.2 y.1
        calc
          ((x.1 : G) * ((conjAct P F x.2) y.1 : G)) * ((x.2 : G) * (y.2 : G))
              = (x.1 : G) * ((x.2 : G) * (y.1 : G) * (x.2 : G)⁻¹) *
                  ((x.2 : G) * (y.2 : G)) := by rw [hconj]
          _ = ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G)) := by group }
  exact MulEquiv.ofBijective mhom
    ((SemidirectProduct.equivProd.bijective_comp _).mpr hcomp)


end ConjAct

/-- The left inclusion action for the splitting lemma. -/
noncomputable def inlAction {N H₁ H₂ : Type*} [Group N] [Group H₁] [Group H₂]
    (φ : H₁ × H₂ →* MulAut N) : H₁ →* MulAut N where
  toFun := fun h₁ => φ (h₁, 1)
  map_one' := map_one φ
  map_mul' := by
    intro a b
    rw [← map_mul φ]
    congr 1
    exact Prod.ext rfl ((one_mul 1).symm)

/-- **Splitting lemma**: if the second factor of a direct product acts
trivially, the semidirect product splits as a direct product of the restricted
semidirect product with the trivially-acting factor. -/
noncomputable def semidirectProdSplit {N H₁ H₂ : Type*} [Group N] [Group H₁] [Group H₂]
    (φ : H₁ × H₂ →* MulAut N) (htriv : ∀ h₂ : H₂, φ (1, h₂) = 1) :
    (N ⋊[φ] (H₁ × H₂)) ≃* (N ⋊[inlAction φ] H₁) × H₂ where
  toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun := fun x => ⟨x.1.1, (x.1.2, x.2)⟩
  left_inv := fun x => rfl
  right_inv := fun x => rfl
  map_mul' := by
    intro x y
    have hact : ∀ h₁ h₂, φ (h₁, h₂) = inlAction φ h₁ := by
      intro h₁ h₂
      have hdecomp : (h₁, h₂) = (h₁, 1) * ((1, h₂) : H₁ × H₂) := by
        exact Prod.ext (mul_one h₁).symm (one_mul h₂).symm
      rw [hdecomp, map_mul, htriv h₂, mul_one]
      rfl
    obtain ⟨xn, xg⟩ := x
    obtain ⟨xg1, xg2⟩ := xg
    obtain ⟨yn, yg⟩ := y
    obtain ⟨yg1, yg2⟩ := yg
    apply Prod.ext
    · apply SemidirectProduct.ext
      · show xn * φ (xg1, xg2) yn = xn * inlAction φ xg1 yn
        rw [hact xg1 xg2]
      · rfl
    · rfl


/-- The cyclic group implemented as the multiplicative version of `ZMod n`. -/
abbrev cyclicZMod (n : ℕ) : Type := Multiplicative (ZMod n)

/-- The standard generator of `cyclicZMod n`. -/
def cyclicZModGen (n : ℕ) : cyclicZMod n := Multiplicative.ofAdd (1 : ZMod n)

lemma orderOf_cyclicZModGen (n : ℕ) : orderOf (cyclicZModGen n) = n := by
  rw [cyclicZModGen, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma zpowers_cyclicZModGen (n : ℕ) (hn : n ≠ 0) :
    Subgroup.zpowers (cyclicZModGen n) = ⊤ := by
  haveI : NeZero n := ⟨hn⟩
  have hcardz : Nat.card (Subgroup.zpowers (cyclicZModGen n)) = Nat.card (cyclicZMod n) := by
    rw [Nat.card_zpowers, orderOf_cyclicZModGen]
    exact (Nat.card_zmod n).symm
  exact Subgroup.eq_top_of_card_eq _ hcardz

lemma natCard_cyclicZMod (n : ℕ) : Nat.card (cyclicZMod n) = n :=
  Nat.card_zmod n

lemma hom_cyclicZMod_ext {n : ℕ} (hn : n ≠ 0) {M : Type*} [Group M]
    {φ ψ : cyclicZMod n →* M}
    (h : φ (cyclicZModGen n) = ψ (cyclicZModGen n)) : φ = ψ := by
  apply MonoidHom.ext
  intro x
  have hxmem : x ∈ Subgroup.zpowers (cyclicZModGen n) := by
    rw [zpowers_cyclicZModGen n hn]
    trivial
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxmem
  simp [map_zpow, h]

lemma exists_pow_eq_of_orderOf_eq_prime {A : Type*} [Group A] [Fintype A] [IsCyclic A]
    {a b : A} {q : ℕ} (hq : q.Prime) (ha : orderOf a = q) (hb : orderOf b = q) :
    ∃ i : ℕ, i < q ∧ i ≠ 0 ∧ a ^ i = b := by
  classical
  let S : Finset A := (Finset.univ : Finset A).filter (fun x => orderOf x = q)
  let U : Finset A := (Finset.range q).image (fun i => a ^ i)
  let T : Finset A := U.erase 1
  have hqpos : 0 < q := hq.pos
  have hinj : Set.InjOn (fun i => a ^ i) (Finset.range q : Set ℕ) := by
    intro i hi j hj hij
    exact pow_injOn_Iio_orderOf (x := a)
      (by rw [ha]; exact Finset.mem_range.mp hi)
      (by rw [ha]; exact Finset.mem_range.mp hj) hij
  have hcardU : U.card = q := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have h1U : 1 ∈ U := by
    rw [Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr hqpos, by simp⟩
  have hcardT : T.card = q - 1 := by
    rw [Finset.card_erase_of_mem h1U, hcardU]
  have hTS : T ⊆ S := by
    intro x hx
    rw [Finset.mem_erase] at hx
    obtain ⟨hxne1, hxU⟩ := hx
    rw [Finset.mem_image] at hxU
    obtain ⟨i, hirange, rfl⟩ := hxU
    have hi_lt : i < q := Finset.mem_range.mp hirange
    have hi_ne : i ≠ 0 := by
      intro hi0
      rw [hi0, pow_zero] at hxne1
      exact hxne1 rfl
    have hnotdvd : ¬ q ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi_ne) hi_lt
    have hgcd : q.gcd i = 1 := hq.coprime_iff_not_dvd.mpr hnotdvd
    have horderpow : orderOf (a ^ i) = q := by
      rw [orderOf_pow, ha, hgcd, Nat.div_one]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, horderpow⟩
  have hq_dvd_card : q ∣ Fintype.card A := by
    have h := orderOf_dvd_card (x := a)
    rwa [ha] at h
  have hcardS : S.card = q - 1 := by
    have hcount := IsCyclic.card_orderOf_eq_totient (α := A) hq_dvd_card
    rw [Nat.totient_prime hq] at hcount
    exact hcount
  have hTUeq : T = S := Finset.eq_of_subset_of_card_le hTS (by rw [hcardT, hcardS])
  have hbS : b ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hb⟩
  have hbT : b ∈ T := by
    rw [← hTUeq] at hbS
    exact hbS
  rw [Finset.mem_erase] at hbT
  obtain ⟨hbne1, hbU⟩ := hbT
  rw [Finset.mem_image] at hbU
  obtain ⟨i, hi_range, hbi⟩ := hbU
  have hi_lt : i < q := Finset.mem_range.mp hi_range
  have hi_ne : i ≠ 0 := by
    intro hi0
    rw [hi0, pow_zero] at hbi
    exact hbne1 hbi.symm
  exact ⟨i, hi_lt, hi_ne, hbi⟩

/-- The automorphism group of `cyclicZMod p`, identified with the units of
`ZMod p`. -/
noncomputable def mulAutCyclicZModEquivUnits (p : ℕ) :
    MulAut (cyclicZMod p) ≃* (ZMod p)ˣ :=
  (MulAutMultiplicative (ZMod p)).trans
    (ZMod.AddAutEquivUnits p).toMultiplicative

lemma isCyclic_mulAut_cyclicZMod_prime {p : ℕ} (hp : p.Prime) :
    IsCyclic (MulAut (cyclicZMod p)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  exact (mulAutCyclicZModEquivUnits p).symm.isCyclic.mp inferInstance

noncomputable def powerAutOfCoprime (G : Type*) [CommGroup G]
    (k : ℕ) (h : (Nat.card G).Coprime k) : MulAut G :=
  MulEquiv.ofBijective (powMonoidHom k : G →* G) (Nat.Coprime.pow_left_bijective h)

lemma powerAutOfCoprime_apply (G : Type*) [CommGroup G]
    (k : ℕ) (h : (Nat.card G).Coprime k) (x : G) :
    powerAutOfCoprime G k h x = x ^ k := rfl

lemma range_eq_zpowers_apply_cyclicZModGen {n : ℕ} (hn : n ≠ 0) {M : Type*} [Group M]
    (φ : cyclicZMod n →* M) :
    φ.range = Subgroup.zpowers (φ (cyclicZModGen n)) := by
  calc
    φ.range = Subgroup.map φ ⊤ := by rw [MonoidHom.range_eq_map]
    _ = Subgroup.map φ (Subgroup.zpowers (cyclicZModGen n)) := by
      rw [← zpowers_cyclicZModGen n hn]
    _ = Subgroup.zpowers (φ (cyclicZModGen n)) := MonoidHom.map_zpowers φ _

lemma orderOf_apply_cyclicZModGen_of_card_ker {p q : ℕ} [NeZero p] [NeZero q]
    (hq : q.Prime) (φ : cyclicZMod (q ^ 2) →* MulAut (cyclicZMod p))
    (hker : Nat.card φ.ker = q) :
    orderOf (φ (cyclicZModGen (q ^ 2))) = q := by
  have hcard := Subgroup.card_ker_mul_card_range φ
  rw [range_eq_zpowers_apply_cyclicZModGen (pow_ne_zero 2 hq.ne_zero) φ,
    Nat.card_zpowers] at hcard
  have hdomain : Nat.card (cyclicZMod (q ^ 2)) = q ^ 2 := natCard_cyclicZMod (q ^ 2)
  have hmul : q * orderOf (φ (cyclicZModGen (q ^ 2))) = q * q := by
    calc
      q * orderOf (φ (cyclicZModGen (q ^ 2))) = Nat.card (cyclicZMod (q ^ 2)) := by
        have hcard' := hcard
        conv at hcard' => lhs; rw [hker]
        exact hcard'
      _ = q ^ 2 := hdomain
      _ = q * q := by rw [pow_two]
  exact Nat.mul_left_cancel hq.pos hmul

/-- **Parametric uniqueness of the cyclic prime-power extremal action.**  Any
two actions of `C_{q²}` on `C_p` whose kernels have order `q` give isomorphic
semidirect products.  The proof uses that order-`q` elements of the cyclic
automorphism group of `C_p` are powers of one another, hence the actions
differ by pullback through a power automorphism of `C_{q²}`. -/
theorem semidirect_cyclicPrimePower_unique {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime)
    (φ ψ : cyclicZMod (q ^ 2) →* MulAut (cyclicZMod p))
    (hkerφ : Nat.card φ.ker = q) (hkerψ : Nat.card ψ.ker = q) :
    Nonempty ((cyclicZMod p ⋊[φ] cyclicZMod (q ^ 2)) ≃*
      (cyclicZMod p ⋊[ψ] cyclicZMod (q ^ 2))) := by
  let alpha : MulAut (cyclicZMod p) := φ (cyclicZModGen (q ^ 2))
  let beta : MulAut (cyclicZMod p) := ψ (cyclicZModGen (q ^ 2))
  have halpha : orderOf alpha = q :=
    orderOf_apply_cyclicZModGen_of_card_ker hq φ hkerφ
  have hbeta : orderOf beta = q :=
    orderOf_apply_cyclicZModGen_of_card_ker hq ψ hkerψ
  haveI : IsCyclic (MulAut (cyclicZMod p)) := isCyclic_mulAut_cyclicZMod_prime hp
  obtain ⟨i, hi_lt, hi_ne, hpow⟩ :=
    exists_pow_eq_of_orderOf_eq_prime hq halpha hbeta
  have hnotdvd : ¬ q ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi_ne) hi_lt
  have hcopqi : q.Coprime i := hq.coprime_iff_not_dvd.mpr hnotdvd
  have hcopq2i : (q ^ 2).Coprime i := hcopqi.pow_left 2
  have hcardcop : (Nat.card (cyclicZMod (q ^ 2))).Coprime i := by
    rw [natCard_cyclicZMod]
    exact hcopq2i
  let σ : MulAut (cyclicZMod (q ^ 2)) := powerAutOfCoprime _ i hcardcop
  have hcomp : ψ = φ.comp σ := by
    apply hom_cyclicZMod_ext (pow_ne_zero 2 hq.ne_zero)
    calc
      ψ (cyclicZModGen (q ^ 2)) = beta := rfl
      _ = alpha ^ i := hpow.symm
      _ = φ ((cyclicZModGen (q ^ 2)) ^ i) := by
          have hmap := map_pow φ (cyclicZModGen (q ^ 2)) i
          change alpha ^ i = φ ((cyclicZModGen (q ^ 2)) ^ i)
          rw [← hmap]
      _ = (φ.comp σ) (cyclicZModGen (q ^ 2)) := rfl
  have hcompat : ∀ g : cyclicZMod (q ^ 2),
      (ψ g).trans (MulEquiv.refl (cyclicZMod p)) =
        (MulEquiv.refl (cyclicZMod p)).trans (φ (σ g)) := by
    intro g
    have hpoint : ψ g = φ (σ g) := by
      rw [hcomp]
      rfl
    rw [hpoint]
    rfl
  exact ⟨(SemidirectProduct.congr (MulEquiv.refl (cyclicZMod p)) σ hcompat).symm⟩

end PsiQ2
