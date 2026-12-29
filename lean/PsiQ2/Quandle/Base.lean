import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Order.Atoms
import Mathlib.Order.Atoms.Finite

open Equiv Finset
open scoped commutatorElement

namespace PsiQ2.Quandle

/-! ## Definitions -/

/-- A finite quandle given by its translations `R a : b ↦ a ▷ b`. -/
structure Qdl (Q : Type) where
  R : Q → Perm Q
  idem : ∀ a, R a a = a
  dist : ∀ a b, R (R a b) = R a * R b * (R a)⁻¹

variable {Q : Type}

def Qdl.Inn (X : Qdl Q) : Subgroup (Perm Q) := Subgroup.closure (Set.range X.R)

def Qdl.Connected (X : Qdl Q) : Prop := ∀ a b, ∃ g ∈ X.Inn, g a = b

/-- number of points moved by the translation `R a` -/
def Qdl.s [Fintype Q] [DecidableEq Q] (X : Qdl Q) (a : Q) : ℕ := (X.R a).support.card

/-- the bound `n ≤ (s+2)(s+4)/8` -/
def Bnd (n s : ℕ) : Prop := 8 * n ≤ (s + 2) * (s + 4)

/-! ## arithmetic -/

lemma bnd_affine {n : ℕ} (h : 3 ≤ n) : Bnd n (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold Bnd
  simp only [Nat.add_sub_cancel]
  have hk : 2 ≤ k := by omega
  nlinarith

lemma bnd_block {b m s s' : ℕ} (hb : 2 ≤ b) (hs' : 2 ≤ s') (hm : Bnd m s')
    (hs : b * s' ≤ s) : Bnd (m * b) s := by
  unfold Bnd at *
  have h1 : b * ((s' + 2) * (s' + 4)) ≤ (b * s' + 2) * (b * s' + 4) := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, s' = d + 2 := ⟨s' - 2, by omega⟩
    nlinarith [Nat.zero_le (c * d), Nat.zero_le (c * c * d), Nat.zero_le (c * d * d),
      Nat.zero_le (c * c * d * d)]
  have h2 : (b * s' + 2) * (b * s' + 4) ≤ (s + 2) * (s + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 := Nat.mul_le_mul_left b hm
  calc 8 * (m * b) = b * (8 * m) := by ring
    _ ≤ _ := h3.trans (h1.trans h2)

lemma bnd_third {n s : ℕ} (h : n ≤ 3 * s) (hs : 18 ≤ s) : Bnd n s := by
  unfold Bnd; nlinarith

lemma bnd_fivehalves {n s : ℕ} (h : 2 * n ≤ 5 * s) (hs : 14 ≤ s) : 8 * n < (s + 2) * (s + 4) := by
  nlinarith

lemma bnd_cover {n s l : ℕ} (hl : 1 ≤ l) (h : n ≤ (l - 1) * s) (hn : 8 * (l - 1) ^ 2 ≤ n) :
    Bnd n s := by
  unfold Bnd
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h hn
  have h1 : n * n ≤ (k * s) * (k * s) := Nat.mul_le_mul h h
  have h2 : 8 * k ^ 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have h3 : k ^ 2 * (8 * n) ≤ k ^ 2 * (s * s) := by
    calc k ^ 2 * (8 * n) = 8 * k ^ 2 * n := by ring
      _ ≤ (k * s) * (k * s) := h2.trans h1
      _ = k ^ 2 * (s * s) := by ring
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp at h; subst h; simp
  · have h4 := Nat.le_of_mul_le_mul_left h3 (pow_pos hk 2)
    nlinarith

/-! ## translations -/

lemma R_conj (X : Qdl Q) {g : Perm Q} (hg : g ∈ X.Inn) : ∀ a, X.R (g a) = g * X.R a * g⁻¹ := by
  unfold Qdl.Inn at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact fun a => X.dist b a
  | one => simp
  | mul x y _ _ hx hy =>
    intro a
    rw [Perm.mul_apply, hx, hy]; group
  | inv x _ hx =>
    intro a
    have h := hx (x⁻¹ a)
    rw [Perm.coe_inv, Equiv.apply_symm_apply] at h
    rw [Perm.coe_inv] at *
    rw [h]; group

lemma s_const [Fintype Q] [DecidableEq Q] (X : Qdl Q) (hc : X.Connected) (a b : Q) :
    X.s a = X.s b := by
  obtain ⟨g, hg, rfl⟩ := hc a b
  unfold Qdl.s
  rw [R_conj X hg, Perm.card_support_conj]

/-- A connected quandle with more than one point has `s ≥ 2`. -/
lemma two_le_s [Fintype Q] [DecidableEq Q] (X : Qdl Q) (hc : X.Connected)
    (hQ : 1 < Fintype.card Q) (a : Q) : 2 ≤ X.s a := by
  apply Perm.two_le_card_support_of_ne_one
  intro h
  have hall : ∀ b, X.R b = 1 := by
    intro b
    obtain ⟨g, hg, rfl⟩ := hc a b
    rw [R_conj X hg, h]; group
  have hbot : X.Inn = ⊥ := by
    unfold Qdl.Inn
    rw [Subgroup.closure_eq_bot_iff]
    rintro _ ⟨b, rfl⟩
    exact hall b
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card hQ
  obtain ⟨g, hg, hgx⟩ := hc x y
  rw [hbot, Subgroup.mem_bot] at hg
  subst hg
  exact hxy (by simpa using hgx)

/-! ## quotients -/

def IsHom {Q' : Type} (X : Qdl Q) (Y : Qdl Q') (f : Q → Q') : Prop :=
  ∀ a b, f (X.R a b) = Y.R (f a) (f b)

/-- no quotient quandle with strictly between `1` and `|Q|` elements -/
def IsSimpleQdl [Fintype Q] (X : Qdl Q) : Prop :=
  ¬ ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (Y : Qdl Q') (f : Q → Q'),
    Function.Surjective f ∧ IsHom X Y f ∧ 1 < Fintype.card Q' ∧ Fintype.card Q' < Fintype.card Q

lemma hom_inn {Q' : Type} {X : Qdl Q} {Y : Qdl Q'} {f : Q → Q'} (hf : IsHom X Y f)
    {g : Perm Q} (hg : g ∈ X.Inn) : ∃ h ∈ Y.Inn, ∀ x, f (g x) = h (f x) := by
  unfold Qdl.Inn at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact ⟨Y.R (f b), Subgroup.subset_closure ⟨_, rfl⟩, fun x => hf b x⟩
  | one => exact ⟨1, one_mem _, fun _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨h1, m1, e1⟩ := hx
    obtain ⟨h2, m2, e2⟩ := hy
    exact ⟨h1 * h2, mul_mem m1 m2, fun z => by simp [Perm.mul_apply, e1, e2]⟩
  | inv x _ hx =>
    obtain ⟨h, m, e⟩ := hx
    refine ⟨h⁻¹, inv_mem m, fun z => ?_⟩
    have := e (x⁻¹ z)
    rw [Perm.coe_inv x, Equiv.apply_symm_apply] at this
    rw [Perm.coe_inv x, this, Perm.coe_inv h, Equiv.symm_apply_apply]

lemma hom_connected {Q' : Type} {X : Qdl Q} {Y : Qdl Q'} {f : Q → Q'} (hf : IsHom X Y f)
    (hs : Function.Surjective f) (hc : X.Connected) : Y.Connected := by
  intro a b
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  obtain ⟨g, hg, rfl⟩ := hc a b
  obtain ⟨h, hh, e⟩ := hom_inn hf hg
  exact ⟨h, hh, (e a).symm⟩

/-- all fibres of a quotient of a connected quandle have the same size -/
lemma fibre_card {Q' : Type} [Fintype Q] [DecidableEq Q'] {X : Qdl Q} {Y : Qdl Q'} {f : Q → Q'}
    (hf : IsHom X Y f) (hc : X.Connected) (a b : Q) :
    (univ.filter fun x => f x = f a).card = (univ.filter fun x => f x = f b).card := by
  have key : ∀ a b : Q, (univ.filter fun x => f x = f a).card
      ≤ (univ.filter fun x => f x = f b).card := by
    intro a b
    obtain ⟨g, hg, rfl⟩ := hc a b
    obtain ⟨h, _, e⟩ := hom_inn hf hg
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      rw [e, e, hx]
    · exact g.injective.injOn
  exact le_antisymm (key a b) (key b a)

lemma quotient_step {Q' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    {X : Qdl Q} {Y : Qdl Q'} {f : Q → Q'} (hf : IsHom X Y f) (hs : Function.Surjective f)
    (hc : X.Connected) (a : Q) :
    ∃ b, Fintype.card Q = Fintype.card Q' * b ∧ b * Y.s (f a) ≤ X.s a := by
  set b := (univ.filter fun x => f x = f a).card with hb
  have hfib : ∀ y : Q', (univ.filter fun x => f x = y).card = b := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact fibre_card hf hc x a
  have hpre : ∀ S : Finset Q', (univ.filter fun x => f x ∈ S).card = S.card * b := by
    intro S
    rw [card_eq_sum_card_fiberwise (f := f) (t := S)]
    · rw [sum_const_nat (m := b)]
      intro y hy
      rw [← hfib y, filter_filter]
      congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [h]; exact hy
    · intro x hx; simpa using hx
  refine ⟨b, ?_, ?_⟩
  · have := hpre univ
    simpa using this
  · unfold Qdl.s
    rw [Nat.mul_comm, ← hpre (Y.R (f a)).support]
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_univ, true_and, Perm.mem_support] at hx ⊢
    intro h
    exact hx (by rw [← hf a x, h])

/-! ## affine quandles -/

lemma affine_case {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]
    (X : Qdl Q) (hc : X.Connected) (T : A ≃+ A) (e : Q ≃ A)
    (he : ∀ a b, e (X.R a b) = e a - T (e a) + T (e b)) (a : Q) :
    X.s a = Fintype.card Q - 1 := by
  let U : A →+ A := AddMonoidHom.id A - T.toAddMonoidHom
  have hU : ∀ x, U x = x - T x := fun _ => rfl
  have key : ∀ g ∈ X.Inn, ∀ x, e (g x) - e x ∈ U.range := by
    intro g hg
    unfold Qdl.Inn at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨b, rfl⟩ := hg
      intro x
      refine ⟨e b - e x, ?_⟩
      rw [he, hU, map_sub]; abel
    | one => intro x; simp
    | mul g h _ _ hg hh =>
      intro x
      have := add_mem (hg (h x)) (hh x)
      rwa [sub_add_sub_cancel] at this
    | inv g _ hg =>
      intro x
      have := neg_mem (hg (g⁻¹ x))
      rw [Perm.coe_inv g, Equiv.apply_symm_apply, neg_sub] at this
      exact this
  have hsur : Function.Surjective U := by
    intro y
    obtain ⟨g, hg, h⟩ := hc (e.symm 0) (e.symm y)
    have := key g hg (e.symm 0)
    rw [h] at this
    simpa using this
  have hinj : Function.Injective U := Finite.injective_iff_surjective.2 hsur
  have hsupp : (X.R a).support = univ.erase a := by
    ext b
    simp only [Perm.mem_support, mem_erase, mem_univ, and_true]
    constructor
    · intro h hab; subst hab; exact h (X.idem _)
    · intro hab h
      apply hab
      have h1 := congrArg e h
      rw [he] at h1
      have h2 : U (e a) = U (e b) := by
        rw [hU, hU]
        rw [← sub_eq_zero] at h1 ⊢
        rw [← h1]; abel
      exact (e.injective (hinj h2)).symm
  unfold Qdl.s
  rw [hsupp, card_erase_of_mem (mem_univ _), card_univ]

/-! ## the involution lemma -/

lemma involution_lemma {L : Type} [Group L] [Fintype L] [DecidableEq L]
    (hsub : ∀ H : Subgroup L, H ≠ ⊤ → 5 * Nat.card H ≤ Fintype.card L)
    (x : L) (hx : x ∉ Subgroup.center L) :
    5 * (univ.filter fun a : L => a * a = 1).card ≤ 3 * Fintype.card L := by
  classical
  set I := univ.filter fun a : L => a * a = 1 with hI
  set J := I.image (fun a => x⁻¹ * a) with hJ
  have hJc : J.card = I.card := card_image_of_injective _ (mul_right_injective _)
  set C := Subgroup.centralizer ({x} : Set L) with hC
  have hCtop : C ≠ ⊤ := by
    intro h
    apply hx
    rw [Subgroup.mem_center_iff]
    intro g
    have : g ∈ C := h ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_singleton_iff.1 this)
  have hmem : ∀ a ∈ I ∩ J, a * a = 1 ∧ a * x * a = x⁻¹ := by
    intro a ha
    rw [mem_inter] at ha
    obtain ⟨h1, h2⟩ := ha
    have h1' : a * a = 1 := (mem_filter.1 h1).2
    obtain ⟨c, hc, rfl⟩ := mem_image.1 h2
    refine ⟨h1', ?_⟩
    have hc' : c * c = 1 := (mem_filter.1 hc).2
    have e1 : x * (x⁻¹ * c) = c := by group
    have e2 : (x⁻¹ * c) * x * (x⁻¹ * c) * x = 1 := by
      calc (x⁻¹ * c) * x * (x⁻¹ * c) * x = x⁻¹ * (c * c) * x := by group
        _ = 1 := by rw [hc']; group
    exact eq_inv_of_mul_eq_one_left e2
  have hle : (I ∩ J).card ≤ Nat.card C := by
    rcases (I ∩ J).eq_empty_or_nonempty with h | ⟨a0, ha0⟩
    · rw [h]; simp
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hcomm : ∀ a ∈ I ∩ J, a * a0 ∈ C := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := hmem a ha
      obtain ⟨hb1, hb2⟩ := hmem a0 ha0
      rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
      have h : a * x * a = a0 * x * a0 := by rw [ha2, hb2]
      have l1 : a * (a * x * a) * a0 = x * (a * a0) := by
        calc a * (a * x * a) * a0 = (a * a) * x * (a * a0) := by group
          _ = _ := by rw [ha1, one_mul]
      have l2 : a * (a0 * x * a0) * a0 = (a * a0) * x := by
        calc a * (a0 * x * a0) * a0 = (a * a0) * x * (a0 * a0) := by group
          _ = _ := by rw [hb1, mul_one]
      rw [← l2, ← h, l1]
    let φ : L → C := fun a => if h : a * a0 ∈ C then ⟨_, h⟩ else 1
    apply Finset.card_le_card_of_injOn φ (fun _ _ => mem_univ _)
    intro a ha b hb hab
    have ha' := hcomm a (by simpa using ha)
    have hb' := hcomm b (by simpa using hb)
    simp only [φ, dif_pos ha', dif_pos hb', Subtype.mk.injEq] at hab
    exact mul_right_cancel hab
  have h5 := hsub C hCtop
  have hu : (I ∪ J).card ≤ Fintype.card L := card_le_univ _
  have := card_union_add_card_inter I J
  omega

/-! ### the index hypothesis from simplicity -/

/-- a simple noncommutative group has no nontrivial homomorphism to `Perm (Fin 4)` -/
lemma no_hom_perm4 {L : Type} [Group L] [IsSimpleGroup L] (hnc : ∃ a b : L, a * b ≠ b * a)
    (φ : L →* Perm (Fin 4)) : φ = 1 := by
  by_contra hne
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases (inferInstance : φ.ker.Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exact absurd (MonoidHom.ker_eq_top_iff.1 h) hne
  have hperf : commutator L = ⊤ := by
    rcases (inferInstance : (commutator L).Normal).eq_bot_or_eq_top with h | h
    · obtain ⟨a, b, hab⟩ := hnc
      exfalso
      have : ⁅a, b⁆ ∈ commutator L :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact hab this
    · exact h
  have step : ∀ S : Finset (Perm (Fin 4)), (∀ x, φ x ∈ S) → ∀ T : Finset (Perm (Fin 4)),
      (∀ a ∈ S, ∀ b ∈ S, a * b * a⁻¹ * b⁻¹ ∈ T) → (1 : Perm (Fin 4)) ∈ T →
      (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) → (∀ a ∈ T, a⁻¹ ∈ T) → ∀ x, φ x ∈ T := by
    intro S hS T hcomm h1 hmul hinv x
    have hle : commutator L ≤
        { carrier := {x | φ x ∈ T}
          mul_mem' := fun ha hb => by simpa using hmul _ ha _ hb
          one_mem' := by simpa using h1
          inv_mem' := fun ha => by simpa using hinv _ ha : Subgroup L } := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      change φ ⁅a, b⁆ ∈ T
      rw [map_commutatorElement, commutatorElement_def]
      exact hcomm _ (hS a) _ (hS b)
    exact hle (hperf ▸ Subgroup.mem_top x)
  let A : Finset (Perm (Fin 4)) := univ.filter fun p => Perm.sign p = 1
  let V : Finset (Perm (Fin 4)) := A.filter fun p => p * p = 1
  have h1 : ∀ x, φ x ∈ A := step univ (fun _ => mem_univ _) A
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : ∀ x, φ x ∈ V := step A h1 V
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : ∀ x, φ x ∈ ({1} : Finset (Perm (Fin 4))) := step V h2 {1}
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  apply hne
  ext x : 1
  simpa using h3 x

lemma simple_index {L : Type} [Group L] [Finite L] [IsSimpleGroup L] (hnc : ∃ a b : L, a * b ≠ b * a)
    (H : Subgroup L) (hH : H ≠ ⊤) : 5 * Nat.card H ≤ Nat.card L := by
  have h5 : 5 ≤ H.index := by
    by_contra hlt
    push Not at hlt
    have : Finite (L ⧸ H) := inferInstance
    have := Fintype.ofFinite (L ⧸ H)
    have hc : Fintype.card (L ⧸ H) ≤ 4 := by
      rw [← Nat.card_eq_fintype_card]; exact Nat.le_of_lt_succ hlt
    have : Nonempty (L ⧸ H ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
    obtain ⟨ι⟩ := this
    classical
    let ρ : L →* Perm (L ⧸ H) := MulAction.toPermHom L (L ⧸ H)
    let ψ : Perm (L ⧸ H) →* Perm (Fin 4) :=
      Perm.extendDomainHom (Equiv.ofInjective ι ι.injective)
    have h1 := no_hom_perm4 hnc (ψ.comp ρ)
    have hψ : Function.Injective ψ := Perm.extendDomainHom_injective _
    apply hH
    rw [eq_top_iff]
    intro x _
    have hx : ψ (ρ x) = ψ 1 := by
      rw [map_one]
      exact DFunLike.congr_fun h1 x
    have := DFunLike.congr_fun (hψ hx) (QuotientGroup.mk 1)
    simp only [ρ, MulAction.toPermHom_apply, MulAction.toPerm_apply, Perm.coe_one, id_eq] at this
    change QuotientGroup.mk (x * 1) = QuotientGroup.mk 1 at this
    rw [mul_one, QuotientGroup.eq, mul_one] at this
    simpa using this
  calc 5 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ h5
    _ = Nat.card L := H.index_mul_card

/-! ## the case of t ≥ 2 simple factors -/

section Power

variable {L : Type} [Group L] {k : ℕ}

/-- `σ(n₀,…,n_{t-1}) = (τ n_{t-1}, n₀, …, n_{t-2})`, with `t = k+2`. -/
def sigma (tau : MulAut L) : MulAut (Fin (k+2) → L) where
  toFun n := Fin.cases (tau (n (Fin.last (k+1)))) (fun j => n j.castSucc)
  invFun m := Fin.lastCases (tau.symm (m 0)) (fun j => m j.succ)
  left_inv n := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv m := by
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp
  map_mul' a b := by
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp

@[simp] lemma sigma_zero (tau : MulAut L) (n : Fin (k+2) → L) :
    sigma tau n 0 = tau (n (Fin.last (k+1))) := rfl

@[simp] lemma sigma_succ (tau : MulAut L) (n : Fin (k+2) → L) (j : Fin (k+1)) :
    sigma tau n j.succ = n j.castSucc := rfl

def fixedSub (tau : MulAut L) : Subgroup (Fin (k+2) → L) :=
  MonoidHom.eqLocus (sigma (k := k) tau).toMonoidHom (MonoidHom.id _)

lemma mem_fixedSub (tau : MulAut L) (n : Fin (k+2) → L) :
    n ∈ fixedSub tau ↔ sigma tau n = n := Iff.rfl

lemma fixedSub_const (tau : MulAut L) {n : Fin (k+2) → L} (h : n ∈ fixedSub tau) :
    (∀ i, n i = n 0) ∧ tau (n 0) = n 0 := by
  rw [mem_fixedSub] at h
  have hc : ∀ i, n i = n 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have := congrFun h j.succ
      rw [sigma_succ] at this
      rw [← this, ih]
  refine ⟨hc, ?_⟩
  have := congrFun h 0
  rwa [sigma_zero, hc (Fin.last _)] at this

lemma card_fixedSub (tau : MulAut L) [Finite L] :
    Nat.card (fixedSub (k := k) tau) = Nat.card {a : L // tau a = a} := by
  apply Nat.card_congr
  refine
    { toFun := fun n => ⟨n.1 0, (fixedSub_const tau n.2).2⟩
      invFun := fun a => ⟨fun _ => a.1, ?_⟩
      left_inv := ?_
      right_inv := fun a => rfl }
  · rw [mem_fixedSub]
    funext i
    induction i using Fin.cases with
    | zero => simpa using a.2
    | succ j => simp
  · intro n
    apply Subtype.ext
    funext i
    exact ((fixedSub_const tau n.2).1 i).symm

/-- data of the non-affine, `t ≥ 2` kind: `Q` is the coset quandle `N/C`, `N = L^t`, `C = Fix σ` -/
def PowerData {Q : Type} (X : Qdl Q) : Prop :=
  ∃ (L : Type) (_ : Group L) (_ : Fintype L), IsSimpleGroup L ∧ (∃ a b : L, a * b ≠ b * a) ∧
    35 ≤ Fintype.card L ∧ ∃ (k : ℕ) (tau : MulAut L) (e : Q ≃ (Fin (k+2) → L) ⧸ fixedSub tau),
    ∀ a b n m, e a = QuotientGroup.mk n → e b = QuotientGroup.mk m →
      e (X.R a b) = QuotientGroup.mk (n * sigma tau (n⁻¹ * m))

lemma power_case {Q : Type} [Fintype Q] [DecidableEq Q] (X : Qdl Q) (hc : X.Connected)
    (h : PowerData X) (a : Q) : 8 * Fintype.card Q < (X.s a + 2) * (X.s a + 4) := by
  obtain ⟨L, _, _, hsimp, hnc, h60, k, tau, e, he⟩ := h
  classical
  let C : Subgroup (Fin (k+2) → L) := fixedSub tau
  have hC : C = fixedSub tau := rfl
  set a0 := e.symm (QuotientGroup.mk 1) with ha0
  rw [s_const X hc a a0]
  -- fixed points
  set F : Finset Q := univ.filter fun b => X.R a0 b = b with hF
  have hs : X.s a0 + F.card = Fintype.card Q := by
    unfold Qdl.s
    rw [Nat.add_comm, ← card_univ]
    exact card_filter_add_card_filter_not (s := univ) (fun b => X.R a0 b = b)
  have hQ : Fintype.card Q * Nat.card C = Fintype.card L ^ (k+2) := by
    rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, ← Subgroup.card_eq_card_quotient_mul_card_subgroup,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  set S : Finset (Fin (k+2) → L) := univ.filter fun m => m⁻¹ * sigma tau m ∈ C with hS
  have hSF : S.card = Nat.card C * F.card := by
    let T : Set ((Fin (k+2) → L) ⧸ C) := {q | X.R a0 (e.symm q) = e.symm q}
    have h1 := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet C T)
    rw [Nat.card_prod] at h1
    have h2 : Nat.card T = F.card := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquiv e.symm (fun q => ?_))
      simp [T, hF]
    have h3 : Nat.card ((QuotientGroup.mk : _ → (Fin (k+2) → L) ⧸ C) ⁻¹' T) = S.card := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight (fun m => ?_))
      have hR : e (X.R a0 (e.symm (QuotientGroup.mk m))) = QuotientGroup.mk (sigma tau m) := by
        have := he a0 (e.symm (QuotientGroup.mk m)) 1 m (by simp [ha0]) (by simp)
        simpa using this
      simp only [Set.mem_preimage, T, Set.mem_setOf_eq, hS, mem_filter, mem_univ, true_and]
      rw [← e.injective.eq_iff, hR, Equiv.apply_symm_apply, eq_comm, QuotientGroup.eq]
    rw [← h3, h1, h2]
  have hCpos : 0 < Nat.card C := Nat.card_pos
  have h1L : 1 ≤ Fintype.card L := by omega
  -- general bound on the number of fixed points
  have hFC : F.card ≤ Nat.card C := by
    have hle : S.card ≤ Nat.card C * Nat.card C := by
      have hsec : ∀ d : C, ∃ r : Fin (k+2) → L, ∀ m, m⁻¹ * sigma tau m = d.1 → m * r⁻¹ ∈ C := by
        intro d
        by_cases hd : ∃ r : Fin (k+2) → L, r⁻¹ * sigma tau r = d.1
        · obtain ⟨r, hr⟩ := hd
          refine ⟨r, fun m hm => ?_⟩
          rw [hC, mem_fixedSub, map_mul, map_inv]
          have hm' : sigma tau m = m * d.1 := by rw [← hm]; group
          have hr' : sigma tau r = r * d.1 := by rw [← hr]; group
          rw [hm', hr']; group
        · exact ⟨1, fun m hm => absurd ⟨m, hm⟩ hd⟩
      choose r hr using hsec
      let φ : (Fin (k+2) → L) → C × C := fun m =>
        if h : m⁻¹ * sigma tau m ∈ C then
          if h' : m * (r ⟨_, h⟩)⁻¹ ∈ C then (⟨_, h⟩, ⟨_, h'⟩) else 1
        else 1
      rw [Nat.card_eq_fintype_card, ← Fintype.card_prod, ← card_univ (α := C × C)]
      apply card_le_card_of_injOn φ (fun _ _ => mem_univ _)
      intro m hm m' hm' heq
      have h1 : m⁻¹ * sigma tau m ∈ C := by simpa [hS] using hm
      have h2 : m'⁻¹ * sigma tau m' ∈ C := by simpa [hS] using hm'
      have g1 : m * (r ⟨_, h1⟩)⁻¹ ∈ C := hr ⟨_, h1⟩ m rfl
      have g2 : m' * (r ⟨_, h2⟩)⁻¹ ∈ C := hr ⟨_, h2⟩ m' rfl
      simp only [φ, dif_pos h1, dif_pos h2, dif_pos g1, dif_pos g2, Prod.mk.injEq,
        Subtype.mk.injEq] at heq
      obtain ⟨e1, e2⟩ := heq
      have e3 : r ⟨_, h1⟩ = r ⟨_, h2⟩ := congrArg r (Subtype.ext e1)
      rw [e3] at e2
      exact mul_right_cancel e2
    rw [hSF] at hle
    exact Nat.le_of_mul_le_mul_left hle hCpos
  by_cases htau : tau = 1
  · have hCL : Nat.card C = Fintype.card L := by
      rw [hC, card_fixedSub, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun x => by simp [htau]))
    have hQ' : Fintype.card Q = Fintype.card L ^ (k+1) := by
      rw [hCL, pow_succ] at hQ
      exact Nat.eq_of_mul_eq_mul_right (by omega) hQ
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have hinv := involution_lemma (L := L) (fun H hH => by
        have := simple_index hnc H hH
        rwa [Nat.card_eq_fintype_card (α := L)] at this)
      obtain ⟨x, hx⟩ : ∃ x : L, x ∉ Subgroup.center L := by
        obtain ⟨u, v, huv⟩ := hnc
        exact ⟨v, fun h => huv (Subgroup.mem_center_iff.1 h u)⟩
      have h5 := hinv x hx
      set I := univ.filter fun u : L => u * u = 1 with hI
      have hFI : F.card ≤ I.card := by
        have hle : S.card ≤ I.card * Fintype.card L := by
          rw [← card_univ (α := L), ← card_product]
          apply card_le_card_of_injOn (fun m => (m 0 * (m 1)⁻¹, m 1))
          · intro m hm
            have h1 : m⁻¹ * sigma tau m ∈ C := by simpa [hS] using hm
            have h2 := (fixedSub_const tau h1).1 1
            have s1 : sigma tau m 1 = m 0 := sigma_succ tau m 0
            have s0 : sigma tau m 0 = m 1 := by
              rw [sigma_zero, htau]; rfl
            simp only [Pi.mul_apply, Pi.inv_apply, s0, s1] at h2
            simp only [hI, coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
              Set.mem_setOf_eq, Set.mem_univ, and_true]
            calc m 0 * (m 1)⁻¹ * (m 0 * (m 1)⁻¹)
                = m 0 * ((m 1)⁻¹ * m 0) * (m 1)⁻¹ := by group
              _ = m 0 * ((m 0)⁻¹ * m 1) * (m 1)⁻¹ := by rw [h2]
              _ = 1 := by group
          · intro m _ m' _ h
            simp only [Prod.mk.injEq] at h
            obtain ⟨h0, h1⟩ := h
            rw [h1] at h0
            funext i
            fin_cases i
            · exact mul_right_cancel h0
            · exact h1
        rw [hSF, hCL, Nat.mul_comm] at hle
        exact Nat.le_of_mul_le_mul_right hle (by omega)
      rw [zero_add, pow_one] at hQ'
      apply bnd_fivehalves <;> omega
    · have hbig : Fintype.card L * Fintype.card L ≤ Fintype.card Q := by
        rw [hQ', ← pow_two]
        exact Nat.pow_le_pow_right h1L (by omega)
      have hF' : F.card * 35 ≤ Fintype.card Q :=
        le_trans (Nat.mul_le_mul (hCL ▸ hFC) h60) hbig
      have : 1225 ≤ Fintype.card Q := le_trans (Nat.mul_le_mul h60 h60) hbig
      apply bnd_fivehalves <;> omega
  · have h5C : 5 * Nat.card C ≤ Fintype.card L := by
      set H : Subgroup L := MonoidHom.eqLocus tau.toMonoidHom (MonoidHom.id L) with hH
      have hHtop : H ≠ ⊤ := by
        intro h
        apply htau
        ext x
        have : x ∈ H := h ▸ Subgroup.mem_top x
        exact this
      have := simple_index hnc H hHtop
      rw [hC, card_fixedSub]
      rwa [Nat.card_eq_fintype_card (α := L)] at this
    have h25 : 25 * Nat.card C ≤ Fintype.card Q := by
      have h1 : (5 * Nat.card C) * (5 * Nat.card C) ≤ Fintype.card Q * Nat.card C := by
        rw [hQ]
        calc (5 * Nat.card C) * (5 * Nat.card C) ≤ Fintype.card L * Fintype.card L :=
              Nat.mul_le_mul h5C h5C
          _ = Fintype.card L ^ 2 := (pow_two _).symm
          _ ≤ Fintype.card L ^ (k+2) := Nat.pow_le_pow_right h1L (by omega)
      have h2 : (25 * Nat.card C) * Nat.card C ≤ Fintype.card Q * Nat.card C := by
        calc (25 * Nat.card C) * Nat.card C = (5 * Nat.card C) * (5 * Nat.card C) := by ring
          _ ≤ _ := h1
      exact Nat.le_of_mul_le_mul_right h2 hCpos
    apply bnd_fivehalves <;> omega

end Power

/-! ## conjugacy classes -/

section Classes

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- the conjugacy class of `z` -/
noncomputable def D (z : G) : Finset G := by
  classical exact univ.filter fun x => IsConj z x

/-- the elements of the class of `z` not commuting with `w` -/
noncomputable def mv (z w : G) : Finset G := (D z).filter fun y => w * y ≠ y * w

lemma mem_D {z x : G} : x ∈ D z ↔ IsConj z x := by
  classical simp [D]

lemma conj_mem_D {z x : G} (h : x ∈ D z) (g : G) : g * x * g⁻¹ ∈ D z := by
  rw [mem_D] at *
  exact h.trans (isConj_iff.2 ⟨g, rfl⟩)

lemma mv_card_conj (z w g : G) : (mv z (g * w * g⁻¹)).card = (mv z w).card := by
  have key : ∀ (g w : G), (mv z w).card ≤ (mv z (g * w * g⁻¹)).card := by
    intro g w
    apply card_le_card_of_injOn (fun y => g * y * g⁻¹)
    · intro y hy
      simp only [mv, coe_filter, Set.mem_setOf_eq] at hy ⊢
      refine ⟨conj_mem_D hy.1 g, fun h => hy.2 ?_⟩
      have h' : g * (w * y) * g⁻¹ = g * (y * w) * g⁻¹ := by
        calc g * (w * y) * g⁻¹ = (g * w * g⁻¹) * (g * y * g⁻¹) := by group
          _ = (g * y * g⁻¹) * (g * w * g⁻¹) := h
          _ = _ := by group
      exact mul_left_cancel (mul_right_cancel h')
    · intro a _ b _ h
      exact mul_left_cancel (mul_right_cancel h)
  apply le_antisymm
  · have := key g⁻¹ (g * w * g⁻¹)
    have e : g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w := by group
    rwa [e] at this
  · exact key g w

/-! ### covering -/

/-- every irredundant generating set of `G` has at most `k` elements -/
def GenBound (G : Type) [Group G] [DecidableEq G] (k : ℕ) : Prop :=
  ∀ Y : Finset G, Subgroup.closure (Y : Set G) = ⊤ →
    (∀ x ∈ Y, Subgroup.closure ((Y.erase x : Finset G) : Set G) ≠ ⊤) → Y.card ≤ k

lemma covering (z : G) (hz : z ≠ 1) (hgen : Subgroup.closure (conjugatesOf z) = ⊤)
    (hZ : Subgroup.center G = ⊥) (k : ℕ) (hk : GenBound G k) :
    (D z).card ≤ k * (mv z z).card := by
  classical
  set P := (D z).powerset.filter fun Y : Finset G => Subgroup.closure (Y : Set G) = ⊤ with hP
  have hne : P.Nonempty := by
    refine ⟨D z, ?_⟩
    rw [hP, mem_filter, mem_powerset]
    refine ⟨Subset.refl _, ?_⟩
    have : (D z : Set G) = conjugatesOf z := by
      ext x; simp [mem_D, conjugatesOf]
    rw [this, hgen]
  obtain ⟨Y, hY, hmin⟩ := P.exists_min_image card hne
  rw [hP, mem_filter, mem_powerset] at hY
  obtain ⟨hsub, htop⟩ := hY
  have hcard : Y.card ≤ k := by
    apply hk Y htop
    intro x hx h
    have : Y.erase x ∈ P := by
      rw [hP, mem_filter, mem_powerset]
      exact ⟨(erase_subset _ _).trans hsub, h⟩
    have h1 := hmin _ this
    have h2 := card_erase_lt_of_mem hx
    omega
  have hcov : D z ⊆ Y.biUnion fun x => mv z x := by
    intro y hy
    rw [mem_biUnion]
    by_contra h
    push Not at h
    have hcomm : ∀ x ∈ Y, x * y = y * x := by
      intro x hx
      by_contra hc
      exact h x hx (by rw [mv, mem_filter]; exact ⟨hy, hc⟩)
    have hyZ : y ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ Subgroup.closure (Y : Set G) := htop ▸ Subgroup.mem_top g
      have hle : Subgroup.closure (Y : Set G) ≤ Subgroup.centralizer {y} := by
        rw [Subgroup.closure_le]
        intro x hx
        exact Subgroup.mem_centralizer_singleton_iff.2 (hcomm x hx)
      exact Subgroup.mem_centralizer_singleton_iff.1 (hle hg)
    rw [hZ, Subgroup.mem_bot] at hyZ
    subst hyZ
    rw [mem_D, isConj_one_left] at hy
    exact hz hy
  have hmv : ∀ x ∈ Y, (mv z x).card = (mv z z).card := by
    intro x hx
    obtain ⟨g, hg⟩ := isConj_iff.1 (mem_D.1 (hsub hx))
    rw [← hg, mv_card_conj]
  calc (D z).card ≤ (Y.biUnion fun x => mv z x).card := card_le_card hcov
    _ ≤ ∑ x ∈ Y, (mv z x).card := card_biUnion_le
    _ = Y.card * (mv z z).card := sum_const_nat hmv
    _ ≤ k * (mv z z).card := Nat.mul_le_mul_right _ hcard

/-! ### the fibre inequality -/

lemma card_conj_preimage (z : G) (S : Finset G) (hS : S ⊆ D z) :
    (univ.filter fun g : G => g * z * g⁻¹ ∈ S).card
      = S.card * Nat.card (Subgroup.centralizer ({z} : Set G)) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun g => g * z * g⁻¹) (t := S)]
  · apply sum_const_nat
    intro x hx
    obtain ⟨g0, hg0⟩ := isConj_iff.1 (mem_D.1 (hS hx))
    rw [filter_filter, Nat.card_eq_fintype_card, ← card_univ]
    symm
    refine card_bij (fun c _ => g0 * c.1) ?_ ?_ ?_
    · intro c _
      have hc := Subgroup.mem_centralizer_singleton_iff.1 c.2
      have h : g0 * c.1 * z * (g0 * c.1)⁻¹ = x := by
        rw [← hg0]
        calc g0 * c.1 * z * (g0 * c.1)⁻¹ = g0 * (c.1 * z) * c.1⁻¹ * g0⁻¹ := by group
          _ = g0 * z * g0⁻¹ := by rw [hc]; group
      simp only [mem_filter, mem_univ, true_and, h]
      exact ⟨hx, trivial⟩
    · intro a _ b _ h
      exact Subtype.ext (mul_left_cancel h)
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      have hm : g0⁻¹ * g ∈ Subgroup.centralizer ({z} : Set G) := by
        rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
        have h : g * z * g⁻¹ = g0 * z * g0⁻¹ := by rw [hg.2, hg0]
        calc g0⁻¹ * g * z = g0⁻¹ * (g * z * g⁻¹) * g := by group
          _ = z * (g0⁻¹ * g) := by rw [h]; group
      exact ⟨⟨_, hm⟩, mem_univ _, by simp⟩
  · intro g hg
    simpa using hg

lemma card_D_mul (z : G) :
    (D z).card * Nat.card (Subgroup.centralizer ({z} : Set G)) = Nat.card G := by
  rw [← card_conj_preimage z (D z) (Subset.refl _), Nat.card_eq_fintype_card, ← card_univ]
  congr 1
  rw [filter_true_of_mem]
  intro g _
  exact conj_mem_D (mem_D.2 (IsConj.refl z)) g

lemma fibre_ineq (z : G) (M : Subgroup G) (hCM : Subgroup.centralizer ({z} : Set G) ≤ M)
    (hM : M.index ≤ 3 * Nat.card {q : G ⧸ M // z • q ≠ q}) :
    (D z).card ≤ 3 * (mv z z).card := by
  classical
  set C := Subgroup.centralizer ({z} : Set G) with hC
  set T : Set (G ⧸ M) := {q | z • q ≠ q} with hT
  have h1 := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet M T)
  rw [Nat.card_prod] at h1
  have h2 : (univ.filter fun g : G => z • (QuotientGroup.mk g : G ⧸ M) ≠ QuotientGroup.mk g).card
      = Nat.card M * Nat.card T := by
    rw [← h1, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => by
      simp only [mem_filter, mem_univ, true_and]; rfl))
  have h3 : (univ.filter fun g : G => z • (QuotientGroup.mk g : G ⧸ M) ≠ QuotientGroup.mk g)
      ⊆ univ.filter fun g : G => g * z * g⁻¹ ∈ mv z z := by
    intro g hg
    simp only [mem_filter, mem_univ, true_and, mv] at hg ⊢
    refine ⟨conj_mem_D (mem_D.2 (IsConj.refl z)) g, fun h => hg ?_⟩
    have hmem : g⁻¹ * z * g ∈ C := by
      rw [hC, Subgroup.mem_centralizer_singleton_iff]
      calc g⁻¹ * z * g * z = g⁻¹ * (z * (g * z * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * z * g⁻¹) * z) * g := by rw [h]
        _ = z * (g⁻¹ * z * g) := by group
    change (QuotientGroup.mk (z * g) : G ⧸ M) = QuotientGroup.mk g
    rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
    exact hCM hmem
  have h4 := card_le_card h3
  rw [h2, card_conj_preimage z (mv z z) (filter_subset _ _)] at h4
  have h5 := card_D_mul z
  have h6 : M.index * Nat.card M = Nat.card G := M.index_mul_card
  have h7 : (D z).card * Nat.card C ≤ (3 * (mv z z).card) * Nat.card C := by
    calc (D z).card * Nat.card C = M.index * Nat.card M := by rw [h5, h6]
      _ ≤ 3 * Nat.card T * Nat.card M := Nat.mul_le_mul_right _ hM
      _ = 3 * (Nat.card M * Nat.card T) := by ring
      _ ≤ 3 * ((mv z z).card * Nat.card C) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h7 Nat.card_pos

end Classes

/-! ## transpositions -/

section Swaps

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable instance : DecidablePred (fun a : Perm α => a.IsSwap) := Classical.decPred _

lemma swap_eq_of_support {a b : Perm α} (ha : a.IsSwap) (hb : b.IsSwap)
    (h : a.support = b.support) : a = b := by
  obtain ⟨x, y, hxy, rfl⟩ := ha
  obtain ⟨u, v, huv, rfl⟩ := hb
  rw [Perm.support_swap hxy, Perm.support_swap huv] at h
  have hx : x = u ∨ x = v := by
    have : x ∈ ({u, v} : Finset α) := h ▸ mem_insert_self _ _
    simpa using this
  have hy : y = u ∨ y = v := by
    have : y ∈ ({u, v} : Finset α) := h ▸ (by simp)
    simpa using this
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact swap_comm _ _
  · exact absurd rfl hxy

lemma isSwap_conj {a : Perm α} (ha : a.IsSwap) (g : Perm α) : (g * a * g⁻¹).IsSwap := by
  rw [← Perm.card_support_eq_two] at *
  rwa [Perm.card_support_conj]

lemma swaps_image_support :
    (univ.filter fun a : Perm α => a.IsSwap).image Perm.support = univ.powersetCard 2 := by
  ext t
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact Perm.card_support_eq_two.2 ha
  · intro ht
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 ht
    exact ⟨swap x y, ⟨x, y, hxy, rfl⟩, Perm.support_swap hxy⟩

lemma card_swaps :
    (univ.filter fun a : Perm α => a.IsSwap).card = (Fintype.card α).choose 2 := by
  rw [← card_univ (α := α), ← card_powersetCard, ← swaps_image_support, card_image_of_injOn]
  intro a ha b hb h
  exact swap_eq_of_support (by simpa using ha) (by simpa using hb) h

lemma card_swaps_moved (x y : α) (hxy : x ≠ y) :
    ((univ.filter fun a : Perm α => a.IsSwap).filter
      fun b => swap x y * b ≠ b * swap x y).card = 2 * (Fintype.card α - 2) := by
  set W : Finset α := univ \ {x, y} with hW
  have hWc : W.card = Fintype.card α - 2 := by
    rw [hW, card_sdiff_of_subset (subset_univ _), card_univ, card_pair hxy]
  have himg : ((univ.filter fun a : Perm α => a.IsSwap).filter
      fun b => swap x y * b ≠ b * swap x y)
      = (({x, y} : Finset α) ×ˢ W).image (fun p => swap p.1 p.2) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, hW, mem_sdiff,
      mem_insert, mem_singleton, Prod.exists]
    constructor
    · rintro ⟨⟨u, v, huv, rfl⟩, h⟩
      by_cases hu : u = x ∨ u = y
      · by_cases hv : v = x ∨ v = y
        · exfalso
          apply h
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · rfl
          · rw [swap_comm v u]
          · exact absurd rfl huv
        · exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
      · by_cases hv : v = x ∨ v = y
        · exact ⟨v, u, ⟨hv, hu⟩, swap_comm _ _⟩
        · exfalso
          apply h
          have hux : u ≠ x := fun e => hu (Or.inl e)
          have huy : u ≠ y := fun e => hu (Or.inr e)
          have hvx : v ≠ x := fun e => hv (Or.inl e)
          have hvy : v ≠ y := fun e => hv (Or.inr e)
          have hd : Perm.Disjoint (swap x y) (swap u v) := by
            intro z
            by_cases hz : z = u ∨ z = v
            · left
              rcases hz with rfl | rfl
              · exact swap_apply_of_ne_of_ne hux huy
              · exact swap_apply_of_ne_of_ne hvx hvy
            · right
              exact swap_apply_of_ne_of_ne (fun e => hz (Or.inl e)) (fun e => hz (Or.inr e))
          exact hd.commute.eq
    · rintro ⟨u, w, ⟨hu, hw⟩, rfl⟩
      have hwx : w ≠ x := fun e => hw (Or.inl e)
      have hwy : w ≠ y := fun e => hw (Or.inr e)
      have huw : u ≠ w := by
        rcases hu with rfl | rfl
        · exact hwx.symm
        · exact hwy.symm
      refine ⟨⟨u, w, huw, rfl⟩, fun h => ?_⟩
      have := DFunLike.congr_fun h w
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right,
        swap_apply_of_ne_of_ne hwx hwy, swap_apply_right] at this
      rcases hu with rfl | rfl
      · rw [swap_apply_left] at this; exact hxy this.symm
      · rw [swap_apply_right] at this; exact hxy this
  rw [himg, card_image_of_injOn, card_product, card_pair hxy, hWc]
  rintro ⟨u, w⟩ h ⟨u', w'⟩ h' e
  simp only [coe_product, Set.mem_prod, mem_coe, mem_insert, mem_singleton, hW, mem_sdiff,
    mem_univ, true_and] at h h'
  have huw : u ≠ w := fun e => h.2 (e ▸ h.1)
  have huw' : u' ≠ w' := fun e => h'.2 (e ▸ h'.1)
  have hsup := congrArg Perm.support e
  rw [Perm.support_swap huw, Perm.support_swap huw'] at hsup
  have hu : u = u' := by
    have : u ∈ ({u', w'} : Finset α) := hsup ▸ mem_insert_self _ _
    rcases mem_insert.1 this with r | r
    · exact r
    · rw [mem_singleton] at r
      exact absurd (r ▸ h.1) h'.2
  have hw : w = w' := by
    have : w ∈ ({u', w'} : Finset α) := hsup ▸ (by simp)
    rcases mem_insert.1 this with r | r
    · exact absurd (r ▸ h'.1) h.2
    · simpa using r
  rw [hu, hw]

lemma choose_two_bound (m : ℕ) (hm : 2 ≤ m) :
    8 * m.choose 2 = (2 * (m - 2) + 2) * (2 * (m - 2) + 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h : (k+2).choose 2 * 2 = (k+2) * (k+1) := by
    have e := Nat.add_one_mul_choose_eq (k+1) 1
    rw [Nat.choose_one_right] at e
    exact e.symm
  simp only [Nat.add_sub_cancel]
  calc 8 * (k+2).choose 2 = 4 * ((k+2).choose 2 * 2) := by ring
    _ = _ := by rw [h]; ring

/-- the quandle of transpositions of `Perm α` -/
def swapQdl (α : Type) [Fintype α] [DecidableEq α] : Qdl {a : Perm α // a.IsSwap} where
  R a :=
    { toFun := fun b => ⟨a.1 * b.1 * a.1⁻¹, isSwap_conj b.2 _⟩
      invFun := fun b => ⟨a.1⁻¹ * b.1 * a.1⁻¹⁻¹, isSwap_conj b.2 _⟩
      left_inv := fun b => Subtype.ext (by simp only; group)
      right_inv := fun b => Subtype.ext (by simp only; group) }
  idem a := Subtype.ext (by change a.1 * a.1 * a.1⁻¹ = a.1; group)
  dist a b := by
    ext1 c
    apply Subtype.ext
    change (a.1 * b.1 * a.1⁻¹) * c.1 * (a.1 * b.1 * a.1⁻¹)⁻¹
      = a.1 * (b.1 * (a.1⁻¹ * c.1 * a.1⁻¹⁻¹) * b.1⁻¹) * a.1⁻¹
    group

lemma swapQdl_connected : (swapQdl α).Connected := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  -- one translation moves `a` to `b` if the supports meet, two otherwise
  have step : ∀ (x y z : α) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z),
      ∃ g ∈ (swapQdl α).Inn, g ⟨swap x y, x, y, h1, rfl⟩ = ⟨swap x z, x, z, h2, rfl⟩ := by
    intro x y z h1 h2 h3
    refine ⟨(swapQdl α).R ⟨swap y z, y, z, h3, rfl⟩, Subgroup.subset_closure ⟨_, rfl⟩, ?_⟩
    apply Subtype.ext
    change swap y z * swap x y * (swap y z)⁻¹ = swap x z
    rw [← swap_apply_apply, swap_apply_of_ne_of_ne h1 h2, swap_apply_left]
  have go : ∀ (x y z : α) (h1 : x ≠ y) (h2 : x ≠ z),
      ∃ g ∈ (swapQdl α).Inn, g ⟨swap x y, x, y, h1, rfl⟩ = ⟨swap x z, x, z, h2, rfl⟩ := by
    intro x y z h1 h2
    by_cases h3 : y = z
    · subst h3
      exact ⟨1, one_mem _, rfl⟩
    · exact step x y z h1 h2 h3
  obtain ⟨x, y, hxy, rfl⟩ := ha
  obtain ⟨u, v, huv, rfl⟩ := hb
  by_cases hxu : x = u
  · subst hxu; exact go x y v hxy huv
  obtain ⟨g1, m1, e1⟩ := go x y u hxy hxu
  obtain ⟨g2, m2, e2⟩ := go u x v (Ne.symm hxu) huv
  have mid : (⟨swap x u, x, u, hxu, rfl⟩ : {a : Perm α // a.IsSwap})
      = ⟨swap u x, u, x, Ne.symm hxu, rfl⟩ := Subtype.ext (swap_comm _ _)
  exact ⟨g2 * g1, mul_mem m2 m1, by rw [Perm.mul_apply, e1, mid, e2]⟩

/-- The bound is attained by every quandle of transpositions -/
theorem swap_sharp (h : 2 ≤ Fintype.card α) (a : {a : Perm α // a.IsSwap}) :
    (swapQdl α).Connected ∧
    Fintype.card {a : Perm α // a.IsSwap} = (Fintype.card α).choose 2 ∧
    (swapQdl α).s a = 2 * (Fintype.card α - 2) ∧
    8 * Fintype.card {a : Perm α // a.IsSwap} = ((swapQdl α).s a + 2) * ((swapQdl α).s a + 4) := by
  have hn : Fintype.card {a : Perm α // a.IsSwap} = (Fintype.card α).choose 2 := by
    rw [Fintype.card_subtype, card_swaps]
  have hs : (swapQdl α).s a = 2 * (Fintype.card α - 2) := by
    obtain ⟨a, x, y, hxy, rfl⟩ := a
    rw [← card_swaps_moved x y hxy]
    unfold Qdl.s
    apply card_bij (fun b _ => b.1)
    · intro b hb
      rw [Perm.mem_support] at hb
      rw [mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, b.2⟩, fun h => hb (Subtype.ext ?_)⟩
      change swap x y * b.1 * (swap x y)⁻¹ = b.1
      rw [h]; group
    · intro b _ c _ h
      exact Subtype.ext h
    · intro b hb
      rw [mem_filter, mem_filter] at hb
      refine ⟨⟨b, hb.1.2⟩, ?_, rfl⟩
      rw [Perm.mem_support]
      intro h
      apply hb.2
      have h' : swap x y * b * (swap x y)⁻¹ = b := congrArg Subtype.val h
      calc swap x y * b = (swap x y * b * (swap x y)⁻¹) * swap x y := by group
        _ = _ := by rw [h']
  exact ⟨swapQdl_connected, hn, hs, by rw [hn, hs, choose_two_bound _ h]⟩

/-- the transposition case inside a group isomorphic to `Perm α` -/
lemma bnd_swap_class {G : Type} [Group G] [Fintype G] [DecidableEq G] (φ : G ≃* Perm α) (z : G)
    (hz : (φ z).IsSwap) : Bnd (D z).card (mv z z).card := by
  obtain ⟨x, y, hxy, h⟩ := hz
  have hD : (D z).image φ = univ.filter fun a : Perm α => a.IsSwap := by
    ext b
    simp only [mem_image, mem_D, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := isConj_iff.1 hw
      rw [map_mul, map_mul, map_inv]
      exact isSwap_conj (h ▸ ⟨x, y, hxy, rfl⟩) _
    · intro hb
      refine ⟨φ.symm b, ?_, φ.apply_symm_apply b⟩
      have hc : IsConj (φ z) b := by
        rw [Perm.isConj_iff_cycleType_eq, h]
        obtain ⟨u, v, huv, rfl⟩ := hb
        rw [(Perm.isCycle_swap hxy).cycleType, (Perm.isCycle_swap huv).cycleType,
          Perm.support_swap hxy, Perm.support_swap huv, card_pair hxy, card_pair huv]
      have := φ.symm.toMonoidHom.map_isConj hc
      simpa using this
  have hn : (D z).card = (Fintype.card α).choose 2 := by
    rw [← card_swaps, ← hD, card_image_of_injective _ φ.injective]
  have hs : (mv z z).card = 2 * (Fintype.card α - 2) := by
    rw [← card_swaps_moved x y hxy, ← hD, ← h, filter_image,
      card_image_of_injective _ φ.injective]
    unfold mv
    congr 1
    apply filter_congr
    intro w _
    rw [← map_mul, ← map_mul, Ne, Ne, φ.injective.eq_iff]
  have h2 : 2 ≤ Fintype.card α := by
    have := card_le_univ ({x, y} : Finset α)
    rwa [card_pair hxy] at this
  unfold Bnd
  rw [hn, hs, choose_two_bound _ h2]

end Swaps

end PsiQ2.Quandle
