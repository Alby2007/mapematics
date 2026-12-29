import PsiQ2.Quandle.Base
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.NoncommPiCoprod

open Equiv Finset
open scoped commutatorElement

namespace PsiQ2.Quandle

/-! ## isomorphism and the conclusions -/

def Iso {Q Q' : Type} (X : Qdl Q) (Y : Qdl Q') : Prop :=
  ∃ e : Q ≃ Q', ∀ a b, e (X.R a b) = Y.R (e a) (e b)

lemma cyc4_mem (g p : Perm (Fin 4)) (h : p.support.card = 4 ∧ p * p ≠ 1) :
    (g * p * g⁻¹).support.card = 4 ∧ (g * p * g⁻¹) * (g * p * g⁻¹) ≠ 1 := by
  refine ⟨by rw [Perm.card_support_conj]; exact h.1, fun h' => h.2 ?_⟩
  apply (conj_eq_one_iff (a := g) (b := p * p)).1
  rw [← h']; group

/-- the quandle of 4-cycles of `S_4` -/
def cyc4 : Qdl {p : Perm (Fin 4) // p.support.card = 4 ∧ p * p ≠ 1} where
  R a :=
    { toFun := fun b => ⟨a.1 * b.1 * a.1⁻¹, cyc4_mem _ _ b.2⟩
      invFun := fun b => ⟨a.1⁻¹ * b.1 * a.1⁻¹⁻¹, cyc4_mem _ _ b.2⟩
      left_inv := fun b => Subtype.ext (by simp only; group)
      right_inv := fun b => Subtype.ext (by simp only; group) }
  idem a := Subtype.ext (by change a.1 * a.1 * a.1⁻¹ = a.1; group)
  dist a b := by
    ext1 c
    apply Subtype.ext
    change (a.1 * b.1 * a.1⁻¹) * c.1 * (a.1 * b.1 * a.1⁻¹)⁻¹
      = a.1 * (b.1 * (a.1⁻¹ * c.1 * a.1⁻¹⁻¹) * b.1⁻¹) * a.1⁻¹
    group

/-- the equality cases -/
def Good {Q : Type} (X : Qdl Q) : Prop :=
  (∃ m, 3 ≤ m ∧ Iso X (swapQdl (Fin m))) ∨ Iso X cyc4

/-! ## a simple connected quandle is faithful -/

section Simple

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma R_mem (X : Qdl Q) (a : Q) : X.R a ∈ X.Inn := Subgroup.subset_closure ⟨a, rfl⟩

lemma faithful (X : Qdl Q) (hc : X.Connected) (hQ : 1 < Fintype.card Q) (hs : IsSimpleQdl X) :
    Function.Injective X.R := by
  classical
  let I := univ.image X.R
  have mem : ∀ a, X.R a ∈ I := fun a => mem_image_of_mem _ (mem_univ a)
  have cl : ∀ p q : I, p.1 * q.1 * p.1⁻¹ ∈ I := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    obtain ⟨a, _, rfl⟩ := mem_image.1 hp
    obtain ⟨b, _, rfl⟩ := mem_image.1 hq
    dsimp only
    rw [← X.dist]; exact mem _
  have cl' : ∀ p q : I, p.1⁻¹ * q.1 * p.1 ∈ I := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    obtain ⟨a, _, rfl⟩ := mem_image.1 hp
    obtain ⟨b, _, rfl⟩ := mem_image.1 hq
    have h := R_conj X (inv_mem (R_mem X a)) b
    rw [inv_inv] at h
    dsimp only
    rw [← h]; exact mem _
  let Y : Qdl I :=
    { R := fun p =>
        { toFun := fun q => ⟨_, cl p q⟩
          invFun := fun q => ⟨_, cl' p q⟩
          left_inv := fun q => Subtype.ext (by simp only; group)
          right_inv := fun q => Subtype.ext (by simp only; group) }
      idem := fun p => Subtype.ext (by change p.1 * p.1 * p.1⁻¹ = p.1; group)
      dist := fun a b => by
        ext1 c
        apply Subtype.ext
        change (a.1 * b.1 * a.1⁻¹) * c.1 * (a.1 * b.1 * a.1⁻¹)⁻¹
          = a.1 * (b.1 * (a.1⁻¹ * c.1 * a.1) * b.1⁻¹) * a.1⁻¹
        group }
  let f : Q → I := fun a => ⟨X.R a, mem a⟩
  have hf : IsHom X Y f := fun a b => Subtype.ext (X.dist a b)
  have hsur : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨a, _, rfl⟩ := mem_image.1 hp
    exact ⟨a, rfl⟩
  by_contra hinj
  have hlt : Fintype.card I < Fintype.card Q := by
    rcases lt_or_eq_of_le (Fintype.card_le_of_surjective f hsur) with h | h
    · exact h
    · exact absurd ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsur, h.symm⟩).1
        (fun hf' => hinj fun a b hab => hf' (Subtype.ext hab))
  have h1 : Fintype.card I ≤ 1 := by
    by_contra h
    exact hs ⟨I, inferInstance, inferInstance, Y, f, hsur, hf, by omega, hlt⟩
  rw [Fintype.card_le_one_iff] at h1
  obtain ⟨a0⟩ : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hall : ∀ b, X.R b = X.R a0 := fun b => congrArg Subtype.val (h1 (f b) (f a0))
  have h2 := two_le_s X hc hQ a0
  have : X.R a0 = 1 := by
    ext b
    conv_lhs => rw [← hall b]
    exact X.idem b
  unfold Qdl.s at h2
  rw [this] at h2
  simp at h2

lemma eq_of_conj_R (X : Qdl Q) (hinj : Function.Injective X.R) {g : Perm Q} (hg : g ∈ X.Inn)
    (a : Q) : g a = a ↔ g * X.R a * g⁻¹ = X.R a := by
  rw [← R_conj X hg]
  exact ⟨fun h => by rw [h], fun h => hinj h⟩

/-! ## a nontrivial normal subgroup of `Inn` is transitive -/

lemma normal_transitive (X : Qdl Q) (hc : X.Connected) (hs : IsSimpleQdl X)
    (K : Subgroup (Perm Q)) (hK : K ≤ X.Inn) (hn : ∀ g ∈ X.Inn, ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (hne : K ≠ ⊥) : ∀ a b, ∃ k ∈ K, k a = b := by
  classical
  let r : Setoid Q := MulAction.orbitRel K Q
  have rel : ∀ a b : Q, r a b ↔ ∃ k ∈ K, k b = a := by
    intro a b
    change a ∈ MulAction.orbit K b ↔ _
    constructor
    · rintro ⟨⟨k, hk⟩, h⟩; exact ⟨k, hk, h⟩
    · rintro ⟨k, hk, h⟩; exact ⟨⟨k, hk⟩, h⟩
  have pres : ∀ g ∈ X.Inn, ∀ a b : Q, r a b ↔ r (g a) (g b) := by
    have h1 : ∀ g ∈ X.Inn, ∀ a b : Q, r a b → r (g a) (g b) := by
      intro g hg a b h
      obtain ⟨k, hk, rfl⟩ := (rel _ _).1 h
      exact (rel _ _).2 ⟨g * k * g⁻¹, hn g hg k hk, by simp [Perm.mul_apply]⟩
    intro g hg a b
    refine ⟨h1 g hg a b, fun h => ?_⟩
    have := h1 g⁻¹ (inv_mem hg) _ _ h
    simpa using this
  have indep : ∀ a b : Q, r a b → ∀ x, r (X.R a x) (X.R b x) := by
    intro a b h x
    obtain ⟨k, hk, rfl⟩ := (rel _ _).1 h
    rw [R_conj X (hK hk)]
    refine (rel _ _).2 ⟨k * (X.R b * k⁻¹ * (X.R b)⁻¹),
      mul_mem hk (hn _ (R_mem X b) _ (inv_mem hk)), ?_⟩
    simp [Perm.mul_apply]
  let R' : Quotient r → Perm (Quotient r) :=
    Quotient.lift (fun a => Quotient.congr (X.R a) (pres _ (R_mem X a))) (fun a b h => by
      ext q
      induction q using Quotient.inductionOn with
      | h x => exact Quotient.sound (indep a b h x))
  have hR : ∀ a x : Q, R' (Quotient.mk r a) (Quotient.mk r x) = Quotient.mk r (X.R a x) :=
    fun _ _ => rfl
  let Y : Qdl (Quotient r) :=
    { R := R'
      idem := fun q => by
        induction q using Quotient.inductionOn with
        | h a => rw [hR, X.idem]
      dist := fun p q => by
        induction p using Quotient.inductionOn with
        | h a =>
          induction q using Quotient.inductionOn with
          | h b =>
            rw [eq_mul_inv_iff_mul_eq]
            ext t
            induction t using Quotient.inductionOn with
            | h x =>
              simp only [Perm.mul_apply, hR]
              rw [X.dist]
              simp [Perm.mul_apply] }
  have hsur : Function.Surjective (Quotient.mk r) := Quotient.mk_surjective
  have hf : IsHom X Y (Quotient.mk r) := fun a b => (hR a b).symm
  have hlt : Fintype.card (Quotient r) < Fintype.card Q := by
    rcases lt_or_eq_of_le (Fintype.card_le_of_surjective _ hsur) with h | h
    · exact h
    · have hb := ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsur, h.symm⟩).1
      apply absurd _ hne
      rw [eq_bot_iff]
      intro k hk
      rw [Subgroup.mem_bot]
      ext x
      exact hb (Quotient.sound ((rel _ _).2 ⟨k, hk, rfl⟩))
  have h1 : Fintype.card (Quotient r) ≤ 1 := by
    by_contra h
    exact hs ⟨_, inferInstance, inferInstance, Y, _, hsur, hf, by omega, hlt⟩
  intro a b
  have := Fintype.card_le_one_iff.1 h1 (Quotient.mk r b) (Quotient.mk r a)
  exact (rel _ _).1 (Quotient.exact this)

end Simple

/-! ## a simple noncommutative group has at least 35 elements -/

lemma small_orders : ∀ n ∈ Finset.range 35, 1 < n → (∀ p ∈ Finset.range 35, p.Prime → p ∣ n →
    ∃ m ∈ Finset.range 35, 5 ≤ m ∧ m % p = 1 ∧ p * m ∣ n) → n = 30 := by decide +kernel

lemma simple_card {L : Type} [Group L] [Fintype L] [IsSimpleGroup L]
    (hnc : ∃ a b : L, a * b ≠ b * a) : 35 ≤ Fintype.card L := by
  classical
  by_contra hlt
  push Not at hlt
  have hcard : Nat.card L = Fintype.card L := Nat.card_eq_fintype_card
  have h5 := simple_index (L := L) hnc
  have key : ∀ p, p.Prime → p ∣ Fintype.card L →
      ∃ m, m < 35 ∧ 5 ≤ m ∧ m % p = 1 ∧ p * m ∣ Fintype.card L := by
    intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p L) := inferInstance
    have hPne : (P : Subgroup L) ≠ ⊥ := P.ne_bot_of_dvd_card (hcard ▸ hdvd)
    have hnorm : Subgroup.normalizer ((P : Subgroup L) : Set L) ≠ ⊤ := by
      intro h
      have hn : (P : Subgroup L).Normal := Subgroup.normalizer_eq_top_iff.1 h
      rcases hn.eq_bot_or_eq_top with h' | h'
      · exact hPne h'
      · have hpg : IsPGroup p L :=
          (P.isPGroup'.of_equiv (MulEquiv.subgroupCongr h')).of_equiv Subgroup.topEquiv
        have := hpg.center_nontrivial
        rcases (inferInstance : (Subgroup.center L).Normal).eq_bot_or_eq_top with hz | hz
        · rw [hz] at this
          exact not_nontrivial _ this
        · obtain ⟨a, b, hab⟩ := hnc
          have : b ∈ Subgroup.center L := hz ▸ Subgroup.mem_top b
          exact hab (Subgroup.mem_center_iff.1 this a)
    have hm : Nat.card (Sylow p L) = (Subgroup.normalizer ((P : Subgroup L) : Set L)).index :=
      P.card_eq_index_normalizer
    have hm5 : 5 ≤ Nat.card (Sylow p L) := by
      rw [hm]
      have h1 := h5 _ hnorm
      have h2 := (Subgroup.normalizer ((P : Subgroup L) : Set L)).index_mul_card
      have h3 : 0 < Nat.card (Subgroup.normalizer ((P : Subgroup L) : Set L)) := Nat.card_pos
      rw [← h2] at h1
      exact Nat.le_of_mul_le_mul_right h1 h3
    have hmod : Nat.card (Sylow p L) % p = 1 := by
      have := card_sylow_modEq_one p L
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at this
    have hpm : p * Nat.card (Sylow p L) ∣ Fintype.card L := by
      have h1 : Nat.card (Sylow p L) ∣ (P : Subgroup L).index := P.card_dvd_index
      have h2 : p ∣ Nat.card (P : Subgroup L) := by
        obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 P.isPGroup'
        rw [hn]
        refine dvd_pow_self p fun h0 => hPne ?_
        rw [h0, pow_zero] at hn
        exact Subgroup.eq_bot_of_card_eq _ hn
      have := mul_dvd_mul h2 h1
      rwa [Subgroup.card_mul_index, hcard] at this
    refine ⟨_, ?_, hm5, hmod, hpm⟩
    exact lt_of_le_of_lt (Nat.le_of_dvd Fintype.card_pos (dvd_trans (dvd_mul_left _ _) hpm)) hlt
  have h1 : 1 < Fintype.card L := Fintype.one_lt_card
  have h30 : Fintype.card L = 30 := by
    refine small_orders _ (mem_range.2 hlt) h1 fun p _ hp hd => ?_
    obtain ⟨m, hm, h⟩ := key p hp hd
    exact ⟨m, mem_range.2 hm, h⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := L) 2 (by rw [h30]; norm_num)
  set σ : Perm L := Equiv.mulLeft g with hσ
  have hg1 : g ≠ 1 := by
    intro h; rw [h, orderOf_one] at hg; omega
  have hg2 : g * g = 1 := by
    have := pow_orderOf_eq_one g
    rwa [hg, pow_two] at this
  have hsupp : σ.support = univ := by
    ext x
    simp [hσ, hg1]
  have hσ2 : orderOf σ = 2 := by
    apply orderOf_eq_prime
    · ext x; simp [hσ, pow_two, ← mul_assoc, hg2]
    · intro h
      apply hg1
      simpa [hσ] using DFunLike.congr_fun h 1
  have hsign : Perm.sign σ = -1 := by
    obtain ⟨n, hn⟩ := Perm.cycleType_prime_order (σ := σ) (hσ2 ▸ Nat.prime_two)
    rw [hσ2] at hn
    have hsum := σ.sum_cycleType
    rw [hsupp, card_univ, h30, hn] at hsum
    simp at hsum
    have hn14 : n = 14 := by omega
    rw [Perm.sign_of_cycleType, hn, hn14]
    decide
  let χ : L →* ℤˣ := Perm.sign.comp (MulAction.toPermHom L L)
  have hχ : χ g = -1 := by
    have : MulAction.toPermHom L L g = σ := by ext x; simp [hσ]
    simp only [χ, MonoidHom.comp_apply, this, hsign]
  have hker : χ.ker ≠ ⊤ := by
    intro h
    have : g ∈ χ.ker := h ▸ Subgroup.mem_top g
    rw [MonoidHom.mem_ker, hχ] at this
    exact absurd this (by decide)
  have hidx : χ.ker.index ≤ 2 := by
    rw [Subgroup.index_ker]
    have := Subgroup.card_le_card_group χ.range
    rwa [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at this
  have h2 := h5 _ hker
  have h3 := χ.ker.index_mul_card
  rw [← h3] at h2
  have h4 : 0 < Nat.card χ.ker := Nat.card_pos
  have := Nat.mul_le_mul_right (Nat.card χ.ker) hidx
  have := Nat.le_of_mul_le_mul_right h2 h4
  omega

end PsiQ2.Quandle
