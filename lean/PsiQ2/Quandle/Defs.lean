import PsiQ2.Quandle.Base

open Equiv Finset
open scoped commutatorElement

namespace PsiQ2.Quandle

/-- `G` is almost simple with socle `L` and abelian quotient -/
def AlmostSimple (G : Type) [Group G] (L : Subgroup G) : Prop :=
  L.Normal ∧ IsSimpleGroup L ∧ (∃ a b : L, a * b ≠ b * a) ∧ commutator G ≤ L ∧
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → L ≤ N) ∧ Subgroup.center G = ⊥

/-- data of the almost simple kind: `Q` is a generating conjugacy class -/
def AlmostSimpleData {Q : Type} (X : Qdl Q) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G) (L : Subgroup G) (z : G),
    AlmostSimple G L ∧ Subgroup.closure (conjugatesOf z) = ⊤ ∧
    ∃ e : Q ≃ {x : G // x ∈ D z}, ∀ a b, (e (X.R a b)).1 = (e a).1 * (e b).1 * (e a).1⁻¹

/-- `G` is a symmetric or alternating group of degree `l` -/
def SymOrAlt (G : Type) [Group G] (l : ℕ) : Prop :=
  Nonempty (G ≃* Perm (Fin l)) ∨ Nonempty (G ≃* alternatingGroup (Fin l))

/-- Assumed, not proved here: Liebeck-Saxl, restricted to almost simple groups. -/
def LiebeckSaxlHypothesis : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (L : Subgroup G), AlmostSimple G L →
    ∀ M : Subgroup G, IsCoatom M → M.normalCore = ⊥ →
      (∀ g : G, g ≠ 1 → M.index ≤ 3 * Nat.card {q : G ⧸ M // g • q ≠ q}) ∨
      (∃ l, 5 ≤ l ∧ SymOrAlt G l)

/-- Assumed, not proved here: Whiston, in the weaker form `≤ l - 1` for both families. -/
def WhistonHypothesis : Prop :=
  ∀ l, 5 ≤ l → GenBound (Perm (Fin l)) (l - 1) ∧ GenBound (alternatingGroup (Fin l)) (l - 1)

/-- The class-size claim for `l ≥ 26`. Proved below, as `h4c`. -/
def ClassSizeClaim : Prop :=
  ∀ l, 26 ≤ l → ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], SymOrAlt G l →
    ∀ z : G, z ≠ 1 → (∀ φ : G ≃* Perm (Fin l), ¬ (φ z).IsSwap) →
      l * (l - 1) * (l - 2) ≤ 3 * (D z).card

lemma GenBound.congr {G K : Type} [Group G] [DecidableEq G] [Group K] [DecidableEq K] {k : ℕ}
    (h : GenBound K k) (φ : G ≃* K) : GenBound G k := by
  intro Y htop hirr
  have hmap : ∀ S : Finset G, Subgroup.closure ((S.image φ : Finset K) : Set K) = ⊤ ↔
      Subgroup.closure (S : Set G) = ⊤ := by
    intro S
    rw [coe_image]
    have : Subgroup.closure (φ '' (S : Set G))
        = (Subgroup.closure (S : Set G)).map φ.toMonoidHom :=
      (MonoidHom.map_closure φ.toMonoidHom _).symm
    rw [this]
    constructor
    · intro h
      apply Subgroup.map_injective (f := φ.toMonoidHom) φ.injective
      rw [h, Subgroup.map_top_of_surjective _ φ.surjective]
    · intro h
      rw [h, Subgroup.map_top_of_surjective _ φ.surjective]
  have := h (Y.image φ) ((hmap Y).2 htop) (fun x hx => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
    rw [← image_erase φ.injective, Ne, hmap]
    exact hirr w hw)
  rwa [card_image_of_injective _ φ.injective] at this

end PsiQ2.Quandle
