import Mathlib.NumberTheory.PrimeCounting

/-!
# Sophie Germain primes: basic statements

This module isolates the Sophie Germain counting function and the infinitude
statement.  No unconditional infinitude or lower-density claim is made here.
-/

namespace PsiQ2

/-- A Sophie Germain prime is a prime `p` for which `2p + 1` is also prime. -/
def IsSophieGermain (p : ℕ) : Prop :=
  p.Prime ∧ (2 * p + 1).Prime

instance : DecidablePred IsSophieGermain := fun p =>
  inferInstanceAs (Decidable (p.Prime ∧ (2 * p + 1).Prime))

/-- The statement that there are infinitely many Sophie Germain primes. -/
def SGInfinite : Prop :=
  {p : ℕ | IsSophieGermain p}.Infinite

/-- The number of Sophie Germain primes at most `x`. -/
def piSG (x : ℕ) : ℕ :=
  ((Finset.Icc 0 x).filter IsSophieGermain).card

theorem piSG_mono : Monotone piSG := by
  intro x y hxy
  unfold piSG
  exact Finset.card_mono (Finset.filter_subset_filter IsSophieGermain
    (Finset.Icc_subset_Icc le_rfl hxy))

/-- A strict increase of the Sophie Germain counting function supplies a
witness in the intervening interval. -/
theorem exists_sophieGermain_gt_le_of_piSG_lt {x y : ℕ} (_hxy : x ≤ y)
    (h : piSG x < piSG y) :
    ∃ p : ℕ, IsSophieGermain p ∧ x < p ∧ p ≤ y := by
  unfold piSG at h
  obtain ⟨p, hp_big, hp_small⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have hp_big' := Finset.mem_filter.mp hp_big
  have hp_bounds := Finset.mem_Icc.mp hp_big'.1
  have hsg : IsSophieGermain p := hp_big'.2
  have hp_not_le_x : ¬ p ≤ x := by
    intro hpx
    apply hp_small
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hpx⟩, hsg⟩
  exact ⟨p, hsg, Nat.lt_of_not_ge hp_not_le_x, hp_bounds.2⟩

end PsiQ2
