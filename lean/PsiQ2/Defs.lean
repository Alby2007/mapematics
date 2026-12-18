import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Divisors

/-!
# Definitions for the sum of element orders

This file defines `psi`, the sum of the orders of the elements of a finite
group, and `psiC`, its value on a cyclic group of a prescribed order.
`psiC` is defined arithmetically through a divisor sum; `psiC_eq_zmod` and
`psi_of_cyclic` connect the arithmetic definition with group theory.
-/

namespace PsiQ2

open Finset
open scoped ArithmeticFunction.zeta
open scoped Finset

/-- The sum of the orders of the elements of a finite group. -/
noncomputable def psi (G : Type*) [Group G] [Fintype G] : ℕ :=
  ∑ g : G, orderOf g

/-- Euler's totient function packaged as an arithmetic function. -/
def totientAF : ArithmeticFunction ℕ :=
  ⟨Nat.totient, Nat.totient_zero⟩

/-- The pointwise arithmetic function `n ↦ n * φ n`. -/
def idTotientAF : ArithmeticFunction ℕ :=
  ArithmeticFunction.id.pmul totientAF

/-- The arithmetic function whose value at `n` is `ψ(C_n)`. -/
def psiAF : ArithmeticFunction ℕ :=
  idTotientAF * ζ

/-- The sum of element orders of a cyclic group of order `n`.
By convention the value at `0` is `0`; theorems about groups always use positive orders. -/
def psiC (n : ℕ) : ℕ :=
  psiAF n

/-- The ratio `ψ(G) / ψ(C_|G|)` as a rational number. -/
noncomputable def psiRatio (G : Type*) [Group G] [Fintype G] : ℚ :=
  (psi G : ℚ) / psiC (Fintype.card G)

lemma totientAF_apply (n : ℕ) : totientAF n = Nat.totient n := rfl

lemma isMultiplicative_totientAF : totientAF.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [totientAF]
  · intro m n hmn
    exact Nat.totient_mul hmn

lemma idTotientAF_apply (n : ℕ) : idTotientAF n = n * Nat.totient n := rfl

lemma isMultiplicative_idTotientAF : idTotientAF.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_id.pmul isMultiplicative_totientAF

lemma isMultiplicative_psiAF : psiAF.IsMultiplicative := by
  dsimp [psiAF]
  exact isMultiplicative_idTotientAF.mul ArithmeticFunction.isMultiplicative_zeta

lemma psiC_apply (n : ℕ) : psiC n = ∑ d ∈ n.divisors, d * Nat.totient d := by
  calc
    psiC n = (idTotientAF * ζ) n := rfl
    _ = ∑ d ∈ n.divisors, idTotientAF d := ArithmeticFunction.mul_zeta_apply
    _ = ∑ d ∈ n.divisors, d * Nat.totient d := Finset.sum_congr rfl fun d _ => rfl

@[simp] lemma psiC_zero : psiC 0 = 0 := by
  rw [psiC_apply]
  simp

lemma psiC_one : psiC 1 = 1 := by
  rw [psiC_apply]
  simp


lemma psi_eq_one_of_subsingleton (G : Type*) [Group G] [Fintype G] [Subsingleton G] :
    psi G = 1 := by
  dsimp [psi]
  simpa using Fintype.sum_subsingleton (fun g : G => orderOf g) 1

lemma psi_mulEquiv {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) : psi G = psi H := by
  dsimp [psi]
  refine Fintype.sum_equiv e.toEquiv (fun g => orderOf g) (fun h => orderOf h) ?_
  intro g
  exact (MulEquiv.orderOf_eq e g).symm

lemma psi_eq_sum_order_fibers (G : Type*) [Group G] [Fintype G] :
    psi G = ∑ d ∈ (Fintype.card G).divisors,
      d * #{g : G | orderOf g = d} := by
  classical
  let n := Fintype.card G
  have hmaps : ∀ g ∈ (Finset.univ : Finset G), orderOf g ∈ n.divisors := by
    intro g _
    exact Nat.mem_divisors.mpr ⟨orderOf_dvd_card, Fintype.card_ne_zero⟩
  calc
    psi G = ∑ d ∈ n.divisors, ∑ g ∈ Finset.univ with orderOf g = d, orderOf g := by
      dsimp [psi]
      exact (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
        (t := n.divisors) (g := orderOf) hmaps (fun g => orderOf g)).symm
    _ = ∑ d ∈ n.divisors, d * #{g : G | orderOf g = d} := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      rw [Finset.sum_const_nat]
      · rw [mul_comm]
      · intro g hg
        exact (Finset.mem_filter.mp hg).2

lemma psi_of_cyclic (G : Type*) [Group G] [Fintype G] [IsCyclic G] :
    psi G = psiC (Fintype.card G) := by
  classical
  rw [psi_eq_sum_order_fibers, psiC_apply]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdvd : d ∣ Fintype.card G := (Nat.mem_divisors.mp hd).1
  rw [IsCyclic.card_orderOf_eq_totient hdvd]

lemma psiC_eq_zmod (n : ℕ) [NeZero n] :
    psiC n = psi (Multiplicative (ZMod n)) := by
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
    simp [ZMod.card]
  calc
    psiC n = psiC (Fintype.card (Multiplicative (ZMod n))) := by rw [hcard]
    _ = psi (Multiplicative (ZMod n)) := (psi_of_cyclic _).symm

/-- The one-element group has sum of element orders `1`. -/
lemma psi_trivial : psi PUnit = 1 :=
  psi_eq_one_of_subsingleton PUnit

lemma psiC_three : psiC 3 = 7 := by decide
lemma psiC_seven : psiC 7 = 43 := by decide
lemma psiC_nine : psiC 9 = 61 := by decide
lemma psiC_sixty_three : psiC 63 = 2623 := by decide

end PsiQ2
