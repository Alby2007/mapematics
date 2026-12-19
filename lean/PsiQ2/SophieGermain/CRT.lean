import PsiQ2.SophieGermain.Admissibility
import Mathlib.Data.ZMod.QuotientRing

/-!
# Chinese remainder root counts for the Sophie Germain polynomial

This file proves that the number of roots of `n(2n+1)` modulo a squarefree
modulus is the product of the numbers of roots modulo its prime factors.  This
is the local-counting input for the congruence sieve.
-/

noncomputable section
namespace PsiQ2

/-- The roots of `n(2n+1)` in `ZMod d`, as a subtype. -/
def sgZModRoots (d : ℕ) [NeZero d] : Type :=
  {x : ZMod d // x * (2 * x + 1) = 0}

instance (d : ℕ) [NeZero d] : Fintype (sgZModRoots d) := by
  unfold sgZModRoots
  infer_instance


/-- The number of roots of `n(2n+1)` in `ZMod m`; no finiteness assumption is
needed in the definition because `Nat.card` is zero on infinite types. -/
def sgZModRootCount (m : ℕ) : ℕ :=
  Nat.card {x : ZMod m // x * (2 * x + 1) = 0}

theorem natCard_sgZModRoots_eq_card_sgBadResidues (d : ℕ) [NeZero d] :
    Nat.card (sgZModRoots d) = (sgBadResidues d).card := by
  exact Nat.subtype_card (sgBadResidues d) (fun x => by simp [sgBadResidues])


/-- The Chinese remainder ring equivalence for a squarefree modulus, with one
coordinate for each prime factor. -/
noncomputable def zmodSquarefreeEquivPi {d : ℕ} (hsq : Squarefree d) :
    ZMod d ≃+* (∀ p : d.primeFactors, ZMod (p : ℕ)) :=
  (ZMod.ringEquivCongr (by
    calc
      d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ = ∏ p : d.primeFactors, (p : ℕ) := (Finset.prod_coe_sort d.primeFactors id).symm)).trans
    (ZMod.prodEquivPi (fun p : d.primeFactors => (p : ℕ)) (by
      intro p q hpq
      have hpp : (p : ℕ).Prime := (Nat.mem_primeFactors.mp p.2).1
      have hqq : (q : ℕ).Prime := (Nat.mem_primeFactors.mp q.2).1
      exact (Nat.coprime_primes hpp hqq).mpr (fun h => hpq (Subtype.ext h))))


/-- Transport of the roots of `n(2n+1)` across the squarefree Chinese
remainder decomposition. -/
noncomputable def sgZModRootsCRTEquiv {d : ℕ} [NeZero d] (hsq : Squarefree d) :
    sgZModRoots d ≃ (∀ p : d.primeFactors,
      {x : ZMod (p : ℕ) // x * (2 * x + 1) = 0}) := by
  let E := zmodSquarefreeEquivPi hsq
  exact
    { toFun := fun x p =>
        ⟨E x.1 p, by
          have hz : E (x.1 * (2 * x.1 + 1)) p = 0 := by
            rw [x.2]
            simp
          have htwo : E 2 p = 2 := congrFun (map_ofNat E 2) p
          have hcalc : E x.1 p * (2 * E x.1 p + 1) =
              E (x.1 * (2 * x.1 + 1)) p := by
            simp [htwo]
          rw [hcalc, hz]
        ⟩
      invFun := fun y =>
        ⟨E.symm (fun p => (y p).1), by
          apply E.injective
          ext p
          have htwo : E 2 p = 2 := congrFun (map_ofNat E 2) p
          simp [htwo]
          exact (y p).2
        ⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp [E]
      right_inv := by
        intro y
        funext p
        apply Subtype.ext
        simp [E]
    }


/-- For squarefree `d`, the number of roots modulo `d` is the product of the
numbers of roots modulo the prime factors. -/
theorem natCard_sgZModRoots_eq_prod_rootCount_of_squarefree
    {d : ℕ} [NeZero d] (hsq : Squarefree d) :
    Nat.card (sgZModRoots d) =
      ∏ p ∈ d.primeFactors, sgZModRootCount p := by
  rw [Nat.card_congr (sgZModRootsCRTEquiv hsq), Nat.card_pi]
  change (∏ a : d.primeFactors, sgZModRootCount (a : ℕ)) = _
  rw [Finset.prod_coe_sort d.primeFactors (fun p => sgZModRootCount p)]


theorem sgZModRootCount_prime {p : ℕ} (hp : p.Prime) :
    sgZModRootCount p = if p = 2 then 1 else 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  unfold sgZModRootCount
  rw [show Nat.card {x : ZMod p // x * (2 * x + 1) = 0} =
      Nat.card (sgZModRoots p) from rfl,
    natCard_sgZModRoots_eq_card_sgBadResidues]
  by_cases hp2 : p = 2
  · subst p
    rw [ite_eq_left rfl]
    exact card_sgBadResidues_two
  · rw [ite_eq_right hp2]
    exact card_sgBadResidues_odd_prime hp2

theorem prod_sgZModRootCount_primeFactors_le_two_pow_card (d : ℕ) :
    ∏ p ∈ d.primeFactors, sgZModRootCount p ≤ 2 ^ d.primeFactors.card := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod fun p hp => ?_
  have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  rw [sgZModRootCount_prime hpprime]
  split_ifs <;> norm_num



end PsiQ2
