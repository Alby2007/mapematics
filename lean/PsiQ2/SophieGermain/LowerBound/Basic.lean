import PsiQ2.SophieGermain.AlmostPrime

/-!
# Lower-bound direction: sifted sequences and sieve notation

This module is the foundation of the lower-bound research direction described in
`docs/sg_lower_bound_route.md`.  Nothing in this directory is a lower-bound
theorem; the analytic inputs are black-boxed as named propositions in the
`Conditional*` files (route document §4.1 layer C, §4.5).  What is proved here
is finite combinatorics and elementary local arithmetic only (route document
§4.1 layer A).

*Proved in this directory*: the finite combinatorial identities of Chen's
weighting device (route document §4.1 nodes A1–A2), the local admissibility and
density facts for the linear forms in play (§4.3), and the elementary sieve
bookkeeping.
*Assumed*: nothing anywhere in this directory — the analytic inputs
(Bombieri–Vinogradov-type distribution, the linear sieve bounds) appear only as
named `Prop` hypotheses in the `Conditional*` files, never as facts.
*Missing*: every analytic input of route document §4.5; see the route document
for the effort estimates.
-/

namespace PsiQ2

open Finset

/-- The sieve-support product `P(z)`: the product of all primes strictly below
`z`.  This is the literature's `P(z) = ∏_{p < z} p` of the sieve machinery
(route document §4.1, node A2). -/
def sieveProduct (z : ℕ) : ℕ :=
  ((Finset.range z).filter Nat.Prime).prod id

/-- A prime below `z` divides the sieve product (route document §4.1, node A3
bookkeeping). -/
theorem prime_dvd_sieveProduct {z p : ℕ} (hp : p.Prime) (hpz : p < z) :
    p ∣ sieveProduct z := by
  unfold sieveProduct
  apply Finset.dvd_prod_of_mem (f := id)
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨hpz, hp⟩

/-- Coprimality with the sieve product, in the expansion form the sieve uses:
no prime below `z` divides `m` (route document §4.1, node A2). -/
theorem coprime_sieveProduct_iff {z m : ℕ} :
    m.Coprime (sieveProduct z) ↔ ∀ p : ℕ, p.Prime → p < z → ¬ p ∣ m := by
  unfold sieveProduct
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp hpz
    have hpq : (id p).Coprime m :=
      (h p (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hpz, hp⟩)).symm
    exact Nat.Prime.coprime_iff_not_dvd hp |>.mp hpq
  · intro h q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    exact (Nat.Prime.coprime_iff_not_dvd hq.2).mpr (h q hq.2 hq.1) |>.symm

/-- The sifted sequence of the Chen-type Sophie Germain problem: the values
`2p + 1` for primes `p` in `[1, x]` (route document §4.3 step 1).  In the
literature this is the sequence `{2p + 1 : p prime}` of the transfer analysis,
carried as a finite set because all sieve manipulations of the route are
finite. -/
def sgChenValues (x : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 x).filter Nat.Prime).image (fun p => 2 * p + 1)

/-- The parametrization is injective: the value `2p + 1` determines `p`
(route document §4.3 step 1; used wherever cardinality of the sequence
matters). -/
theorem sgChenValues_card (x : ℕ) :
    (sgChenValues x).card = ((Finset.Icc 1 x).filter Nat.Prime).card := by
  unfold sgChenValues
  apply Finset.card_image_of_injOn
  intro a _ b _ h
  dsimp at h
  omega

/-- The weighted sifted sum over a finite support with real-valued weights:
`Σ a_m` over the elements of `support` coprime to the sieve product `P(z)`.
This is the literature's `S(A, z)` written for a finitely supported sequence
(route document §4.1, node A2). -/
noncomputable def siftedSum (support : Finset ℕ) (a : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ m ∈ support.filter (fun m => m.Coprime (sieveProduct z)), a m

/-- The almost-prime predicate of the literature's `P₂`: at most two prime
factors counted with multiplicity.  Reused unchanged from the upper-bound
track, exactly as the reuse audit prescribes (route document §3.8):
`IsAlmostPrime 2 n` is the `P₂` of the Chen theorem. -/
theorem isAlmostPrime_two_iff (n : ℕ) :
    IsAlmostPrime 2 n ↔ n ≠ 0 ∧ n.primeFactorsList.length ≤ 2 :=
  Iff.rfl

end PsiQ2
