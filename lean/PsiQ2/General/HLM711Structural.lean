import PsiQ2.General.EqualityTools
import PsiQ2.General.SylowSmallIndex
import PsiQ2.General.CoprimeActions
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Structural glue for the `7/11` development (gt-brief-07, WS3)

This module packages the three structural machines consumed by the
Herzog–Longobardi–Maj upper-bound core, none of which is a restatement of
existing project material:

1. `sylow_normal_of_index_lt_prime` — the **parity-free** small-index Sylow
   normality machine.  The project's earlier machine
   `sylow_normal_of_le_zpowers_small_index` works at the looser index bound
   `< 2p` and needs an oddness hypothesis to exclude the `[G : ⟨x⟩] = p + 1`
   survivor.  At the paper's tighter bound `< p` that survivor does not
   exist — the count of conjugates is `≡ 1 mod p` and at most `p`, hence
   equal to `1` — so no parity hypothesis is needed anywhere.
2. `psi_lt_prime_power_complement_strict` — the strict packaging of
   Lemma 2.2(5): the machine-checked coset decomposition
   `psi_eq_of_prime_power_complement` becomes a strict inequality because
   the identity element of the complement centralizes `P`, contributing a
   positive order summand to `ψ(F)` that is missing from the
   non-centralizing count.  The strictness of the final bounds is inherited
   entirely from this lemma.
3. `exists_complement_cyclic_of_quotient_cyclic` — the Schur–Zassenhaus
   complement extraction with cyclicity inheritance: for `P` normal of
   order coprime to its index with cyclic quotient, a cyclic complement
   `F` exists with `ψ(F) = ψ(G ⧸ P)`.
-/

open PsiQ2

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

variable {G : Type*} [Group G] [Fintype G]

/-- The parity-free small-index machine: if `⟨x⟩` contains a Sylow
`p`-subgroup `P` of `G` and `[G : ⟨x⟩] < p`, then `P ⊲ G`.  The count of
conjugates is `≡ 1 mod p` and `< p`, hence `= 1`; the `p + 1` survivor of
the `< 2p` machine never exists, so no parity hypothesis is needed. -/
lemma sylow_normal_of_index_lt_prime {p : ℕ} (hp : p.Prime) (x : G)
    (hlt : (Subgroup.zpowers x).index < p)
    (P : Sylow p G) (hPC : (P : Subgroup G) ≤ Subgroup.zpowers x) :
    P.Normal := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let C : Subgroup G := Subgroup.zpowers x
  let N : Subgroup G := Subgroup.normalizer ((P : Subgroup G) : Set G)
  have hCN : C ≤ N := by
    dsimp [C, N]
    exact le_normalizer_of_le_of_isCyclic hPC
  have hdividx : N.index ∣ C.index := Subgroup.index_dvd_of_le hCN
  have hle : N.index ≤ C.index := Nat.le_of_dvd (Subgroup.index_pos) hdividx
  have hNlt : N.index < p := lt_of_le_of_lt hle hlt
  have hcardEq : Nat.card (Sylow p G) = N.index := by
    dsimp [N]
    exact Sylow.card_eq_index_normalizer P
  have hmod : N.index ≡ 1 [MOD p] := by
    rw [← hcardEq]
    exact card_sylow_modEq_one p G
  have hmoddef : N.index % p = 1 % p := hmod
  have h1p : 1 < p := hp.one_lt
  have hmodm : N.index % p = 1 := by
    rw [Nat.mod_eq_of_lt h1p] at hmoddef
    exact hmoddef
  have hdecomp : p * (N.index / p) + 1 = N.index := by
    simpa [hmodm] using Nat.div_add_mod N.index p
  have hq0 : N.index / p = 0 := by
    by_contra hq
    have hqpos : 1 ≤ N.index / p := Nat.pos_of_ne_zero hq
    have := Nat.mul_le_mul_left p hqpos
    omega
  have hNidx : N.index = 1 := by
    rw [hq0, mul_zero, zero_add] at hdecomp
    exact hdecomp.symm
  have hNtop : N = ⊤ := Subgroup.index_eq_one.mp hNidx
  dsimp [N] at hNtop
  exact Subgroup.normalizer_eq_top_iff.mp hNtop

/-- The `n₃ ∈ {1, 2}` variant consumed by the `p = 3` subcase: if `⟨x⟩`
contains a Sylow `p`-subgroup `P` and `[G : ⟨x⟩] ≤ 2` with `3 ≤ p`, then
the count of conjugates divides an index `≤ 2` while being `≡ 1 mod p ≥ 3`,
forcing `P ⊲ G`. -/
lemma sylow_normal_of_index_le_two {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (x : G)
    (hlt : (Subgroup.zpowers x).index ≤ 2)
    (P : Sylow p G) (hPC : (P : Subgroup G) ≤ Subgroup.zpowers x) :
    P.Normal := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  apply sylow_normal_of_index_lt_prime hp x ?_ P hPC
  exact lt_of_le_of_lt hlt (by omega)

/-- **Lemma 2.2(5), strict form.** For a cyclic prime-power normal subgroup
with a coprime complement,
`ψ(G) < ψ(P)·ψ(Z) + |P|·ψ(F)` where `Z = C_F(P)` — strict unconditionally,
because the identity element of `Z` contributes a positive order summand
missing from the non-centralizing count. -/
theorem psi_lt_prime_power_complement_strict {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcard : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F)) :
    psi G < psi P * psi (centralizerIn P F) + Fintype.card P * psi F := by
  classical
  have hid := psi_eq_of_prime_power_complement (P := P) (F := F) hp ha hcard hcomp hcop
  rw [hid]
  -- ψ(F) is the unrestricted order sum
  have hpsiF : psi F = ∑ f ∈ (Finset.univ : Finset F), orderOf f := rfl
  -- the filter partition of the order sum at the centralizer predicate
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset F)
    (· ∈ centralizerIn P F) (fun f => orderOf f)
  -- the centralizing part is positive: it contains the identity
  have hTpos : 1 ≤ ∑ x ∈ Finset.univ.filter (· ∈ centralizerIn P F), orderOf x := by
    have h1mem : (1 : F) ∈ Finset.univ.filter (· ∈ centralizerIn P F) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ 1, one_mem _⟩
    calc 1 = orderOf (1 : F) := (orderOf_one).symm
      _ ≤ ∑ x ∈ Finset.univ.filter (· ∈ centralizerIn P F), orderOf x :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _) h1mem
  -- the non-centralizing sum is therefore strictly less than ψ(F)
  have hstrict : (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
      orderOf f) < psi F := by
    have hsumlt : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ centralizerIn P F), orderOf x) +
        1 ≤ ∑ x ∈ (Finset.univ : Finset F), orderOf x := by
      have h := hpart
      omega
    calc (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F, orderOf f)
        < (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F, orderOf f) + 1 :=
            Nat.lt_add_one _
      _ ≤ psi F := hsumlt
  have hcardPpos : 0 < Fintype.card P := Fintype.card_pos
  have hmul := Nat.mul_lt_mul_of_pos_left hstrict hcardPpos
  omega

/-- The complement-extraction packaging consumed by the descents of Theorems 3
and 1: for `P` normal of order coprime to its index with cyclic quotient,
Schur–Zassenhaus produces a complement `F` — cyclic (the quotient iso), of
coprime order, with `ψ(F) = ψ(G ⧸ P)`. -/
theorem exists_complement_cyclic_of_quotient_cyclic {P : Subgroup G} [P.Normal]
    (hcop : Nat.Coprime (Nat.card P) P.index)
    (hcyc : IsCyclic (G ⧸ P)) :
    ∃ F : Subgroup G, Subgroup.IsComplement' P F ∧ IsCyclic F ∧
      (Nat.card P).Coprime (Nat.card F) ∧ psi F = psi (G ⧸ P) := by
  classical
  obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hcompflip : Subgroup.IsComplement' F P := hcomp.symm
  let e := Subgroup.IsComplement'.QuotientMulEquiv hcompflip
  refine ⟨F, hcomp, ?_, ?_, ?_⟩
  · exact (MulEquiv.isCyclic e).mp hcyc
  · have hcardF : Nat.card F = Nat.card (G ⧸ P) := Nat.card_congr e.toEquiv.symm
    have hidx : Nat.card (G ⧸ P) = P.index := by rw [Subgroup.index_eq_card]
    rw [hcardF, hidx]
    exact hcop
  · exact (psi_mulEquiv e).symm

end PsiQ2
