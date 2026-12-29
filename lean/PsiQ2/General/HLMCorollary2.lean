import PsiQ2.General.HLMPropositionE
import PsiQ2.Q3.Equality

/-!
# Corollary 2 — the assembly of the mission's headline corollary

gt-brief-04: **Corollary 2 of the project paper**, both halves, assembled from
its machine-checked inputs — nothing re-proved, nothing extended:

* the paper's own Theorem 1 (`main_sharp`, `Q3/Equality.lean`) for the
  `9 ∣ |H|` branch, consuming the non-nilpotence hypothesis;
* the second-maximal inequality of [4] at odd `q`
  (`thm9StatementOdd_proved`, gt-brief-02) for the `q ≥ 5` branch;
* Theorem A part (1) of [5] at `q = 3` (`hlmTheoremAQ3Statement_proved`,
  gt-brief-03) for the exact-division branch — the one branch that classifies
  rather than contradicts.

The glue is elementary: the cyclic-nilpotent instance chain, the smallest-
prime-divisor trichotomy, and the numeric certificates.  Unconditional;
standard axioms only.
-/

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

/-- The numeric comparison of the exceptional Theorem-1 branch:
`679/2623 < 85/301`. -/
theorem hlmF_theorem1_lt_85_301 : (679 / 2623 : ℚ) < 85 / 301 := by norm_num

/-- The shared case analysis of Corollary 2: for a non-nilpotent group of odd
order, the ratio is at most `85/301`, and equality forces the extremal
prime-prime configuration at `(3, 7)`.  The trichotomy on the smallest prime
divisor: at `q ≥ 5` the second-maximal inequality descends below `121/521`;
at `q = 3` with `9 ∣ |H|` the paper's own Theorem 1 descends below `679/2623`;
at `q = 3` with exact division the q=3 Theorem-A classification is the
conclusion itself. -/
theorem hlm_cor2_case_analysis {H : Type u} [Group H] [Fintype H]
    (hodd : ¬ 2 ∣ Fintype.card H) (hnn : ¬ Group.IsNilpotent H) :
    psiRatio H ≤ 85 / 301 ∧
      (psiRatio H = 85 / 301 → IsPrimePrimeExtremalAt 3 7 H) := by
  classical
  -- enter non-cyclicity through the cyclic-nilpotent instance chain
  have hnc : ¬ IsCyclic H := by
    intro hcyc
    haveI := hcyc
    exact hnn inferInstance
  -- cardinality facts: minFac is an odd prime
  have hn1 : 1 < Fintype.card H := by
    have hpos : 0 < Fintype.card H := Fintype.card_pos
    have hne1 : Fintype.card H ≠ 1 := by
      intro h1
      obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
      haveI : Subsingleton H := ⟨fun a b => by rw [hu a, hu b]⟩
      exact hnc (@isCyclic_of_subsingleton H _ _)
    omega
  have hqprime : (Fintype.card H).minFac.Prime :=
    Nat.minFac_prime (by omega)
  have hq2 : (Fintype.card H).minFac ≠ 2 := by
    intro h2
    have hdvd := Nat.minFac_dvd (Fintype.card H)
    rw [h2] at hdvd
    exact hodd hdvd
  -- the trichotomy
  have hq3or5 : (Fintype.card H).minFac = 3 ∨ 5 ≤ (Fintype.card H).minFac := by
    have hqodd : Odd (Fintype.card H).minFac := hqprime.odd_of_ne_two hq2
    obtain ⟨k, hk⟩ := hqodd
    have hqge2 := hqprime.two_le
    omega
  rcases hq3or5 with hq3 | hq5
  · rcases Classical.em (9 ∣ Fintype.card H) with h9 | h9
    · -- q = 3 with 9 ∣ |H|: the paper's own Theorem 1
      have hsharp := (main_sharp H hodd hq3 h9 hnn).1
      have hlt : psiRatio H < 85 / 301 :=
        hsharp.trans_lt hlmF_theorem1_lt_85_301
      exact ⟨hlt.le, fun heq => absurd (heq ▸ hlt) (by norm_num)⟩
    · -- q = 3 with exact division: the classification itself
      have h := hlmTheoremAQ3Statement_proved hnc hodd hq3 h9
      exact ⟨h.1, fun heq => h.2.mp heq⟩
  · -- q ≥ 5: the second-maximal inequality
    have h9odd := thm9StatementOdd_proved hnc hodd
    have hdesc : hlmF ((Fintype.card H).minFac : ℚ) ≤ 121 / 521 :=
      hlmF_le_121_521 hq5
    have hlt : psiRatio H < 85 / 301 :=
      (h9odd.trans hdesc).trans_lt hlmF_five_lt_85_301
    exact ⟨hlt.le, fun heq => absurd (heq ▸ hlt) (by norm_num)⟩

/-- **Corollary 2 of the project paper**, both halves, assembled from its
machine-checked inputs: for `H` of odd order, `psiRatio H > 85/301` forces
nilpotence, and a non-nilpotent `H` attaining exactly `85/301` is the
prime-prime extremal configuration `(C₇ ⋊ C₃) × C_m` with `(m, 42) = 1`.
Unconditional; standard axioms only. -/
theorem hlmCorollary2Statement_proved : HlmCorollary2Statement := by
  intro H hGrp hFin hodd
  constructor
  · -- the strict half is a contrapositive: assume non-nilpotence and contradict
    intro hstrict
    by_contra hnn
    have hle := (hlm_cor2_case_analysis hodd hnn).1
    exact absurd hle (not_le_of_gt hstrict)
  · -- the equality half: the classification branch is the conclusion
    intro hnn heq
    exact (hlm_cor2_case_analysis hodd hnn).2 heq

end PsiQ2
