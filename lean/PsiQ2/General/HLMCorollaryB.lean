import PsiQ2.General.HLMPropositionDQgt3
import PsiQ2.General.HLMPropositionE

/-!
# Corollary B, the inequality content (gt-brief-05, WS5)

The small assembly of the brief's two headline endpoints: Theorem A part (2)
at `q > 3`, the inequality half, and Corollary B's inequality content — the
uniform numerals `85/301` at `q = 3` and `337/2101` at `q > 3`.  No new
machinery: the `q = 3` case is the inequality half of the already
machine-checked Theorem A part (1); the `q > 3` case is the variable-`q`
Proposition D descended through `f(nextPrime q) ≤ f(7) = 337/2101`, since
the smallest prime above any prime `q ≥ 5` is at least `7` and `f` is
antitone.  The equality characterizations are Tier-2 material and no part
of anything here.
-/

namespace PsiQ2

/-- **Theorem A part (2) at `q > 3`, the inequality half** — the verbatim
WS1 registration discharged: `hlm_propD_qgt3` with `q` the smallest prime
divisor.  Unconditional; the equality half is Tier-2 material and no part of
this statement. -/
theorem hlmTheoremAQGt3IneqStatement_proved : HlmTheoremAQGt3IneqStatement := by
  intro H hGrp hFin hnc hodd hq3 hexact
  have hn1 : 1 < Fintype.card H := by
    have hpos : 0 < Fintype.card H := Fintype.card_pos
    have hne1 : Fintype.card H ≠ 1 := by
      intro h1
      obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
      haveI : Subsingleton H := ⟨fun a b => by rw [hu a, hu b]⟩
      exact hnc (@isCyclic_of_subsingleton H _ _)
    omega
  set q : ℕ := (Fintype.card H).minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq5 : 5 ≤ q := by
    have hqne4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
    omega
  exact hlm_propD_qgt3 hq hq5 hnc hodd rfl hexact

/-- **Corollary B, the inequality content** — the verbatim WS1 registration
discharged.  At `q = 3` the inequality half of the already machine-checked
Theorem A part (1); at `q > 3` the variable-`q` Proposition D descended
through `f(nextPrime q) ≤ f(7) = 337/2101` — the smallest prime above any
prime `q ≥ 5` is at least `7`, and `f` is antitone.  Unconditional; the
equality characterizations are Tier-2 material and no part of this
statement. -/
theorem hlmCorollaryBIneqStatement_proved : HlmCorollaryBIneqStatement := by
  intro H hGrp hFin hnc hodd hexact
  constructor
  · -- the q = 3 case: Theorem A part (1)'s inequality half
    intro hq3min
    have hexact9 : ¬ 9 ∣ Fintype.card H := by
      have h32 : (3 : ℕ) ^ 2 = 9 := by norm_num
      rw [hq3min, h32] at hexact
      exact hexact
    exact (hlmTheoremAQ3Statement_proved hnc hodd hq3min hexact9).1
  · -- the q > 3 case: Proposition D at q > 3 plus the f-descent to 337/2101
    intro hqgt3
    have hn1 : 1 < Fintype.card H := by
      have hpos : 0 < Fintype.card H := Fintype.card_pos
      have hne1 : Fintype.card H ≠ 1 := by
        intro h1
        obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
        haveI : Subsingleton H := ⟨fun a b => by rw [hu a, hu b]⟩
        exact hnc (@isCyclic_of_subsingleton H _ _)
      omega
    set q : ℕ := (Fintype.card H).minFac with hqdef
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hq5 : 5 ≤ q := by
      have hqne4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
      omega
    have hmain : psiRatio H ≤ hlmF ((q.nextPrime : ℕ) : ℚ) :=
      hlm_propD_qgt3 hq hq5 hnc hodd rfl hexact
    -- the smallest prime above q is at least 7
    have hnp7 : 7 ≤ q.nextPrime := by
      have h1 : q < q.nextPrime := Nat.lt_nextPrime q
      have hne6 : q.nextPrime ≠ 6 := by
        intro h
        have hnp := Nat.nextPrime_prime q
        rw [h] at hnp
        exact absurd hnp (by decide)
      omega
    have hmono : hlmF ((q.nextPrime : ℕ) : ℚ) ≤ hlmF ((7 : ℕ) : ℚ) :=
      hlmF_le_of_le (by norm_num) hnp7
    have h7cast : ((7 : ℕ) : ℚ) = 7 := by norm_num
    have h7 : hlmF ((7 : ℕ) : ℚ) = 337 / 2101 := by
      rw [h7cast]
      exact hlmF_seven
    rw [h7] at hmono
    exact hmain.trans hmono

end PsiQ2
