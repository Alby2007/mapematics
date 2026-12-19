import PsiQ2.GeneralQ.Equality
import PsiQ2.Parametric.HypothesesV4

/-!
# Unified equality classification in the v4 framework

Only the widened Step 1″ trichotomy and the `tau` non-normal estimate differ
from the v3 equality proof.  The Step 4 equality arguments are unchanged.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- Forward unified equality classification in the v4 framework: every group
in the `q²` scope attaining a maximal configuration value has one of the two
extremal shapes. -/
theorem equality_imp_isGeneralQExtremal_v4 {q : ℕ} {c : ℚ}
    (hc : IsConfigMax q c) (Hnum : Q2HypothesesV4 q c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G)
    (heqG : psiRatio G = c) :
    IsGeneralQExtremal q c G := by
  classical
  have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H = n →
      ¬ 2 ∣ Fintype.card H → (Fintype.card H).minFac = q → q ^ 2 ∣ Fintype.card H →
      ¬ Group.IsNilpotent H → psiRatio H = c → IsGeneralQExtremal q c H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hgr hfin hcard hoddH hqminH hq2H hnnH heqH
      have hge : c ≤ psiRatio H := le_of_eq heqH.symm
      have hrec : ∀ {K : Type u} [Group K] [Fintype K],
          Fintype.card K < Fintype.card H →
          ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ 2 ∣ Fintype.card K →
          ¬ Group.IsNilpotent K → psiRatio K = c →
          IsGeneralQExtremal q c K := by
        intro K hgrK hfinK hlt hoddK hqminK hq2K hnnK heqK
        have hltn : Fintype.card K < n := by
          rw [← hcard]
          exact hlt
        exact ih (Fintype.card K) hltn rfl hoddK hqminK hq2K hnnK heqK
      let r : ℕ := (Fintype.card H).maxPrimeFac
      have hrdef : (Fintype.card H).maxPrimeFac = r := rfl
      obtain ⟨hrprime, hqr⟩ := largest_prime_factor_prime_and_gt_minFac
        (G := H) Hnum.q_prime hoddH hqminH hq2H hnnH hrdef
      have hqge5 : 5 ≤ q := Hnum.q_ge_five
      have hqne2 : q ≠ 2 := by omega
      have hrne2 : r ≠ 2 := by omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
      obtain ⟨tr, htr⟩ := hrodd
      have hqodd : Odd q := Hnum.q_prime.odd_of_ne_two hqne2
      obtain ⟨tq, htq⟩ := hqodd
      have hrge5 : 5 ≤ r := by omega
      have hrdvdF : r ∣ Fintype.card H := by
        rw [← hrdef]
        exact Nat.maxPrimeFac_dvd
      have hrdvd : r ∣ Nat.card H := by
        simpa [Nat.card_eq_fintype_card] using hrdvdF
      have hoddNat : ¬ 2 ∣ Nat.card H := by
        intro h2
        exact hoddH (by simpa [Nat.card_eq_fintype_card] using h2)
      obtain ⟨x, hxlt⟩ :=
        exists_zpowers_index_lt_q_mul_of_large_ratio_of_ge_param (G := H)
          Hnum.q_prime Hnum.c_pos hqminH hrdef
          (step1Weak_of_tau Hnum.q_prime Hnum.q_ge_five Hnum.tau r hrprime hqr) hge
      have htri1 := step1_index_lt_q_mul_r Hnum.q_prime (by omega : 3 ≤ q) hrprime
        (G := H) hoddNat hqminH hrdvd x hxlt
      rcases htri1 with hidxeq | hnormal | hexceptional
      · obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
          thm31Statement_proved hrdef x hidxeq
        rcases htri with hPcyclic | hnil | hcase3
        · letI := hPnormal
          letI := hPcyclic
          exact step4_eq_generalQ_param Hnum.q_prime hqne2 hc (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
            P heqH hrec
        · exact absurd hnil hnnH
        · exact (false_of_primeIndexCase3_of_ge_with_dvd (G := H) Hnum.case3 hqminH
            hrprime hqr hrge5 P F hcase3 hge).elim
      · obtain ⟨P, hPnormal, hPcyclic⟩ := hnormal
        letI := hPnormal
        letI := hPcyclic
        exact step4_eq_generalQ_param Hnum.q_prime hqne2 hc (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
          P heqH hrec
      · obtain ⟨P, hPcyclic, hcountge, hcountlt, hNC⟩ := hexceptional
        have hminmax : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Fintype.card H → q ≤ ℓ ∧ ℓ ≤ r := by
          intro ℓ hℓprime hℓdvd
          constructor
          · have hminle : (Fintype.card H).minFac ≤ ℓ :=
              Nat.minFac_le_of_dvd hℓprime.two_le hℓdvd
            rwa [hqminH] at hminle
          · have hcardne : Fintype.card H ≠ 0 := Fintype.card_ne_zero
            rw [← hrdef]
            exact Nat.le_maxPrimeFac hcardne hℓprime hℓdvd
        have hcountne : Nat.card (Sylow r H) ≠ 1 := by
          have hrpos : 0 < r := hrprime.pos
          omega
        have hcountltQ : (Nat.card (Sylow r H) : ℚ) < q * r := by
          exact_mod_cast hcountlt
        have hradd2 : q + 2 ≤ r :=
          add_two_le_of_odd_primes_lt Hnum.q_prime Hnum.q_ge_five hrprime hqr
        have hnonnormbound :=
          psiRatio_le_tau (G := H)
            Hnum.q_prime hrprime hoddH hminmax hrdvdF P hPcyclic hNC hcountne hcountltQ hradd2
        have hpsilt : psiRatio H < c :=
          lt_of_le_of_lt hnonnormbound Hnum.tau
        rw [heqH] at hpsilt
        exact ((lt_irrefl c) hpsilt).elim
  exact key (Fintype.card G) rfl hodd hqmin hq2 hnn heqG

/-- The unified equality classification at a maximal configuration value in
the v4 framework. -/
theorem generalQ_equality_iff_v4 {q : ℕ} {c : ℚ}
    (hq : q.Prime) (hc : IsConfigMax q c) (H : Q2HypothesesV4 q c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G = c ↔ IsGeneralQExtremal q c G :=
  ⟨fun heq => equality_imp_isGeneralQExtremal_v4 hc H G hodd hqmin hq2 hnn heq,
    fun hext => psiRatio_eq_of_isGeneralQExtremal hq G hext⟩

end PsiQ2
