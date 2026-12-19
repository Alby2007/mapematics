import PsiQ2.Parametric.Bounds
import PsiQ2.Parametric.HypothesesV4

/-!
# Parametric assembly of the v4 residual bound

This is the index-`qr` version of the v3 assembly.  Only the Step 1 call and
the exceptional non-normal Sylow estimate change; the prime-index trichotomy
and the Step 4 inputs are unchanged.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- The v4 parametric residual bound.  Step 1″ gives a cyclic subgroup of
index below `qr`; the additional non-normal Sylow case is excluded by the
refined Burnside-complement estimate and the `tau` numerical field. -/
theorem parametric_bound_v4 {q : ℕ} {c : ℚ} (H : Q2HypothesesV4 q c)
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2ParamStatement q c G := by
  classical
  have key : ∀ n : ℕ, ∀ {Htype : Type u} [Group Htype] [Fintype Htype],
      Fintype.card Htype = n → ResidualQ2ParamStatement q c Htype := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Htype hgr hfin hcard
      intro hodd hqmin hq2 hnonnil
      by_contra hnot
      have hbig : c < psiRatio Htype := lt_of_not_ge hnot
      have hrec : ∀ {K : Type u} [Group K] [Fintype K],
          Fintype.card K < Fintype.card Htype → ResidualQ2ParamStatement q c K := by
        intro K hgrK hfinK hlt
        have hltn : Fintype.card K < n := by
          rw [← hcard]
          exact hlt
        exact ih (Fintype.card K) hltn rfl
      let r : ℕ := (Fintype.card Htype).maxPrimeFac
      have hrdef : (Fintype.card Htype).maxPrimeFac = r := rfl
      obtain ⟨hrprime, hqr⟩ := largest_prime_factor_prime_and_gt_minFac
        (G := Htype) H.q_prime hodd hqmin hq2 hnonnil hrdef
      have hqge5 : 5 ≤ q := H.q_ge_five
      have hqne2 : q ≠ 2 := by omega
      have hrne2 : r ≠ 2 := by omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
      obtain ⟨tr, htr⟩ := hrodd
      have hqodd : Odd q := H.q_prime.odd_of_ne_two hqne2
      obtain ⟨tq, htq⟩ := hqodd
      have hrge5 : 5 ≤ r := by omega
      have hrdvdF : r ∣ Fintype.card Htype := by
        rw [← hrdef]
        exact Nat.maxPrimeFac_dvd
      have hrdvd : r ∣ Nat.card Htype := by
        simpa [Nat.card_eq_fintype_card] using hrdvdF
      have hoddNat : ¬ 2 ∣ Nat.card Htype := by
        intro h2
        exact hodd (by simpa [Nat.card_eq_fintype_card] using h2)
      obtain ⟨x, hxlt⟩ :=
        exists_zpowers_index_lt_q_mul_of_large_ratio_param (G := Htype)
          H.q_prime H.c_pos hqmin hrdef
          (step1Weak_of_tau H.q_prime H.q_ge_five H.tau r hrprime hqr) hbig
      have htri1 := step1_index_lt_q_mul_r H.q_prime (by omega : 3 ≤ q) hrprime
        (G := Htype) hoddNat hqmin hrdvd x hxlt
      rcases htri1 with hidxeq | hnormal | hexceptional
      · obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
          thm31Statement_proved hrdef x hidxeq
        rcases htri with hPcyclic | hnil | hcase3
        · letI := hPnormal
          letI := hPcyclic
          exact step4_false_param (G := Htype) H.q_prime H.step4b hrprime hqr
            hodd hqmin hq2 hnonnil hrdvd P hbig hrec
        · exact false_of_nilpotent_case (G := Htype) hnonnil hnil
        · exact false_of_primeIndexCase3_with_dvd (G := Htype) H.case3 hqmin hrprime hqr hrge5
            P F hcase3 hbig
      · obtain ⟨P, hPnormal, hPcyclic⟩ := hnormal
        letI := hPnormal
        letI := hPcyclic
        exact step4_false_param (G := Htype) H.q_prime H.step4b hrprime hqr
          hodd hqmin hq2 hnonnil hrdvd P hbig hrec
      · obtain ⟨P, hPcyclic, hcountge, hcountlt, hNC⟩ := hexceptional
        have hminmax : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Fintype.card Htype → q ≤ ℓ ∧ ℓ ≤ r := by
          intro ℓ hℓprime hℓdvd
          constructor
          · have hminle : (Fintype.card Htype).minFac ≤ ℓ :=
              Nat.minFac_le_of_dvd hℓprime.two_le hℓdvd
            rwa [hqmin] at hminle
          · have hcardne : Fintype.card Htype ≠ 0 := Fintype.card_ne_zero
            rw [← hrdef]
            exact Nat.le_maxPrimeFac hcardne hℓprime hℓdvd
        have hcountne : Nat.card (Sylow r Htype) ≠ 1 := by
          have hrpos : 0 < r := hrprime.pos
          omega
        have hcountltQ : (Nat.card (Sylow r Htype) : ℚ) < q * r := by
          exact_mod_cast hcountlt
        have hradd2 : q + 2 ≤ r :=
          add_two_le_of_odd_primes_lt H.q_prime H.q_ge_five hrprime hqr
        have hnonnormbound :=
          psiRatio_le_tau (G := Htype)
            H.q_prime hrprime hodd hminmax hrdvdF P hPcyclic hNC hcountne hcountltQ hradd2
        have hpsilt : psiRatio Htype < c :=
          lt_of_le_of_lt hnonnormbound H.tau
        exact (lt_irrefl c) (lt_trans hbig hpsilt)
  exact key (Fintype.card G) rfl

end PsiQ2
