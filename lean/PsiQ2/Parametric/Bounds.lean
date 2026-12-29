import PsiQ2.Parametric.Hypotheses
import PsiQ2.General.Statements
import PsiQ2.General.CyclicMaximality
import PsiQ2.General.SemidirectIdentities
import PsiQ2.General.SemidirectLemma24
import PsiQ2.General.PrimeIndexArithmetic
import PsiQ2.General.PrimeIndex
import PsiQ2.General.PrimeIndexCase3Divisor
import PsiQ2.General.SylowIndexFour
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Ring.Parity

/-!
# Parametric assembly of the residual bound

This module contains the parametric framework theorem.  Its group-theoretic
inputs are the proved theorem-independent results in `PsiQ2.General`; every
remaining numerical input is an explicit field of `Q2Hypotheses`.  The `q = 3`
numerical instance and the compatibility assembly endpoints live in
`PsiQ2.Q3.Main` and `PsiQ2.Q3.Assembly`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- **A6.** The nilpotent branch of the prime-index trichotomy is directly
excluded by the counterexample hypothesis. -/
theorem false_of_nilpotent_case
    (hnonnil : ¬ Group.IsNilpotent G) (hnil : Group.IsNilpotent G) : False :=
  hnonnil hnil


/-- The largest prime divisor of a non-nilpotent group in the `q²` scope is
strictly larger than the smallest prime divisor `q`. -/
theorem largest_prime_factor_prime_and_gt_minFac {q r : ℕ} (hqprime : q.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hq : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hr : (Fintype.card G).maxPrimeFac = r) :
    r.Prime ∧ q < r := by
  classical
  let n : ℕ := Fintype.card G
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Fintype.card_ne_zero
  have hqdvd : q ∣ n := by
    have hq2dvd : q ^ 2 ∣ n := hq2
    exact dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2dvd
  have hn1 : 1 < n :=
    lt_of_lt_of_le hqprime.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqdvd)
  have hrprime : r.Prime := by
    have hmaxprime := Nat.prime_maxPrimeFac_of_one_lt (n := n) hn1
    rw [← hr]
    exact hmaxprime
  have hrdvd0 : r ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    change r ∣ Fintype.card G
    rw [← hr]
    exact Nat.maxPrimeFac_dvd
  have hrdvd : r ∣ n := by
    simpa [n, Nat.card_eq_fintype_card] using hrdvd0
  have hrne2 : r ≠ 2 := by
    intro h2
    have hrdvdFG : r ∣ Fintype.card G := by
      simpa [n] using hrdvd
    rw [h2] at hrdvdFG
    exact hodd hrdvdFG
  have hrneq : r ≠ q := by
    intro hqr
    apply hnonnil
    haveI : Fact q.Prime := ⟨hqprime⟩
    have hpg : IsPGroup q G := by
      rw [isPGroup_iff_primeFactors_card_subset hqprime.ne_zero]
      intro p hp
      rw [Nat.Prime.primeFactors hqprime]
      rw [Finset.mem_singleton]
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp
      have hpcardF : p ∣ n := by
        simpa [n, Nat.card_eq_fintype_card] using hpdvd
      have hplower : q ≤ p := by
        have hmf := Nat.minFac_le_of_dvd hpprime.two_le hpcardF
        dsimp [n] at hmf
        rw [hq] at hmf
        exact hmf
      have hpupper : p ≤ q := by
        have hpmax0 := Nat.le_maxPrimeFac (by simpa [n, Nat.card_eq_fintype_card] using hn0)
          hpprime hpdvd
        have hpmax : p ≤ (Fintype.card G).maxPrimeFac := by
          simpa [Nat.card_eq_fintype_card] using hpmax0
        rw [hr, hqr] at hpmax
        exact hpmax
      exact le_antisymm hpupper hplower
    exact IsPGroup.isNilpotent hpg
  have hqle : q ≤ r := by
    have hm := Nat.minFac_le_of_dvd hrprime.two_le hrdvd
    dsimp [n] at hm
    rw [hq] at hm
    exact hm
  exact ⟨hrprime, lt_of_le_of_ne hqle (Ne.symm hrneq)⟩


/-- Natural-index form of the parametric Step 1 averaging estimate. -/
theorem exists_zpowers_index_lt_two_of_large_ratio_param {q : ℕ} {c : ℚ}
    (hqprime : q.Prime) (hcpos : 0 < c)
    {G : Type u} [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeff : ((r : ℚ) + 1) < 2 * q * (r : ℚ) * c)
    (hbig : c < psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < 2 * r := by
  obtain ⟨x, hxrat⟩ := small_index_param hqprime hcpos G hq hr hcoeff hbig
  refine ⟨x, ?_⟩
  let C : Subgroup G := Subgroup.zpowers x
  have hcardmul : orderOf x * C.index = Fintype.card G := by
    have hnat := Subgroup.card_mul_index C
    repeat rw [Nat.card_eq_fintype_card] at hnat
    rw [Fintype.card_zpowers] at hnat
    exact hnat
  have horderdvd : orderOf x ∣ Fintype.card G := orderOf_dvd_card (x := x)
  have hdiv : Fintype.card G / orderOf x = C.index := by
    apply Nat.div_eq_of_eq_mul_left (orderOf_pos x)
    rw [mul_comm]
    exact hcardmul.symm
  have hcast : (C.index : ℚ) = (Fintype.card G : ℚ) / (orderOf x : ℚ) := by
    rw [← hdiv]
    exact Nat.cast_div_charZero horderdvd
  have hqidx : (C.index : ℚ) < 2 * (r : ℚ) := by
    rwa [hcast]
  exact_mod_cast hqidx


/-- Natural-index form of the non-strict parametric Step 1 averaging estimate. -/
theorem exists_zpowers_index_lt_two_of_large_ratio_of_ge_param {q : ℕ} {c : ℚ}
    (hqprime : q.Prime) (hcpos : 0 < c)
    {G : Type u} [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeff : ((r : ℚ) + 1) < 2 * q * (r : ℚ) * c)
    (hge : c ≤ psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < 2 * r := by
  obtain ⟨x, hxrat⟩ := small_index_of_ge_param hqprime hcpos G hq hr hcoeff hge
  refine ⟨x, ?_⟩
  let C : Subgroup G := Subgroup.zpowers x
  have hcardmul : orderOf x * C.index = Fintype.card G := by
    have hnat := Subgroup.card_mul_index C
    repeat rw [Nat.card_eq_fintype_card] at hnat
    rw [Fintype.card_zpowers] at hnat
    exact hnat
  have horderdvd : orderOf x ∣ Fintype.card G := orderOf_dvd_card (x := x)
  have hdiv : Fintype.card G / orderOf x = C.index := by
    apply Nat.div_eq_of_eq_mul_left (orderOf_pos x)
    rw [mul_comm]
    exact hcardmul.symm
  have hcast : (C.index : ℚ) = (Fintype.card G : ℚ) / (orderOf x : ℚ) := by
    rw [← hdiv]
    exact Nat.cast_div_charZero horderdvd
  have hqidx : (C.index : ℚ) < 2 * (r : ℚ) := by
    rwa [hcast]
  exact_mod_cast hqidx


/-- Parametric Step 4 setup: a normal Sylow `r`-subgroup has a
Schur–Zassenhaus complement inheriting the `q²` and smallest-prime data. -/
theorem step4_setup_param {q r : ℕ} (hqprime : q.Prime) (hqr : q < r)
    (hrprime : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G)
    (hrdvd : r ∣ Nat.card G)
    (P : Sylow r G) [P.Normal] :
    ∃ F : Subgroup G, Subgroup.IsComplement' (P : Subgroup G) F ∧
      (∃ a : ℕ, 0 < a ∧ Nat.card P = r ^ a) ∧
      Nat.card G = Nat.card P * Nat.card F ∧
      (Nat.card P).Coprime (Nat.card F) ∧
      Odd (Nat.card F) ∧ q ^ 2 ∣ Nat.card F ∧ (Nat.card F).minFac = q := by
  classical
  haveI : Fact r.Prime := ⟨hrprime⟩
  obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime (P.card_coprime_index)
  have hexp : ∃ a : ℕ, 0 < a ∧ Nat.card P = r ^ a := by
    let a : ℕ := (Nat.card G).factorization r
    refine ⟨a, ?_, P.card_eq_multiplicity⟩
    dsimp [a]
    exact hrprime.factorization_pos_of_dvd Nat.card_pos.ne' hrdvd
  have hcardG : Nat.card G = Nat.card P * Nat.card F := hcomp.card_mul_card.symm
  have hcop : (Nat.card P).Coprime (Nat.card F) := by
    have hcardFidx : Nat.card F = (P : Subgroup G).index := hcomp.card_right
    have hcopidx : (Nat.card P).Coprime (P : Subgroup G).index := P.card_coprime_index
    rwa [hcardFidx]
  have hoddF : Odd (Nat.card F) := by
    have hoddGnat : Odd (Nat.card G) := by
      rw [← Nat.not_even_iff_odd]
      intro hev
      have h2G : 2 ∣ Nat.card G := even_iff_two_dvd.mp hev
      have h2FG : 2 ∣ Fintype.card G := by
        simpa [Nat.card_eq_fintype_card] using h2G
      exact hodd h2FG
    exact Odd.of_dvd_nat hoddGnat (Subgroup.card_subgroup_dvd_card F)
  have hq2F : q ^ 2 ∣ Nat.card F := by
    have hq2nat : q ^ 2 ∣ Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using hq2
    have hq2prod : q ^ 2 ∣ Nat.card P * Nat.card F := by
      rwa [← hcardG]
    have hrneq : r ≠ q := by omega
    have hqnotdvdr : ¬ q ∣ r := by
      intro hqdr
      have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hqprime hrprime).mp hqdr
      exact hrneq hreq.symm
    have hr_cop_q2 : r.Coprime (q ^ 2) := by
      have h := hqprime.coprime_pow_of_not_dvd (m := 2) hqnotdvdr
      simpa using h
    have hq2copow : (q ^ 2 : ℕ).Coprime (r ^ ((Nat.card G).factorization r)) := by
      exact Nat.Coprime.pow_right _ hr_cop_q2.symm
    have hq2coP : (q ^ 2 : ℕ).Coprime (Nat.card P) := by
      rw [P.card_eq_multiplicity]
      exact hq2copow
    exact hq2coP.dvd_of_dvd_mul_left hq2prod
  have hminF : (Nat.card F).minFac = q := by
    let s : ℕ := Nat.card F
    have hq2s : q ^ 2 ∣ s := hq2F
    have hsne1 : s ≠ 1 := by
      intro hs1
      rw [hs1] at hq2s
      have hqdiv1 : q ∣ 1 := (dvd_pow_self q (by norm_num : 2 ≠ 0)).trans hq2s
      exact hqprime.ne_one (Nat.dvd_one.mp hqdiv1)
    have hss : s = Nat.card F := rfl
    have hmfprime : (s.minFac).Prime := Nat.minFac_prime hsne1
    have hmfdvd : s.minFac ∣ s := Nat.minFac_dvd s
    have hlower : q ≤ s.minFac := by
      have hmfdvdG : s.minFac ∣ Nat.card G := by
        exact hmfdvd.trans (Subgroup.card_subgroup_dvd_card F)
      have hmfdvdFG : s.minFac ∣ Fintype.card G := by
        simpa [Nat.card_eq_fintype_card] using hmfdvdG
      have hmf := Nat.minFac_le_of_dvd hmfprime.two_le hmfdvdFG
      rw [hqmin] at hmf
      exact hmf
    have hqdvds : q ∣ s := by
      exact (dvd_pow_self q (by norm_num : 2 ≠ 0)).trans hq2s
    have hupper : s.minFac ≤ q := Nat.minFac_le_of_dvd hqprime.two_le hqdvds
    exact le_antisymm hupper hlower
  exact ⟨F, hcomp, hexp, hcardG, hcop, hoddF, hq2F, hminF⟩


/-- Parametric Step 4b: the noncentralising cyclic-Sylow branch is bounded by
the numerical Step 4b hypothesis. -/
theorem step4b_ratio_le_param {q : ℕ} {c : ℚ}
    (Hstep4b : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
      s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
      ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 →
      (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ c)
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (hqr : q < r) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hoddF : Odd (Nat.card F)) (hq2F : q ^ 2 ∣ Nat.card F)
    (hminF : (Nat.card F).minFac = q)
    (hproper : centralizerIn P F ≠ ⊤) :
    psiRatio G ≤ c := by
  classical
  let Z : Subgroup F := centralizerIn P F
  have hratio : psiRatio G =
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi Z : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) := by
    dsimp [Z]
    exact psiRatio_eq_centralizer_ratio_form (P := P) (F := F) hrprime ha hcard hcomp hcop
  have hcardPpow : Fintype.card P = r ^ a := by
    have hnat : Nat.card P = r ^ a := hcard
    simpa [Nat.card_eq_fintype_card] using hnat
  have huval : u r a = (Fintype.card P : ℚ) / psiC (Fintype.card P) := by
    rw [u, hcardPpow]
  have hu0 : 0 ≤ (Fintype.card P : ℚ) / psiC (Fintype.card P) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu1 : (Fintype.card P : ℚ) / psiC (Fintype.card P) ≤ 1 := by
    rw [← huval]
    exact u_le_one hrprime ha
  have hdenFposNat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenFpos : (0 : ℚ) < psiC (Fintype.card F) := by
    exact_mod_cast hdenFposNat
  have hdenFnonneg : (0 : ℚ) ≤ psiC (Fintype.card F) := hdenFpos.le
  have hc : (psi F : ℚ) / psiC (Fintype.card F) ≤ 1 := by
    have hAAI : psi F ≤ psiC (Fintype.card F) := aaiStatement_proved
    have hAAIQ : (psi F : ℚ) ≤ psiC (Fintype.card F) := by
      exact_mod_cast hAAI
    exact (div_le_one hdenFpos).mpr hAAIQ
  have hzle : (psi Z : ℚ) / psiC (Fintype.card F) ≤
      (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) := by
    have hAAI : psi Z ≤ psiC (Fintype.card Z) := aaiStatement_proved
    have hAAIQ : (psi Z : ℚ) ≤ psiC (Fintype.card Z) := by
      exact_mod_cast hAAI
    exact div_le_div_of_nonneg_right hAAIQ hdenFnonneg
  have hcardZdvd : Fintype.card Z ∣ Fintype.card F := by
    have h := Subgroup.card_subgroup_dvd_card Z
    simpa [Nat.card_eq_fintype_card] using h
  have hcardZne : Fintype.card Z ≠ Fintype.card F := by
    intro heq
    have hnat : Nat.card Z = Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using heq
    exact hproper (Subgroup.eq_top_of_card_eq Z hnat)
  have hsodd : Odd (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hoddF
  have hq2s : q ^ 2 ∣ Fintype.card F := by
    simpa [Nat.card_eq_fintype_card] using hq2F
  have hminFft : (Fintype.card F).minFac = q := by
    simpa [Nat.card_eq_fintype_card] using hminF
  obtain ⟨ℓ, hℓprime, hℓidx, hℓpred⟩ :=
    exists_prime_dvd_index_centralizerIn_and_dvd_pred
      (P := P) (F := F) hrprime ha hcard hcop hproper
  have hidxeq : Z.index = Fintype.card F / Fintype.card Z := by
    have h := Subgroup.index_eq_card_div Z
    simpa [Nat.card_eq_fintype_card] using h
  have hℓquot : ℓ ∣ Fintype.card F / Fintype.card Z := by
    rwa [hidxeq] at hℓidx
  have hidxdvd : Z.index ∣ Fintype.card F := by
    have h := Z.index_dvd_card
    simpa [Nat.card_eq_fintype_card] using h
  have hℓdvdF : ℓ ∣ Fintype.card F := hℓidx.trans hidxdvd
  have hqleℓ : q ≤ ℓ := by
    have hm := Nat.minFac_le_of_dvd hℓprime.two_le hℓdvdF
    rw [hminFft] at hm
    exact hm
  have hnum := Hstep4b r a (Fintype.card F) (Fintype.card Z) ℓ
    hrprime hqr ha hsodd hminFft hq2s hcardZdvd hcardZne
    hℓprime hqleℓ hℓquot hℓpred
  have hcoef : 0 ≤ 1 - (Fintype.card P : ℚ) / psiC (Fintype.card P) :=
    sub_nonneg.mpr hu1
  have hterm1 := mul_le_mul_of_nonneg_left hzle hcoef
  have hterm2 := mul_le_mul_of_nonneg_left hc hu0
  calc
    psiRatio G = (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi Z : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) := hratio
    _ ≤ (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) * 1 :=
      add_le_add hterm1 hterm2
    _ = (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) + u r a := by
      rw [huval]
      ring
    _ ≤ c := hnum


/-- Parametric Step 4a: in the fully centralising case, the induction
hypothesis applied to the complement contradicts the large-ratio assumption. -/
theorem step4a_false_of_centralising_complement_param {q : ℕ} {c : ℚ}
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (ha : 0 < a) (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcardG : Nat.card G = Nat.card P * Nat.card F)
    (hoddF : Odd (Nat.card F)) (hq2F : q ^ 2 ∣ Nat.card F)
    (hminF : (Nat.card F).minFac = q)
    (hcentral : ∀ f : F, f ∈ centralizerIn P F)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hbig : c < psiRatio G)
    (hrec : ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H < Fintype.card G → ResidualQ2ParamStatement q c H) :
    False := by
  classical
  have hFnil : ¬ Group.IsNilpotent F :=
    not_nilpotent_of_centralising_complement (G := G) hcomp hcentral hnonnil
  have hoddFf : ¬ 2 ∣ Fintype.card F := by
    intro h2
    have h2nat : 2 ∣ Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using h2
    exact hoddF.not_two_dvd_nat h2nat
  have hq2Ff : q ^ 2 ∣ Fintype.card F := by
    simpa [Nat.card_eq_fintype_card] using hq2F
  have hminFf : (Fintype.card F).minFac = q := by
    simpa [Nat.card_eq_fintype_card] using hminF
  have hcardPpow : Fintype.card P = r ^ a := by
    have hnat : Nat.card P = r ^ a := hcard
    simpa [Nat.card_eq_fintype_card] using hnat
  have hcardPgt1 : 1 < Fintype.card P := by
    rw [hcardPpow]
    exact Nat.one_lt_pow ha.ne' hrprime.one_lt
  have hcardlt : Fintype.card F < Fintype.card G := by
    have hcardGft : Fintype.card G = Fintype.card P * Fintype.card F := by
      have h := hcardG
      repeat rw [Nat.card_eq_fintype_card] at h
      exact h
    rw [hcardGft]
    exact lt_mul_of_one_lt_left Fintype.card_pos hcardPgt1
  have hres : psiRatio F ≤ c :=
    hrec hcardlt hoddFf hminFf hq2Ff hFnil
  have hratioeq : psiRatio G = psiRatio F :=
    psiRatio_eq_of_centralising_complement (P := P) (F := F) hrprime ha hcard hcomp hcop hcentral
  have hle : psiRatio G ≤ c := by
    rwa [hratioeq]
  exact not_lt_of_ge hle hbig


/-- The parametric Step 4 branch: a cyclic normal Sylow `r`-subgroup, its
Schur–Zassenhaus complement, and the centralising/noncentralising dichotomy. -/
theorem step4_false_param {q : ℕ} {c : ℚ} (hqprime : q.Prime)
    (Hstep4b : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
      s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
      ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 →
      (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ c)
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hrdvd : r ∣ Nat.card G)
    (P : Sylow r G) [P.Normal] [IsCyclic P]
    (hbig : c < psiRatio G)
    (hrec : ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H < Fintype.card G → ResidualQ2ParamStatement q c H) :
    False := by
  classical
  obtain ⟨F, hcomp, hexp, hcardG, hcop, hoddF, hq2F, hminF⟩ :=
    step4_setup_param (G := G) hqprime hqr hrprime hodd hqmin hq2 hrdvd P
  obtain ⟨a, ha, hcard⟩ := hexp
  by_cases hcentral : ∀ f : F, f ∈ centralizerIn P F
  · exact step4a_false_of_centralising_complement_param
      (G := G) (P := (P : Subgroup G)) (F := F) hrprime ha hcard hcomp hcop hcardG hoddF hq2F hminF
      hcentral hnonnil hbig hrec
  · push_neg at hcentral
    obtain ⟨f, hf⟩ := hcentral
    have hproper : centralizerIn P F ≠ ⊤ := by
      intro htop
      have hfmem : f ∈ centralizerIn P F := by
        rw [htop]
        trivial
      exact hf hfmem
    have hle : psiRatio G ≤ c :=
      step4b_ratio_le_param (G := G) (P := (P : Subgroup G)) (F := F)
        Hstep4b hrprime hqr ha hcard hcomp hcop hoddF hq2F hminF hproper
    exact not_lt_of_ge hle hbig


/-- Case-(iii) ratio bound with the final numerical estimate supplied directly.
This is the shared core of the v1 and v2 exceptional-case wrappers. -/
theorem psiRatio_lt_of_primeIndexCase3_core {q : ℕ} {c : ℚ}
    {r : ℕ} (hhlm : hlmF (r : ℚ) ≤ c)
    (hrprime : r.Prime) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F) :
    psiRatio G < c := by
  classical
  have hrne2 : r ≠ 2 := by omega
  have hcase0 := hcase
  rcases hcase with ⟨_hPnorm, hcomp, a, b, y, α, k, hsup, hyF, hα, hoa, hob,
    hoycop, hcomm, hinter, hya, hyb, hknot⟩
  have hcycF : IsCyclic F := by
    exact (Subgroup.isCyclic_iff_exists_zpowers_eq F).mpr ⟨y, hyF⟩
  letI : IsCyclic F := hcycF
  have hpsiF : psi F = psiC (Fintype.card F) := psi_of_cyclic F
  have hcardG : Fintype.card G = Fintype.card P * Fintype.card F := by
    have hnat := hcomp.card_mul_card
    repeat rw [Nat.card_eq_fintype_card] at hnat
    exact hnat.symm
  have hcardFidx : Nat.card F = (P : Subgroup G).index := hcomp.card_right
  have hcopidx : (Nat.card P).Coprime (P : Subgroup G).index := by
    haveI : Fact r.Prime := ⟨hrprime⟩
    exact P.card_coprime_index
  have hcop : (Fintype.card P).Coprime (Fintype.card F) := by
    have hcopNat : (Nat.card P).Coprime (Nat.card F) := by
      rw [hcardFidx]
      exact hcopidx
    simpa [Nat.card_eq_fintype_card] using hcopNat
  have hl24nat : psi G < psi P * psi F := lemma24Statement_proved hrprime hrne2 hcase0
  have hl24q : (psi G : ℚ) < (psi P : ℚ) * psi F := by
    exact_mod_cast hl24nat
  have hdenFposNat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenFpos : (0 : ℚ) < psiC (Fintype.card F) := by
    exact_mod_cast hdenFposNat
  have hdenFne : (psiC (Fintype.card F) : ℚ) ≠ 0 := hdenFpos.ne'
  have hdenprodpos : (0 : ℚ) < (psiC (Fintype.card P) : ℚ) * psiC (Fintype.card F) := by
    have hpposNat : 0 < psiC (Fintype.card P) := psiC_pos Fintype.card_ne_zero
    have hppos : (0 : ℚ) < psiC (Fintype.card P) := by
      exact_mod_cast hpposNat
    exact mul_pos hppos hdenFpos
  have hratio_lt : psiRatio G < psiRatio P := by
    rw [psiRatio, hcardG, psiC_mul_coprime hcop, Nat.cast_mul]
    calc
      (psi G : ℚ) / ((psiC (Fintype.card P) : ℚ) * psiC (Fintype.card F)) <
          ((psi P : ℚ) * psi F) /
            ((psiC (Fintype.card P) : ℚ) * psiC (Fintype.card F)) :=
        div_lt_div_of_pos_right hl24q hdenprodpos
      _ = (psi P : ℚ) / psiC (Fintype.card P) := by
        rw [hpsiF]
        exact mul_div_mul_right _ _ hdenFne
      _ = psiRatio P := rfl
  have hcardP : Fintype.card P = r^α :=
    card_zpower_pair_case3 hα hsup hoa hob hcomm hinter
  have hdirect : (psi P : ℚ) / psiC (r^α) ≤ hlmF (r : ℚ) :=
    psiRatio_case3_sylow_le_hlmF hrprime hrge5 hα hsup hoa hob hcomm hinter
  have hPbound : psiRatio P ≤ hlmF (r : ℚ) := by
    rw [psiRatio, hcardP]
    exact hdirect
  have hltc : psiRatio G < c :=
    lt_of_lt_of_le hratio_lt (hPbound.trans hhlm)
  exact hltc


/-- Parametric form of the exceptional prime-index case-(iii) ratio bound. -/
theorem psiRatio_lt_of_primeIndexCase3_param {q : ℕ} {c : ℚ}
    (Hcase3 : ∀ r : ℕ, r.Prime → q < r → hlmF (r : ℚ) ≤ c)
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F) :
    psiRatio G < c :=
  psiRatio_lt_of_primeIndexCase3_core (G := G) (q := q) (Hcase3 r hrprime hqr)
    hrprime hrge5 P F hcase

/-- Sharper v2 form of the exceptional case-(iii) ratio bound.  The numerical
estimate is invoked only after the case-(iii) configuration produces the
required prime divisor of `r - 1`. -/
theorem psiRatio_lt_of_primeIndexCase3_v2 {q : ℕ} {c : ℚ}
    (Hcase3 : ∀ r : ℕ, r.Prime → q < r →
      (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) → hlmF (r : ℚ) ≤ c)
    (hqmin : (Fintype.card G).minFac = q)
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F) :
    psiRatio G < c := by
  have hℓ := exists_prime_dvd_sub_one_of_primeIndexCase3 (G := G) hrprime hqmin hcase
  exact psiRatio_lt_of_primeIndexCase3_core (G := G) (q := q)
    (Hcase3 r hrprime hqr hℓ) hrprime hrge5 P F hcase


/-- Parametric form of the exceptional prime-index case-(iii) contradiction. -/
theorem false_of_primeIndexCase3_param {q : ℕ} {c : ℚ}
    (Hcase3 : ∀ r : ℕ, r.Prime → q < r → hlmF (r : ℚ) ≤ c)
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F)
    (hbig : c < psiRatio G) :
    False := by
  have hltc := psiRatio_lt_of_primeIndexCase3_param (G := G) Hcase3 hrprime hqr hrge5 P F hcase
  exact (not_lt_of_ge hltc.le) hbig


/-- Non-strict form of the exceptional prime-index case-(iii) contradiction. -/
theorem false_of_primeIndexCase3_of_ge_param {q : ℕ} {c : ℚ}
    (Hcase3 : ∀ r : ℕ, r.Prime → q < r → hlmF (r : ℚ) ≤ c)
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F)
    (hge : c ≤ psiRatio G) :
    False := by
  have hltc := psiRatio_lt_of_primeIndexCase3_param (G := G) Hcase3 hrprime hqr hrge5 P F hcase
  exact not_le_of_gt hltc hge


/-- Strict v2 exceptional-case contradiction. -/
theorem false_of_primeIndexCase3_with_dvd {q : ℕ} {c : ℚ}
    (Hcase3 : ∀ r : ℕ, r.Prime → q < r →
      (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) → hlmF (r : ℚ) ≤ c)
    (hqmin : (Fintype.card G).minFac = q)
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F)
    (hbig : c < psiRatio G) :
    False := by
  have hltc := psiRatio_lt_of_primeIndexCase3_v2 (G := G) Hcase3 hqmin
    hrprime hqr hrge5 P F hcase
  exact (not_lt_of_ge hltc.le) hbig

/-- Non-strict v2 exceptional-case contradiction. -/
theorem false_of_primeIndexCase3_of_ge_with_dvd {q : ℕ} {c : ℚ}
    (Hcase3 : ∀ r : ℕ, r.Prime → q < r →
      (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) → hlmF (r : ℚ) ≤ c)
    (hqmin : (Fintype.card G).minFac = q)
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F)
    (hge : c ≤ psiRatio G) :
    False := by
  have hltc := psiRatio_lt_of_primeIndexCase3_v2 (G := G) Hcase3 hqmin
    hrprime hqr hrge5 P F hcase
  exact not_le_of_gt hltc hge


/-- The parametric residual bound.  All group-theoretic inputs are the proved
general structural theorems; every numerical constant needed by the assembly is
supplied by `Q2HypothesesV2`. -/
theorem parametric_bound_v2 {q : ℕ} {c : ℚ} (H : Q2HypothesesV2 q c)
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
      have hrne2 : r ≠ 2 :=
        ne_of_gt (lt_of_le_of_lt H.q_prime.two_le hqr)
      have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
      obtain ⟨tr, htr⟩ := hrodd
      have hqodd : Odd q := H.q_prime.odd_of_ne_two H.q_odd
      obtain ⟨tq, htq⟩ := hqodd
      have hqge3 : 3 ≤ q := by
        have hq2le : 2 ≤ q := H.q_prime.two_le
        omega
      have hrge5 : 5 ≤ r := by omega
      have hrdvd : r ∣ Nat.card Htype := by
        have h0 : r ∣ Fintype.card Htype := by
          rw [← hrdef]
          exact Nat.maxPrimeFac_dvd
        simpa [Nat.card_eq_fintype_card] using h0
      have hoddNat : ¬ 2 ∣ Nat.card Htype := by
        intro h2
        exact hodd (by simpa [Nat.card_eq_fintype_card] using h2)
      obtain ⟨x, hxlt⟩ :=
        exists_zpowers_index_lt_two_of_large_ratio_param (G := Htype)
          H.q_prime H.c_pos hqmin hrdef (H.step1 r hrprime hqr) hbig
      by_cases hdiv : r ∣ (Subgroup.zpowers x).index
      · have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
        have hidxeq : (Subgroup.zpowers x).index = r :=
          zpowers_index_eq_of_dvd_of_lt_two_mul hrprime hidxpos hdiv hxlt
        obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
          thm31Statement_proved hrdef x hidxeq
        rcases htri with hPcyclic | hnil | hcase3
        · letI := hPnormal
          letI := hPcyclic
          exact step4_false_param (G := Htype) H.q_prime H.step4b hrprime hqr
            hodd hqmin hq2 hnonnil hrdvd P hbig hrec
        · exact false_of_nilpotent_case (G := Htype) hnonnil hnil
        · exact false_of_primeIndexCase3_with_dvd (G := Htype) H.case3 hqmin hrprime hqr hrge5
            P F hcase3 hbig
      · obtain ⟨P, hPnormal, hPcyclic⟩ :=
          exists_normal_cyclic_sylow_of_small_index (G := Htype) hrprime hrdvd hoddNat
            x hxlt hdiv
        letI := hPnormal
        letI := hPcyclic
        exact step4_false_param (G := Htype) H.q_prime H.step4b hrprime hqr
          hodd hqmin hq2 hnonnil hrdvd P hbig hrec
  exact key (Fintype.card G) rfl


/-- The v3 parametric residual bound.  Step 1′ gives a cyclic subgroup of
index below `4r`; the additional non-normal Sylow case is excluded by the
general Burnside-complement estimate and the `nonnormal` numerical field. -/
theorem parametric_bound_v3 {q : ℕ} {c : ℚ} (H : Q2HypothesesV3 q c)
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
        exists_zpowers_index_lt_four_of_large_ratio_param (G := Htype)
          H.q_prime H.c_pos hqmin hrdef (H.step1 r hrprime hqr) hbig
      have htri1 := step1_prime_trichotomy H.q_prime H.q_ge_five hrprime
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
      · obtain ⟨P, hPcyclic, hcount, hNC⟩ := hexceptional
        have hminmax : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Fintype.card Htype → q ≤ ℓ ∧ ℓ ≤ r := by
          intro ℓ hℓprime hℓdvd
          constructor
          · have hminle : (Fintype.card Htype).minFac ≤ ℓ :=
              Nat.minFac_le_of_dvd hℓprime.two_le hℓdvd
            rwa [hqmin] at hminle
          · have hcardne : Fintype.card Htype ≠ 0 := Fintype.card_ne_zero
            rw [← hrdef]
            exact Nat.le_maxPrimeFac hcardne hℓprime hℓdvd
        have hnonnormbound :=
          psiRatio_le_of_card_sylow_eq_two_mul_add_one (G := Htype)
            H.q_prime hrprime hodd hminmax hrdvdF P hNC hcount
        have hradd2 : q + 2 ≤ r :=
          add_two_le_of_odd_primes_lt H.q_prime H.q_ge_five hrprime hqr
        have hfirstle :=
          inv_sq_sub_add_one_le_of_ge_add_two (q := q) (r := r) hradd2
        have hboundle : 1 / ((r : ℚ) ^ 2 - r + 1) + ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 ≤
            1 / ((q : ℚ) ^ 2 + 3 * q + 3) + ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 :=
          add_le_add hfirstle le_rfl
        have hpsilt : psiRatio Htype < c :=
          lt_of_le_of_lt (hnonnormbound.trans hboundle) H.nonnormal
        exact (lt_irrefl c) (lt_trans hbig hpsilt)
  exact key (Fintype.card G) rfl

/-- The parametric residual bound.  All group-theoretic inputs are the proved
general structural theorems; every numerical constant needed by the assembly is
supplied by `Q2Hypotheses`. -/
theorem parametric_bound {q : ℕ} {c : ℚ} (H : Q2Hypotheses q c)
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2ParamStatement q c G :=
  parametric_bound_v2 H.toV2 G

end PsiQ2
