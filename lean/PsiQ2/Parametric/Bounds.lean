import PsiQ2.General.Statements
import PsiQ2.General.CyclicMaximality
import PsiQ2.General.SemidirectIdentities
import PsiQ2.General.PrimeIndexArithmetic
import PsiQ2.General.PrimeIndex
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp

/-!
# Assembly of the residual bound

This module currently contains the `q = 3` assembly chain factored out of the
structural modules.  It is the staging point for the parametric framework
theorem; hard-coded constants are instantiated in `PsiQ2.Q3.Main`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Natural-index form of draft Step 1, obtained from the fully proved rational
estimate `small_index`. -/
theorem exists_zpowers_index_lt_two_of_large_ratio {G : Type u} [Group G] [Fintype G]
    {r : ℕ}
    (h3 : (Fintype.card G).minFac = 3)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hbig : (679 / 2623 : ℚ) < psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < 2 * r := by
  obtain ⟨x, hxrat⟩ := small_index G h3 hr hbig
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
  have hq : (C.index : ℚ) < 2 * (r : ℚ) := by
    rwa [hcast]
  exact_mod_cast hq

/-- **A1.** In a non-nilpotent odd-order counterexample whose smallest prime
factor is `3`, the largest prime factor is prime and at least `5`. -/
theorem r_ge_five {r : ℕ}
    (hodd : ¬ 2 ∣ Fintype.card G)
    (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hr : (Fintype.card G).maxPrimeFac = r) :
    r.Prime ∧ 5 ≤ r := by
  classical
  let n : ℕ := Fintype.card G
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Fintype.card_ne_zero
  have h3dvd : 3 ∣ n := by
    dsimp [n]
    rw [← h3]
    exact Nat.minFac_dvd _
  have hn1 : 1 < n := lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h3dvd)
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
  have hrne3 : r ≠ 3 := by
    intro h3r
    apply hnonnil
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hpg : IsPGroup 3 G := by
      rw [isPGroup_iff_primeFactors_card_subset (show 3 ≠ 0 by norm_num)]
      intro q hq
      rw [Nat.Prime.primeFactors Nat.prime_three]
      rw [Finset.mem_singleton]
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqdvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq
      have hqcardF : q ∣ n := by
        simpa [n, Nat.card_eq_fintype_card] using hqdvd
      have hqlower : 3 ≤ q := by
        have hmf := Nat.minFac_le_of_dvd hqprime.two_le hqcardF
        dsimp [n] at hmf
        rw [h3] at hmf
        exact hmf
      have hqupper : q ≤ 3 := by
        have hqmax0 := Nat.le_maxPrimeFac (by simpa [n, Nat.card_eq_fintype_card] using hn0)
          hqprime hqdvd
        have hqmax : q ≤ (Fintype.card G).maxPrimeFac := by
          simpa [Nat.card_eq_fintype_card] using hqmax0
        rw [hr, h3r] at hqmax
        exact hqmax
      exact le_antisymm hqupper hqlower
    exact IsPGroup.isNilpotent hpg
  have hrge5 : 5 ≤ r := by
    have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
    obtain ⟨k, hk⟩ := hrodd
    have htwo : 2 ≤ r := hrprime.two_le
    omega
  exact ⟨hrprime, hrge5⟩



/-- **A7 (Step 4 setup).**  A normal Sylow `r`-subgroup has a
Schur–Zassenhaus complement, together with the arithmetic facts needed in the
`q²` descent. -/
theorem step4_setup {r : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G)
    (hrdvd : r ∣ Nat.card G)
    (P : Sylow r G) [P.Normal] :
    ∃ F : Subgroup G, Subgroup.IsComplement' (P : Subgroup G) F ∧
      (∃ a : ℕ, 0 < a ∧ Nat.card P = r ^ a) ∧
      Nat.card G = Nat.card P * Nat.card F ∧
      (Nat.card P).Coprime (Nat.card F) ∧
      Odd (Nat.card F) ∧ 9 ∣ Nat.card F ∧ (Nat.card F).minFac = 3 := by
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
  have h9F : 9 ∣ Nat.card F := by
    have h9nat : 9 ∣ Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using h9
    have h9prod : 9 ∣ Nat.card P * Nat.card F := by
      rwa [← hcardG]
    have hrne3 : r ≠ 3 := by omega
    have h3notdvdr : ¬ 3 ∣ r := by
      intro h3r
      have hreq3 : 3 = r := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hrprime).mp h3r
      exact hrne3 hreq3.symm
    have hr_cop_9 : r.Coprime 9 := by
      have h := Nat.prime_three.coprime_pow_of_not_dvd (m := 2) h3notdvdr
      simpa using h
    have h9copow : (9 : ℕ).Coprime (r ^ ((Nat.card G).factorization r)) := by
      exact Nat.Coprime.pow_right _ hr_cop_9.symm
    have h9coP : (9 : ℕ).Coprime (Nat.card P) := by
      rw [P.card_eq_multiplicity]
      exact h9copow
    exact h9coP.dvd_of_dvd_mul_left h9prod
  have hminF : (Nat.card F).minFac = 3 := by
    let s : ℕ := Nat.card F
    have h9s : 9 ∣ s := h9F
    have hsne1 : s ≠ 1 := by
      intro hs1
      rw [hs1] at h9s
      norm_num at h9s
    have hss : s = Nat.card F := rfl
    have hsodd : Odd s := hoddF
    have hmfprime : (s.minFac).Prime := Nat.minFac_prime hsne1
    have hmfdvd : s.minFac ∣ s := Nat.minFac_dvd s
    have hmfne2 : s.minFac ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ s := by
        rw [← h2]
        exact hmfdvd
      exact hsodd.not_two_dvd_nat h2dvd
    have hlower : 3 ≤ s.minFac := by
      have h2le : 2 ≤ s.minFac := hmfprime.two_le
      omega
    have h3dvds : 3 ∣ s := dvd_trans (by norm_num : 3 ∣ 9) h9s
    have hupper : s.minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) h3dvds
    exact le_antisymm hupper hlower
  exact ⟨F, hcomp, hexp, hcardG, hcop, hoddF, h9F, hminF⟩




/-- **A9.** Nontrivial coprime conjugation action on a cyclic Sylow
`r`-subgroup forces `r ≥ 7`. -/
theorem r_ge_seven_of_not_centralised {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (ha : 0 < a) (hcard : Nat.card P = r ^ a)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hoddF : Odd (Nat.card F))
    {f : F} (hf : f ∉ centralizerIn P F) :
    7 ≤ r := by
  classical
  let φ : MulAut P := MulAut.conjNormal (G := G) (H := P) (f : G)
  have hφcoprime : (orderOf φ).Coprime r :=
    conj_aut_coprime_order (P := P) (F := F) hrprime ha hcard hcop f
  have hφne : φ ≠ 1 := by
    intro hφ1
    apply hf
    rw [mem_centralizerIn]
    intro x
    have hxφ : φ x = x := by
      rw [hφ1]
      rfl
    have hxG : (f : G) * (x : G) * (f : G)⁻¹ = (x : G) := by
      have hv := congrArg Subtype.val hxφ
      simpa [φ, MulAut.conjNormal_apply] using hv
    have hcomm : (f : G) * (x : G) = (x : G) * (f : G) := by
      calc
        (f : G) * (x : G) = ((f : G) * (x : G) * (f : G)⁻¹) * (f : G) := by group
        _ = (x : G) * (f : G) := by rw [hxG]
    exact hcomm.symm
  have horddvdF : orderOf φ ∣ Nat.card F := by
    have h1 := orderOf_map_dvd (MulAut.conjNormal (G := G) (H := P)) (f : G)
    rw [Subgroup.orderOf_coe] at h1
    exact h1.trans (orderOf_dvd_natCard (f : F))
  have hordodd : Odd (orderOf φ) := Odd.of_dvd_nat hoddF horddvdF
  have hordne1 : orderOf φ ≠ 1 := by
    intro h1
    exact hφne ((orderOf_eq_one_iff).mp h1)
  have horddvdAut : orderOf φ ∣ r ^ (a - 1) * (r - 1) := by
    have h := orderOf_dvd_natCard φ
    rwa [IsCyclic.card_mulAut P, hcard, Nat.totient_prime_pow hrprime ha] at h
  have horddvd : orderOf φ ∣ r - 1 := by
    exact (Nat.Coprime.pow_right (a - 1) hφcoprime).dvd_of_dvd_mul_left horddvdAut
  have hmge3 : 3 ≤ orderOf φ := by
    obtain ⟨k, hk⟩ := hordodd
    have hmpos : 0 < orderOf φ := orderOf_pos φ
    omega
  have hrne2 : r ≠ 2 := by
    intro h2
    have hdvd1 : orderOf φ ∣ 1 := by
      simpa [h2] using horddvd
    exact hordne1 (Nat.eq_one_of_dvd_one hdvd1)
  have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
  obtain ⟨t, ht⟩ := hrodd
  have hreven : Even (r - 1) := by
    use t
    omega
  obtain ⟨q, hq⟩ := horddvd
  have hqeven : Even q := by
    by_contra hqnoteven
    have hqodd : Odd q := Nat.not_even_iff_odd.mp hqnoteven
    have hprododd : Odd (orderOf φ * q) := Nat.odd_mul.mpr ⟨hordodd, hqodd⟩
    have hm1odd : Odd (r - 1) := by
      rw [hq]
      exact hprododd
    exact (Nat.not_even_iff_odd.mpr hm1odd) hreven
  have hqpos : 0 < q := by
    by_contra hq0
    have hqz : q = 0 := by omega
    rw [hqz, mul_zero] at hq
    have hrle1 : r ≤ 1 := by omega
    have hrg1 : 1 < r := hrprime.one_lt
    omega
  have hqge2 : 2 ≤ q := by
    have h2q : 2 ∣ q := even_iff_two_dvd.mp hqeven
    exact Nat.le_of_dvd hqpos h2q
  have hm1ge6 : 6 ≤ r - 1 := by
    calc
      r - 1 = orderOf φ * q := hq
      _ ≥ 3 * 2 := Nat.mul_le_mul hmge3 hqge2
      _ = 6 := by norm_num
  omega


/-- **A10 (Step 4b ratio form).**  The semidirect sum identity rewritten as
`(1-u)z + uc`, with `u`, `z` and `c` as in the draft. -/
theorem psiRatio_eq_centralizer_ratio_form {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (ha : 0 < a) (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F)) :
    psiRatio G =
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi (centralizerIn P F) : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) := by
  classical
  let Z : Subgroup F := centralizerIn P F
  have hid := psi_eq_of_prime_power_complement
    (P := P) (F := F) hrprime ha hcard hcomp hcop
  have hsplit :
      (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf f) +
          (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f) = psi F := by
    simpa [psi] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset F) (fun f => f ∈ Z) (fun f => orderOf f)
  have hcent :
      (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf f) = psi Z := by
    have h := sum_orderOf_filter_centralizerIn_eq_psi P F
    have hsumeq :
        (∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf f) =
          ∑ f ∈ (Finset.univ : Finset F) with f ∈ Z, orderOf (f : G) := by
      refine Finset.sum_congr rfl ?_
      intro f hf
      exact (Subgroup.orderOf_coe f).symm
    rw [hsumeq]
    dsimp [Z]
    exact h
  have hsplitZ : (psi Z : ℕ) +
      (∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f) = psi F := by
    rwa [← hcent]
  have hnonQ :
      ((∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f : ℕ) : ℚ) =
        (psi F : ℚ) - psi Z := by
    have hsplitQ : (psi Z : ℚ) +
        ((∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f : ℕ) : ℚ) = psi F := by
      exact_mod_cast hsplitZ
    linarith
  have hidQ :
      (psi G : ℚ) = (psi P : ℚ) * psi Z +
        (Fintype.card P : ℚ) * ((psi F : ℚ) - psi Z) := by
    have h0 : (psi G : ℚ) = (psi P : ℚ) * psi Z +
        (Fintype.card P : ℚ) *
          ((∑ f ∈ (Finset.univ : Finset F) with f ∉ Z, orderOf f : ℕ) : ℚ) := by
      dsimp [Z] at hid ⊢
      exact_mod_cast hid
    rw [hnonQ] at h0
    exact h0
  have hcardG : Fintype.card G = Fintype.card P * Fintype.card F := by
    have hnat := hcomp.card_mul_card
    repeat rw [Nat.card_eq_fintype_card] at hnat
    exact hnat.symm
  have hcopFT : (Fintype.card P).Coprime (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hcop
  have hpsiP : psi P = psiC (Fintype.card P) := psi_of_cyclic P
  have hdenPnat : 0 < psiC (Fintype.card P) := psiC_pos Fintype.card_ne_zero
  have hdenFnat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenP : (psiC (Fintype.card P) : ℚ) ≠ 0 := by
    exact_mod_cast hdenPnat.ne'
  have hdenF : (psiC (Fintype.card F) : ℚ) ≠ 0 := by
    exact_mod_cast hdenFnat.ne'
  rw [psiRatio, hidQ, hpsiP, hcardG, psiC_mul_coprime hcopFT]
  dsimp [Z]
  exact (by
    push_cast
    field_simp [hdenP, hdenF]
    ring)


/-- **A11 (Step 4b bounds).**  In the noncentralising case, the three
`u`, `z`, `c` estimates give the residual `679/2623` bound. -/
theorem step4b_ratio_le
    (H_AAI : AAIStatement.{u})
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (hrge7 : 7 ≤ r) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hoddF : Odd (Nat.card F)) (h9F : 9 ∣ Nat.card F)
    (hproper : centralizerIn P F ≠ ⊤) :
    psiRatio G ≤ 679 / 2623 := by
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
  have hu0 : 0 ≤ (Fintype.card P : ℚ) / psiC (Fintype.card P) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu : (Fintype.card P : ℚ) / psiC (Fintype.card P) ≤ 7 / 43 := by
    have hub := u_bound hrprime hrge7 ha
    rwa [← hcardPpow] at hub
  have hz0 : 0 ≤ (psi Z : ℚ) / psiC (Fintype.card F) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdenFposNat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenFpos : (0 : ℚ) < psiC (Fintype.card F) := by
    exact_mod_cast hdenFposNat
  have hdenFnonneg : (0 : ℚ) ≤ psiC (Fintype.card F) := hdenFpos.le
  have hc : (psi F : ℚ) / psiC (Fintype.card F) ≤ 1 := by
    have hAAI : psi F ≤ psiC (Fintype.card F) := H_AAI
    have hAAIQ : (psi F : ℚ) ≤ psiC (Fintype.card F) := by
      exact_mod_cast hAAI
    exact (div_le_one hdenFpos).mpr hAAIQ
  have hzZ : (psi Z : ℚ) / psiC (Fintype.card F) ≤
      (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) := by
    have hAAI : psi Z ≤ psiC (Fintype.card Z) := H_AAI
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
  have h9s : 9 ∣ Fintype.card F := by
    simpa [Nat.card_eq_fintype_card] using h9F
  have hzb := z_bound hsodd h9s hcardZdvd hcardZne
  have hz : (psi Z : ℚ) / psiC (Fintype.card F) ≤ 7 / 61 := hzZ.trans hzb
  rw [hratio]
  exact final_arith hu0 hu hz0 hz hc


/-- In case (iii) of the prime-index trichotomy, the Sylow `r`-subgroup is not
cyclic: the cyclic factors generated by `a` and `b` would otherwise have to be
nested, contradicting their trivial intersection. -/
theorem not_isCyclic_of_primeIndexCase3 {P F : Subgroup G} {r : ℕ}
    (hrprime : r.Prime) (hcase : PrimeIndexCase3 r P F) :
    ¬ IsCyclic P := by
  classical
  rcases hcase with ⟨_hPnorm, _hcomp, a, b, y, α, k, hsup, _hyF, hα, hoa, hob,
    _hoycop, _hcomm, hinter, _hya, _hyb, _hknot⟩
  intro hcycP
  have haP : a ∈ P := by
    have hzle : Subgroup.zpowers a ≤ P := by
      rw [← hsup]
      exact le_sup_left
    exact hzle (Subgroup.mem_zpowers a)
  have hbP : b ∈ P := by
    have hzle : Subgroup.zpowers b ≤ P := by
      rw [← hsup]
      exact le_sup_right
    exact hzle (Subgroup.mem_zpowers b)
  let aP : P := ⟨a, haP⟩
  let bP : P := ⟨b, hbP⟩
  have hcarda : Nat.card (Subgroup.zpowers aP) = r ^ (α - 1) := by
    rw [Nat.card_zpowers]
    change orderOf aP = r ^ (α - 1)
    rw [Subgroup.orderOf_mk]
    exact hoa
  have hcardb : Nat.card (Subgroup.zpowers bP) = r := by
    rw [Nat.card_zpowers]
    change orderOf bP = r
    rw [Subgroup.orderOf_mk]
    exact hob
  have hdvd : Nat.card (Subgroup.zpowers bP) ∣ Nat.card (Subgroup.zpowers aP) := by
    rw [hcarda, hcardb]
    exact dvd_pow_self r (by omega : α - 1 ≠ 0)
  have hbaP : Subgroup.zpowers bP ≤ Subgroup.zpowers aP := by
    exact (IsCyclic.subgroup_le_iff_card_dvd).mpr hdvd
  have hbaG : Subgroup.zpowers b ≤ Subgroup.zpowers a := by
    have hmap := Subgroup.map_mono (f := P.subtype) hbaP
    rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at hmap
    change Subgroup.zpowers b ≤ Subgroup.zpowers a at hmap
    exact hmap
  have hinf : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers b :=
    inf_eq_right.mpr hbaG
  have hzbot : Subgroup.zpowers b = ⊥ := by
    rw [← hinf]
    exact hinter
  have hb1 : b = 1 := Subgroup.zpowers_eq_bot.mp hzbot
  have hor1 : orderOf b = 1 := by
    rw [hb1]
    exact orderOf_one
  have hr1 : r = 1 := by
    rw [← hob]
    exact hor1
  exact hrprime.one_lt.ne' hr1


/-- The least prime divisor of a noncyclic Sylow `r`-subgroup is `r`. -/
theorem minFac_card_sylow_of_not_cyclic {r : ℕ} (hrprime : r.Prime)
    (P : Sylow r G) (hnc : ¬ IsCyclic P) :
    (Fintype.card P).minFac = r := by
  classical
  haveI : Fact r.Prime := ⟨hrprime⟩
  obtain ⟨e, he⟩ := P.isPGroup.exists_card_eq
  have hene : e ≠ 0 := by
    intro he0
    have hcard1 : Nat.card P = 1 := by
      rw [he, he0, pow_zero]
    have hsub : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hcard1).1
    letI := hsub
    exact hnc isCyclic_of_subsingleton
  have hnat : (Nat.card P).minFac = r := by
    rw [he]
    exact hrprime.pow_minFac hene
  simpa [Nat.card_eq_fintype_card] using hnat

/-- **A5.** Case (iii) of the prime-index trichotomy is incompatible with the
large-ratio hypothesis: HLM Lemma 2.4 and Theorem 9 force the ratio below
`121/521`, which is already below `679/2623`. -/
theorem false_of_primeIndexCase3
    (H_Thm9 : Thm9Statement.{u})
    (H_Lemma24 : Lemma24Statement.{u})
    {r : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F)
    (hbig : (679 / 2623 : ℚ) < psiRatio G) :
    False := by
  classical
  have hrne2 : r ≠ 2 := by omega
  have hPnoncyc : ¬ IsCyclic P := not_isCyclic_of_primeIndexCase3 hrprime hcase
  have hminP : (Fintype.card P).minFac = r :=
    minFac_card_sylow_of_not_cyclic hrprime P hPnoncyc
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
  have hl24nat : psi G < psi P * psi F := H_Lemma24 hrprime hrne2 hcase0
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
  have hthm9 : psiRatio P ≤ hlmF ((Fintype.card P).minFac : ℚ) := H_Thm9 hPnoncyc
  rw [hminP] at hthm9
  have hendpoint : hlmF (r : ℚ) ≤ 121 / 521 := hlmF_le_121_521 hrge5
  have hlt121 : psiRatio G < 121 / 521 := lt_of_lt_of_le hratio_lt (hthm9.trans hendpoint)
  have hnum : (121 / 521 : ℚ) < 679 / 2623 := by norm_num
  have hcontra : (679 / 2623 : ℚ) < 121 / 521 := hbig.trans hlt121
  exact (not_lt_of_ge hnum.le hcontra)


/-- **A8.** In the fully centralising case, the induction hypothesis applied
to the complement contradicts the large-ratio assumption. -/
theorem step4a_false_of_centralising_complement
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (ha : 0 < a) (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcardG : Nat.card G = Nat.card P * Nat.card F)
    (hoddF : Odd (Nat.card F)) (h9F : 9 ∣ Nat.card F)
    (hminF : (Nat.card F).minFac = 3)
    (hcentral : ∀ f : F, f ∈ centralizerIn P F)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hbig : (679 / 2623 : ℚ) < psiRatio G)
    (hrec : ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H < Fintype.card G → ResidualQ2Statement H) :
    False := by
  classical
  have hFnil : ¬ Group.IsNilpotent F :=
    not_nilpotent_of_centralising_complement (G := G) hcomp hcentral hnonnil
  have hoddFf : ¬ 2 ∣ Fintype.card F := by
    intro h2
    have h2nat : 2 ∣ Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using h2
    exact hoddF.not_two_dvd_nat h2nat
  have h9Ff : 9 ∣ Fintype.card F := by
    simpa [Nat.card_eq_fintype_card] using h9F
  have hminFf : (Fintype.card F).minFac = 3 := by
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
  have hres : psiRatio F ≤ 679 / 2623 :=
    hrec hcardlt hoddFf hminFf h9Ff hFnil
  have hratioeq : psiRatio G = psiRatio F :=
    psiRatio_eq_of_centralising_complement (P := P) (F := F) hrprime ha hcard hcomp hcop hcentral
  have hle : psiRatio G ≤ 679 / 2623 := by
    rwa [hratioeq]
  exact not_lt_of_ge hle hbig

/-- The common Step 4 branch: a cyclic normal Sylow `r`-subgroup, its
Schur–Zassenhaus complement, and the centralising/noncentralising dichotomy. -/
theorem step4_false
    (H_AAI : AAIStatement.{u})
    {r : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hrdvd : r ∣ Nat.card G)
    (P : Sylow r G) [P.Normal] [IsCyclic P]
    (hbig : (679 / 2623 : ℚ) < psiRatio G)
    (hrec : ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H < Fintype.card G → ResidualQ2Statement H) :
    False := by
  classical
  obtain ⟨F, hcomp, hexp, hcardG, hcop, hoddF, h9F, hminF⟩ :=
    step4_setup (G := G) hrprime hrge5 hodd h3 h9 hrdvd P
  obtain ⟨a, ha, hcard⟩ := hexp
  by_cases hcentral : ∀ f : F, f ∈ centralizerIn P F
  · exact step4a_false_of_centralising_complement
      (G := G) (P := (P : Subgroup G)) (F := F) hrprime ha hcard hcomp hcop hcardG hoddF h9F hminF
      hcentral hnonnil hbig hrec
  · push_neg at hcentral
    obtain ⟨f, hf⟩ := hcentral
    have hrge7 : 7 ≤ r :=
      r_ge_seven_of_not_centralised (G := G) (P := (P : Subgroup G)) (F := F) hrprime ha hcard hcop hoddF hf
    have hproper : centralizerIn P F ≠ ⊤ := by
      intro htop
      have hfmem : f ∈ centralizerIn P F := by
        rw [htop]
        trivial
      exact hf hfmem
    have hle : psiRatio G ≤ 679 / 2623 :=
      step4b_ratio_le H_AAI (G := G) (P := (P : Subgroup G)) (F := F) hrprime hrge7 ha hcard hcomp hcop
        hoddF h9F hproper
    exact not_lt_of_ge hle hbig



/-- **A6.** The nilpotent branch of the prime-index trichotomy is directly
excluded by the counterexample hypothesis. -/
theorem false_of_nilpotent_case
    (hnonnil : ¬ Group.IsNilpotent G) (hnil : Group.IsNilpotent G) : False :=
  hnonnil hnil

/-- The residual `q²` theorem, proved conditionally on the four explicitly
named published inputs.  This intermediate form keeps HLM Lemma 2.4 as a
hypothesis; the proved first-principles version is supplied in `Lemma24.lean`.
The hypotheses are universe-local to `u`, which is exactly the strength
needed for the subgroups and complements occurring in the proof. -/
theorem main_conditional_with_lemma24
    (H_AAI : AAIStatement.{u})
    (H_Thm9 : Thm9Statement.{u})
    (H_Thm31 : Thm31Statement.{u})
    (H_Lemma24 : Lemma24Statement.{u})
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G := by
  classical
  have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H = n → ResidualQ2Statement H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hgr hfin hcard
      intro hodd h3 h9 hnonnil
      by_contra hnot
      have hbig : (679 / 2623 : ℚ) < psiRatio H := lt_of_not_ge hnot
      have hrec : ∀ {K : Type u} [Group K] [Fintype K],
          Fintype.card K < Fintype.card H → ResidualQ2Statement K := by
        intro K hgrK hfinK hlt
        have hltn : Fintype.card K < n := by
          rw [← hcard]
          exact hlt
        exact ih (Fintype.card K) hltn rfl
      let r : ℕ := (Fintype.card H).maxPrimeFac
      have hrdef : (Fintype.card H).maxPrimeFac = r := rfl
      obtain ⟨hrprime, hrge5⟩ := r_ge_five (G := H) hodd h3 h9 hnonnil hrdef
      have hrdvd : r ∣ Nat.card H := by
        have h0 : r ∣ Fintype.card H := by
          rw [← hrdef]
          exact Nat.maxPrimeFac_dvd
        simpa [Nat.card_eq_fintype_card] using h0
      have hoddNat : ¬ 2 ∣ Nat.card H := by
        intro h2
        exact hodd (by simpa [Nat.card_eq_fintype_card] using h2)
      obtain ⟨x, hxlt⟩ :=
        exists_zpowers_index_lt_two_of_large_ratio (G := H) h3 hrdef hbig
      by_cases hdiv : r ∣ (Subgroup.zpowers x).index
      · have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
        have hidxeq : (Subgroup.zpowers x).index = r :=
          zpowers_index_eq_of_dvd_of_lt_two_mul hrprime hidxpos hdiv hxlt
        obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
          H_Thm31 hrdef x hidxeq
        rcases htri with hPcyclic | hnil | hcase3
        · letI := hPnormal
          letI := hPcyclic
          exact step4_false (G := H) H_AAI hrprime hrge5 hodd h3 h9 hnonnil hrdvd
            P hbig hrec
        · exact false_of_nilpotent_case (G := H) hnonnil hnil
        · exact false_of_primeIndexCase3 (G := H) H_Thm9 H_Lemma24 hrprime hrge5
            P F hcase3 hbig
      · obtain ⟨P, hPnormal, hPcyclic⟩ :=
          exists_normal_cyclic_sylow_of_small_index (G := H) hrprime hrdvd hoddNat
            x hxlt hdiv
        letI := hPnormal
        letI := hPcyclic
        exact step4_false (G := H) H_AAI hrprime hrge5 hodd h3 h9 hnonnil hrdvd
          P hbig hrec
  exact key (Fintype.card G) rfl

/-- The residual `q²` theorem, proved conditionally on the three remaining
published inputs.  HLM Lemma 2.4 is no longer an assumption: it is instantiated
by `lemma24Statement_proved`. -/
theorem main_conditional
    (H_AAI : AAIStatement.{u})
    (H_Thm9 : Thm9Statement.{u})
    (H_Thm31 : Thm31Statement.{u})
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G :=
  main_conditional_with_lemma24 H_AAI H_Thm9 H_Thm31 lemma24Statement_proved G

/-- **A5, second form.**  Case (iii) is incompatible with the large-ratio
hypothesis.  This version replaces the general Theorem 9 input by the exact
Sylow ratio computation `psiRatio_case3_sylow_le`. -/
theorem false_of_primeIndexCase3_v2
    (H_Lemma24 : Lemma24Statement.{u})
    {r : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F)
    (hbig : (679 / 2623 : ℚ) < psiRatio G) :
    False := by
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
  have hl24nat : psi G < psi P * psi F := H_Lemma24 hrprime hrne2 hcase0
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
  have hdirect : (psi P : ℚ) / psiC (r^α) ≤ 121 / 521 :=
    psiRatio_case3_sylow_le hrprime hrge5 hα hsup hoa hob hcomm hinter
  have hPbound : psiRatio P ≤ 121 / 521 := by
    rw [psiRatio, hcardP]
    exact hdirect
  have hlt121 : psiRatio G < 121 / 521 := lt_of_lt_of_le hratio_lt hPbound
  have hnum : (121 / 521 : ℚ) < 679 / 2623 := by norm_num
  have hcontra : (679 / 2623 : ℚ) < 121 / 521 := hbig.trans hlt121
  exact (not_lt_of_ge hnum.le hcontra)

/-- The residual `q²` theorem, now conditional only on AAI and the prime-index
trichotomy.  HLM Lemma 2.4 is instantiated by its first-principles proof, and
the exceptional-branch estimate that formerly used Theorem 9 is supplied by
`false_of_primeIndexCase3_v2`. -/
theorem main_conditional_v2
    (H_AAI : AAIStatement.{u})
    (H_Thm31 : Thm31Statement.{u})
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G := by
  classical
  have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H = n → ResidualQ2Statement H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hgr hfin hcard
      intro hodd h3 h9 hnonnil
      by_contra hnot
      have hbig : (679 / 2623 : ℚ) < psiRatio H := lt_of_not_ge hnot
      have hrec : ∀ {K : Type u} [Group K] [Fintype K],
          Fintype.card K < Fintype.card H → ResidualQ2Statement K := by
        intro K hgrK hfinK hlt
        have hltn : Fintype.card K < n := by
          rw [← hcard]
          exact hlt
        exact ih (Fintype.card K) hltn rfl
      let r : ℕ := (Fintype.card H).maxPrimeFac
      have hrdef : (Fintype.card H).maxPrimeFac = r := rfl
      obtain ⟨hrprime, hrge5⟩ := r_ge_five (G := H) hodd h3 h9 hnonnil hrdef
      have hrdvd : r ∣ Nat.card H := by
        have h0 : r ∣ Fintype.card H := by
          rw [← hrdef]
          exact Nat.maxPrimeFac_dvd
        simpa [Nat.card_eq_fintype_card] using h0
      have hoddNat : ¬ 2 ∣ Nat.card H := by
        intro h2
        exact hodd (by simpa [Nat.card_eq_fintype_card] using h2)
      obtain ⟨x, hxlt⟩ :=
        exists_zpowers_index_lt_two_of_large_ratio (G := H) h3 hrdef hbig
      by_cases hdiv : r ∣ (Subgroup.zpowers x).index
      · have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
        have hidxeq : (Subgroup.zpowers x).index = r :=
          zpowers_index_eq_of_dvd_of_lt_two_mul hrprime hidxpos hdiv hxlt
        obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
          H_Thm31 hrdef x hidxeq
        rcases htri with hPcyclic | hnil | hcase3
        · letI := hPnormal
          letI := hPcyclic
          exact step4_false (G := H) H_AAI hrprime hrge5 hodd h3 h9 hnonnil hrdvd
            P hbig hrec
        · exact false_of_nilpotent_case (G := H) hnonnil hnil
        · exact false_of_primeIndexCase3_v2 (G := H) lemma24Statement_proved hrprime hrge5
            P F hcase3 hbig
      · obtain ⟨P, hPnormal, hPcyclic⟩ :=
          exists_normal_cyclic_sylow_of_small_index (G := H) hrprime hrdvd hoddNat
            x hxlt hdiv
        letI := hPnormal
        letI := hPcyclic
        exact step4_false (G := H) H_AAI hrprime hrge5 hodd h3 h9 hnonnil hrdvd
          P hbig hrec
  exact key (Fintype.card G) rfl

/-- The residual `q²` theorem conditional only on the prime-index
trichotomy.  The AAI input of `main_conditional_v2` is instantiated by
`aaiStatement_proved`. -/
theorem main_conditional_v3
    (H_Thm31 : Thm31Statement.{u})
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G :=
  main_conditional_v2 aaiStatement_proved H_Thm31 G

end PsiQ2
