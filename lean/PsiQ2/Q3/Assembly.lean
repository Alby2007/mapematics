import PsiQ2.Q3.Main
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
# `q = 3` assembly compatibility endpoints

This module instantiates the parametric assembly at `q = 3` and keeps the
historical conditional endpoints available under their frozen names.  The
structural induction itself is proved once in `PsiQ2.Parametric.Bounds`.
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

theorem r_ge_five {r : ℕ}
    (hodd : ¬ 2 ∣ Fintype.card G)
    (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hr : (Fintype.card G).maxPrimeFac = r) :
    r.Prime ∧ 5 ≤ r := by
  obtain ⟨hrprime, hqr⟩ := largest_prime_factor_prime_and_gt_minFac
    (G := G) Nat.prime_three hodd h3 h9 hnonnil hr
  have hrne2 : r ≠ 2 := by omega
  have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
  obtain ⟨k, hk⟩ := hrodd
  exact ⟨hrprime, by omega⟩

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
      Odd (Nat.card F) ∧ 9 ∣ Nat.card F ∧ (Nat.card F).minFac = 3 :=
  step4_setup_param (G := G) Nat.prime_three (by omega) hrprime hodd h3 h9 hrdvd P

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
  have hminF : (Nat.card F).minFac = 3 :=
    minFac_eq_three_of_odd_of_nine_dvd hoddF h9F
  exact step4b_ratio_le_param (G := G) (P := P) (F := F)
    q3_hypotheses.step4b hrprime (by omega) ha hcard hcomp hcop hoddF h9F hminF hproper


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
  have hrecparam : ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H < Fintype.card G → ResidualQ2ParamStatement 3 (679 / 2623 : ℚ) H := by
    intro H hgr hfin hlt
    exact hrec hlt
  exact step4a_false_of_centralising_complement_param
      (G := G) (P := P) (F := F) hrprime ha hcard hcomp hcop hcardG hoddF h9F hminF
      hcentral hnonnil hbig hrecparam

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
  have hrecparam : ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H < Fintype.card G → ResidualQ2ParamStatement 3 (679 / 2623 : ℚ) H := by
    intro H hgr hfin hlt
    exact hrec hlt
  exact step4_false_param (G := G) Nat.prime_three q3_hypotheses.step4b hrprime (by omega)
    hodd h3 h9 hnonnil hrdvd P hbig hrecparam

theorem false_of_primeIndexCase3
    (H_Thm9 : Thm9Statement.{u})
    (H_Lemma24 : Lemma24Statement.{u})
    {r : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F)
    (hbig : (679 / 2623 : ℚ) < psiRatio G) :
    False :=
  false_of_primeIndexCase3_param (G := G) q3_hypotheses.case3 hrprime (by omega) hrge5
    P F hcase hbig

theorem false_of_primeIndexCase3_v2
    (H_Lemma24 : Lemma24Statement.{u})
    {r : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F)
    (hbig : (679 / 2623 : ℚ) < psiRatio G) :
    False :=
  false_of_primeIndexCase3_param (G := G) q3_hypotheses.case3 hrprime (by omega) hrge5
    P F hcase hbig

theorem main_conditional_with_lemma24
    (H_AAI : AAIStatement.{u})
    (H_Thm9 : Thm9Statement.{u})
    (H_Thm31 : Thm31Statement.{u})
    (H_Lemma24 : Lemma24Statement.{u})
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G := by
  intro hodd h3 h9 hnonnil
  exact parametric_bound q3_hypotheses G hodd h3 h9 hnonnil

theorem main_conditional
    (H_AAI : AAIStatement.{u})
    (H_Thm9 : Thm9Statement.{u})
    (H_Thm31 : Thm31Statement.{u})
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G := by
  intro hodd h3 h9 hnonnil
  exact parametric_bound q3_hypotheses G hodd h3 h9 hnonnil

theorem main_conditional_v2
    (H_AAI : AAIStatement.{u})
    (H_Thm31 : Thm31Statement.{u})
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G := by
  intro hodd h3 h9 hnonnil
  exact parametric_bound q3_hypotheses G hodd h3 h9 hnonnil

theorem main_conditional_v3
    (H_Thm31 : Thm31Statement.{u})
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G := by
  intro hodd h3 h9 hnonnil
  exact parametric_bound q3_hypotheses G hodd h3 h9 hnonnil

end PsiQ2
