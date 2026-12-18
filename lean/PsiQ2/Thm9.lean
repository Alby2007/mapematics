import PsiQ2.Lemma24

/-!
# Removing the Theorem 9 input in the exceptional Sylow case

HLM Theorem 9, as encoded in `Thm9Statement`, is the published bound

"`G` non-cyclic, smallest prime `q` ⇒ `ψ′(G) ≤ f(q)`, where
`f(x) = (x⁴+x³−x²+1)/(x⁵+1)`."

The general theorem is *not* proved here.  This file proves the sharper exact
computation needed in the one place where the residual `q²` assembly used it:
the Sylow subgroup `P = ⟨a⟩ × ⟨b⟩` in case (iii) of the prime-index
trichotomy.  Consequently `main_conditional_v2` no longer takes `H_Thm9`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- For positive `big`, the map `t ↦ (t+C)/(big*t+1)` is decreasing once
`big*C ≥ 1`.  This is the algebraic form of the monotonicity of the exact
case-(iii) Sylow ratio in `α`. -/
lemma zpower_case3_ratio_antitone {big C t s : ℚ} (hts : s ≤ t) (hs : 0 < s)
    (hbig : 0 < big) (hC : 1 ≤ big * C) :
    (t + C) / (big * t + 1) ≤ (s + C) / (big * s + 1) := by
  have ht : 0 < t := lt_of_lt_of_le hs hts
  have hden_t : 0 < big * t + 1 := by positivity
  have hden_s : 0 < big * s + 1 := by positivity
  rw [div_le_div_iff₀ hden_t hden_s]
  have hfactor : (s + C) * (big * t + 1) - (t + C) * (big * s + 1) =
      (t - s) * (big * C - 1) := by ring
  have hdiff : 0 ≤ (s + C) * (big * t + 1) - (t + C) * (big * s + 1) := by
    rw [hfactor]
    have hts0 : 0 ≤ t - s := by linarith
    have hbc : 0 ≤ big * C - 1 := by linarith
    exact mul_nonneg hts0 hbc
  linarith

/-- The `α`-monotonic case-(iii) ratio is largest at `α = 2` (here `m = 1`,
where `α = m+1`). -/
lemma zpower_case3_ratio_le_base (r m : ℕ) (hr5 : 5 ≤ r) (hm : 1 ≤ m) :
    ((r:ℚ)^(2*m+2) + ((r:ℚ)^3 - (r:ℚ)^2 + 1)) / ((r:ℚ)*(r:ℚ)^(2*m+2)+1) ≤
    ((r:ℚ)^4 + ((r:ℚ)^3 - (r:ℚ)^2 + 1)) / ((r:ℚ)*(r:ℚ)^4+1) := by
  have hrq1 : (1:ℚ) ≤ r := by
    have : (5:ℚ) ≤ r := by exact_mod_cast hr5
    linarith
  have hexp : 4 ≤ 2*m+2 := by omega
  have hts : (r:ℚ)^4 ≤ (r:ℚ)^(2*m+2) := pow_le_pow_right₀ hrq1 hexp
  have hs : 0 < (r:ℚ)^4 := by positivity
  have hbig : 0 < (r:ℚ) := by positivity
  have hrge5q : (5:ℚ) ≤ r := by exact_mod_cast hr5
  have hC : 1 ≤ (r:ℚ) * ((r:ℚ)^3 - (r:ℚ)^2 + 1) := by nlinarith
  exact zpower_case3_ratio_antitone hts hs hbig hC

/-- Exact rational form of the case-(iii) Sylow ratio, in terms of
`A = ψC(r^m)` and `B = ψC(r^(m+1))`. -/
lemma zpower_case3_ratio_exact (r m : ℕ) (A B : ℚ)
    (hA : ((r:ℚ)+1) * A = (r:ℚ)^(2*m+1) + 1)
    (hB : ((r:ℚ)+1) * B = (r:ℚ)^(2*m+3) + 1) :
    (((r:ℚ)-1)^2 + (r:ℚ)*A) / B =
      ((r:ℚ)^(2*m+2) + ((r:ℚ)^3 - (r:ℚ)^2 + 1)) / ((r:ℚ)^(2*m+3)+1) := by
  have hpw1 : (r : ℚ) * (r : ℚ)^(2*m+1) = (r : ℚ)^(2*m+2) := by
    have hps : (r : ℚ)^((2*m+1)+1) = (r : ℚ)^(2*m+1) * r := pow_succ _ _
    have hexp : (2*m+1)+1 = 2*m+2 := by omega
    rw [mul_comm, ← hps, hexp]
  have hnum : ((r:ℚ)+1) * (((r:ℚ)-1)^2 + (r:ℚ)*A) =
      (r:ℚ)^(2*m+2) + (r:ℚ)^3 - (r:ℚ)^2 + 1 := by
    calc
      ((r:ℚ)+1) * (((r:ℚ)-1)^2 + (r:ℚ)*A)
          = ((r:ℚ)+1) * ((r:ℚ)-1)^2 + (r:ℚ) * (((r:ℚ)+1) * A) := by ring
      _ = ((r:ℚ)+1) * ((r:ℚ)-1)^2 + (r:ℚ) * ((r:ℚ)^(2*m+1) + 1) := by rw [hA]
      _ = (r:ℚ)^(2*m+2) + (r:ℚ)^3 - (r:ℚ)^2 + 1 := by
        rw [show (r:ℚ) * ((r:ℚ)^(2*m+1) + 1) = (r:ℚ)^(2*m+2) + r by rw [mul_add, hpw1, mul_one]]
        ring
  have hBne : B ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hB
    have hpos : (0:ℚ) < (r:ℚ)^(2*m+3)+1 := by positivity
    exact hpos.ne' hB.symm
  have hdenne : (r:ℚ)^(2*m+3)+1 ≠ 0 := by
    have hpos : (0:ℚ) < (r:ℚ)^(2*m+3)+1 := by positivity
    exact hpos.ne'
  rw [div_eq_div_iff hBne hdenne]
  calc
    (((r:ℚ)-1)^2 + (r:ℚ)*A) * ((r:ℚ)^(2*m+3)+1)
        = (((r:ℚ)-1)^2 + (r:ℚ)*A) * (((r:ℚ)+1)*B) := by rw [← hB]
    _ = (((r:ℚ)+1) * (((r:ℚ)-1)^2 + (r:ℚ)*A)) * B := by ring
    _ = ((r:ℚ)^(2*m+2) + ((r:ℚ)^3 - (r:ℚ)^2 + 1)) * B := by
      rw [hnum]
      ring

/-- In case (iii), the two cyclic factors give `|P| = r^α`. -/
theorem card_zpower_pair_case3 {r α : ℕ} (hα : 1 < α)
    {a b : G} {P : Subgroup G}
    (hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = P)
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    Fintype.card P = r^α := by
  let e := zpowerPairMulEquiv hcommab hsup hinter
  have hcard : Fintype.card P = Fintype.card (Subgroup.zpowers a × Subgroup.zpowers b) := by
    exact (Fintype.card_congr e.toEquiv).symm
  rw [hcard, Fintype.card_prod, Fintype.card_zpowers, Fintype.card_zpowers, hoa, hob]
  have hexp : α - 1 + 1 = α := Nat.sub_add_cancel (by omega)
  calc
    r^(α-1)*r = r^((α-1)+1) := by rw [pow_succ]
    _ = r^α := by rw [hexp]

/-- **T2 ratio estimate.**  In the case-(iii) Sylow subgroup, the exact
element-order sum already implies the endpoint estimate previously obtained
from the general Theorem 9 input.  No hypothesis about being non-cyclic and no
`Thm9Statement` argument is used. -/
theorem psiRatio_case3_sylow_le
    {r α : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r) (hα : 1 < α)
    {a b : G} {P : Subgroup G}
    (hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = P)
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    (psi P : ℚ) / psiC (r^α) ≤ 121 / 521 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show α ≠ 0 by omega)
  have hm : 1 ≤ m := by omega
  have hoam : orderOf a = r ^ m := by simpa using hoa
  let Asub : Subgroup G := Subgroup.zpowers a
  have hcycA : psi Asub = psiC (Fintype.card Asub) := psi_of_cyclic Asub
  have hcardA : Fintype.card Asub = r^m := by
    dsimp [Asub]
    rw [Fintype.card_zpowers, hoam]
  have hnat := psi_zpower_pair_eq_hlm (α := m+1) hrprime hsup hoam hob hcommab hinter
  change psi P = (r - 1)^2 + r * psi Asub at hnat
  rw [hcycA, hcardA] at hnat
  have hpsiPq : (psi P : ℚ) = ((r : ℚ)-1)^2 + (r : ℚ) * psiC (r^m) := by
    have hcast := congrArg (fun x : ℕ => (x : ℚ)) hnat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hrprime.one_le] at hcast
    exact hcast
  have hAnat := psiC_prime_pow hrprime m
  have hAq : ((r:ℚ)+1) * (psiC (r^m) : ℚ) = (r:ℚ)^(2*m+1) + 1 := by
    have hcast := congrArg (fun x : ℕ => (x : ℚ)) hAnat
    push_cast at hcast
    exact hcast
  have hBnat0 := psiC_prime_pow hrprime (m+1)
  have hexpB : 2*(m+1)+1 = 2*m+3 := by omega
  rw [hexpB] at hBnat0
  have hBq : ((r:ℚ)+1) * (psiC (r^(m+1)) : ℚ) = (r:ℚ)^(2*m+3) + 1 := by
    have hcast := congrArg (fun x : ℕ => (x : ℚ)) hBnat0
    push_cast at hcast
    exact hcast
  have hratioexact := zpower_case3_ratio_exact r m (psiC (r^m) : ℚ) (psiC (r^(m+1)) : ℚ) hAq hBq
  rw [← hpsiPq] at hratioexact
  rw [hratioexact]
  have hpwT : (r:ℚ)*(r:ℚ)^(2*m+2)=(r:ℚ)^(2*m+3) := by
    have hps : (r : ℚ)^((2*m+2)+1) = (r : ℚ)^(2*m+2) * r := pow_succ _ _
    have hexp : (2*m+2)+1 = 2*m+3 := by omega
    rw [mul_comm, ← hps, hexp]
  rw [← hpwT]
  have hmono := zpower_case3_ratio_le_base r m hrge5 hm
  have hhlmF : hlmF (r:ℚ) = (((r:ℚ)^4 + ((r:ℚ)^3 - (r:ℚ)^2 + 1)) / ((r:ℚ)*(r:ℚ)^4+1)) := by
    dsimp [hlmF]
    have hp : (r:ℚ) * (r:ℚ)^4 = (r:ℚ)^5 := by ring
    rw [hp]
    ring
  calc
    ((r:ℚ) ^ (2 * m + 2) + ((r:ℚ) ^ 3 - (r:ℚ) ^ 2 + 1)) / ((r:ℚ) * (r:ℚ) ^ (2 * m + 2) + 1)
        ≤ ((r:ℚ)^4 + ((r:ℚ)^3 - (r:ℚ)^2 + 1)) / ((r:ℚ)*(r:ℚ)^4+1) := hmono
    _ = hlmF (r:ℚ) := hhlmF.symm
    _ ≤ 121 / 521 := hlmF_le_121_521 hrge5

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

end PsiQ2
