import PsiQ2.General.SemidirectIdentities

/-!
# Exact arithmetic in the prime-index case-(iii) Sylow subgroup

This module contains the exact element-order calculation for the two-generator
Sylow subgroup occurring in case (iii) of HLM Theorem 3.1.  The hard-coded
`q = 3` assembly consequences are in `PsiQ2.Parametric.Bounds`.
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
theorem psiRatio_case3_sylow_le_hlmF
    {r α : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r) (hα : 1 < α)
    {a b : G} {P : Subgroup G}
    (hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = P)
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    (psi P : ℚ) / psiC (r^α) ≤ hlmF (r : ℚ) := by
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

theorem psiRatio_case3_sylow_le
    {r α : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r) (hα : 1 < α)
    {a b : G} {P : Subgroup G}
    (hsup : Subgroup.zpowers a ⊔ Subgroup.zpowers b = P)
    (hoa : orderOf a = r ^ (α - 1)) (hob : orderOf b = r)
    (hcommab : Commute a b)
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    (psi P : ℚ) / psiC (r^α) ≤ 121 / 521 :=
  (psiRatio_case3_sylow_le_hlmF hrprime hrge5 hα hsup hoa hob hcommab hinter).trans
    (hlmF_le_121_521 hrge5)

end PsiQ2
