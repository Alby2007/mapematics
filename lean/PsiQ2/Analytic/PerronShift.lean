import PsiQ2.Analytic.ZeroFreeRegion
import PsiQ2.Analytic.PerronPsiChi
import PsiQ2.Analytic.RectangleResidue
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Stage E: the contour shift, `ψ(x, χ)` and Theorem 12.4 (Brief 88)

The derivation of E3 in §42.4 of `docs/sg_character_large_sieve.md`, formalised: Perron's
formula (`perronPsiChi`, Brief 84) on `Re s = α = 1 + 1/log x`, the rectangle
`[σ₁, α] × [−T, T]` inside the zero-free region of Theorem 12.3 (Brief 87), the residues at
`s = 1` and at the possible exceptional zero `β₁` (`rectBoundary_residue`, Brief 84), and the
bound (B4′) for `L′/L` on the rectangle from Brief 86's B3–B4 (`lzero_count`,
`lzero_logDeriv_tenth`). The route is a derivation, not a citation: no opened source proves E3
this way (§42.4); GSM 203 (pp. 121–122) and Davenport (ch. 20) go through the explicit
formula.

* **WS1.** `perronPsiChi_LFunction` (Perron with `LFunction` in place of `LSeries` on
  `Re s > 1`); `exData` (the possible exceptional zero, for every modulus `q ⩾ 1`, with
  `exData_spec`); `psiChi`, `psiAP` and `psiAP_orthogonality`.
* **WS2.** `logDeriv_rect_bound` (B4′).
* **WS3.** `psiChi_estimate` (E3 for general `T`) and `psiChi_estimate_sqrt` (E3 at
  `T = exp(√log x)`).
* **WS4.** `theorem12_4` (E4, with the exceptional term `x^{β₁}/β₁`, the form the residue
  gives; see §45.0 for why the printed `x^{β₁}` is not used) and `log_pow_le_exp_sqrt_log`
  (the range `q ⩽ (log x)^A` lies inside `q ⩽ exp(√log x)`).

Unconditional. The possible exceptional zero is carried explicitly (`exEps`, `exBeta`); it is
not excluded, and Siegel's theorem is not used. These are classical results, formalised along a
derived route; they are not new.
-/

open Complex Metric Set Filter Topology MeromorphicOn DirichletCharacter ArithmeticFunction
open scoped Interval

namespace PsiQ2

/-! ### WS1.1 Perron's formula with `LFunction` -/

/-- On `Re s > 1`, `L(s, χ)` is its Dirichlet series on a neighbourhood of `s`, so the
derivatives agree. -/
theorem ps_LFunction_eventuallyEq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LFunction χ =ᶠ[𝓝 s] LSeries (fun n : ℕ => χ n) := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show s ∈ {z : ℂ | 1 < z.re} from hs)] with z hz
  exact LFunction_eq_LSeries χ hz

theorem ps_deriv_LFunction_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : deriv (LFunction χ) s = deriv (LSeries fun n : ℕ => χ n) s :=
  (ps_LFunction_eventuallyEq χ hs).deriv_eq

/-- The Perron integrand `−(L′/L)(s, χ) x^s/s`, built from `LFunction`. -/
noncomputable def psiIntegrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ)
    (s : ℂ) : ℂ :=
  -(deriv (LFunction χ) s / LFunction χ s) * (x : ℂ) ^ s / s

/-- **Perron's formula for `ψ(x, χ)` with `LFunction`** (WS1.1): `perronPsiChi` with
`deriv (LFunction χ) / LFunction χ` in place of the Dirichlet series on
`Re s = α = 1 + 1/log x`, where they agree (`LFunction_eq_LSeries`, on an open set, so the
derivatives agree too). Unconditional. -/
theorem perronPsiChi_LFunction :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (x T : ℝ), 2 ≤ x →
      2 ≤ T →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ))
        - (∫ t in (-T)..T, psiIntegrand χ x (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I))
          / (2 * Real.pi)‖
      ≤ K * (x * Real.log x ^ 2 / T + Real.log x) := by
  obtain ⟨K, hK, hP⟩ := perronPsiChi
  refine ⟨K, hK, fun N _ χ x T hx hT => ?_⟩
  have h := hP N χ x T hx hT
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hα1 : 1 < 1 + 1 / Real.log x := by have : 0 < 1 / Real.log x := by positivity
                                          linarith
  have hint : (∫ t in (-T)..T,
        (-deriv (LSeries fun n : ℕ => χ n) (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)
          / LSeries (fun n : ℕ => χ n) (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I))
        * (x:ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)
        / (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I))
      = ∫ t in (-T)..T, psiIntegrand χ x (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    have hre : 1 < ((((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)).re := by simpa using hα1
    simp only [psiIntegrand]
    rw [← ps_deriv_LFunction_eq χ hre, ← LFunction_eq_LSeries χ hre, neg_div]
  rwa [hint] at h

/-! ### WS1.2 The exceptional data, for every modulus -/

/-- `exceptionalZero_option` with the constant `zfC1` named (its proof, verbatim). -/
theorem exceptionalZero_option_zfC1 (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ E : Option (ExceptionalData zfC1 q), ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ), ρ ≠ 1 →
      LFunction χ ρ = 0 →
        ρ.re < 1 - zfC1 / Real.log (q * max 1 |ρ.im|) ∨ ∃ e ∈ E, χ = e.χ ∧ ρ = e.β := by
  by_cases hex : ∃ (χ : DirichletCharacter ℂ q) (ρ : ℂ), InZeroRegion zfC1 χ ρ
  · obtain ⟨χ, ρ, hR⟩ := hex
    obtain ⟨hn, hsq, him, hsimp⟩ := zf_region_shape hq hR
    have hρ := zf_eq_ofReal_re him
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by linarith)
    have hlog2 := Real.log_two_gt_d9
    have hnear : 1 - zfC1 / Real.log q ≤ ρ.re := by
      have := hR.2.1
      rwa [him, abs_zero, max_eq_left zero_le_one, mul_one] at this
    have hsmall : zfC1 / Real.log q < 1 := by
      rw [div_lt_one (by linarith)]; linarith [zfC1_le]
    have hz : LFunction χ (ρ.re : ℂ) = 0 := by rw [← hρ]; exact hR.2.2
    have hs : analyticOrderAt (LFunction χ) (ρ.re : ℂ) = 1 := by rw [← hρ]; exact hsimp
    have hlt : ρ.re < 1 := lzeroFn_zero_re_lt_one χ ((lzeroFn_eq_zero_iff χ hR.1).mpr hR.2.2)
    refine ⟨some ⟨χ, ρ.re, hsq, hn, by linarith, hlt, hz, hs, hnear⟩, fun χ' ρ' h1 hz' => ?_⟩
    by_cases hR' : InZeroRegion zfC1 χ' ρ'
    · obtain ⟨hχ, hρρ⟩ := zf_region_unique hq hR' hR
      exact Or.inr ⟨_, rfl, hχ, by rw [hρρ]; exact hρ⟩
    · left
      by_contra hc
      exact hR' ⟨h1, not_lt.mp hc, hz'⟩
  · refine ⟨none, fun χ ρ h1 hz => Or.inl ?_⟩
    by_contra hc
    exact hex ⟨χ, ρ, h1, not_lt.mp hc, hz⟩

/-- **The exceptional data, for every modulus `q ⩾ 1`** (WS1.2): for `q ⩾ 3` the
`Option (ExceptionalData zfC1 q)` of `exceptionalZero_option_zfC1`; for `q ∈ {1, 2}`, `none`
(every character mod `1` or `2` is principal). -/
noncomputable def exData (q : ℕ) [NeZero q] : Option (ExceptionalData zfC1 q) :=
  if h : 3 ≤ q then Classical.choose (exceptionalZero_option_zfC1 q h) else none

theorem exData_choose_spec (q : ℕ) [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (h1 : ρ ≠ 1) (hz : LFunction χ ρ = 0) :
    ρ.re < 1 - zfC1 / Real.log (q * max 1 |ρ.im|) ∨ ∃ e ∈ exData q, χ = e.χ ∧ ρ = e.β := by
  have h := Classical.choose_spec (exceptionalZero_option_zfC1 q hq) χ ρ h1 hz
  simpa only [exData, dite_eq_left_of_eq_true (eq_true hq)] using h

theorem exData_of_lt_three (q : ℕ) [NeZero q] (hq : q < 3) : exData q = none := by
  simp [exData, show ¬ 3 ≤ q by omega]

/-- Every Dirichlet character mod `1` or `2` is principal. -/
theorem dc_eq_one_of_le_two {q : ℕ} [NeZero q] (hq : q ≤ 2) (χ : DirichletCharacter ℂ q) :
    χ = 1 := by
  have hq0 := NeZero.ne q
  obtain rfl | rfl : q = 1 ∨ q = 2 := by omega
  · ext u; have : u = 1 := Subsingleton.elim _ _; simp [this]
  · ext u; have : u = 1 := Subsingleton.elim _ _; simp [this]

theorem exData_three_le {q : ℕ} [NeZero q] {e : ExceptionalData zfC1 q} (he : e ∈ exData q) :
    3 ≤ q := by
  by_contra h
  rw [exData_of_lt_three q (by omega)] at he
  simp at he

/-- `log(q max{1, |γ|}) ⩽ log(q(T + 2))` for `|γ| ⩽ T + 1`. -/
theorem ps_log_region_le {q : ℕ} (hq : 1 ≤ q) {γ T : ℝ} (hγ : |γ| ≤ T + 1) :
    Real.log (q * max 1 |γ|) ≤ Real.log (q * (T + 2)) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hm : max 1 |γ| ≤ T + 2 := max_le (by linarith [abs_nonneg γ]) (by linarith)
  apply Real.log_le_log (by positivity)
  exact mul_le_mul_of_nonneg_left hm (by linarith)

/-- `log(q(|γ| + 2)) ⩽ 2 log(q(T + 2))` for `|γ| ⩽ T + 1`, `T ⩾ 0`. -/
theorem ps_log_core_le {q : ℕ} (hq : 1 ≤ q) {γ T : ℝ} (hT : 0 ≤ T) (hγ : |γ| ≤ T + 1) :
    Real.log (q * (|γ| + 2)) ≤ 2 * Real.log (q * (T + 2)) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [← Real.log_rpow (by positivity) 2]
  apply Real.log_le_log (by positivity)
  rw [Real.rpow_two]
  have h1 : (q : ℝ) * (|γ| + 2) ≤ q * (T + 3) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (2 : ℝ) ≤ q * (T + 2) := by nlinarith
  nlinarith

/-- **The property E3 needs** (WS1.2): every zero `ρ ≠ 1` of every `L(s, χ)` mod `q ⩾ 1` with
`|Im ρ| ⩽ T + 1` is the recorded exceptional zero or has `Re ρ < 1 − zfC1/log(q(T + 2))`.
Unconditional; the exceptional zero is not excluded. -/
theorem exData_spec (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) (T : ℝ)
    (hT : 0 ≤ T) (h1 : ρ ≠ 1) (hz : LFunction χ ρ = 0) (him : |ρ.im| ≤ T + 1) :
    ρ.re < 1 - zfC1 / Real.log (q * (T + 2)) ∨ ∃ e ∈ exData q, χ = e.χ ∧ ρ = e.β := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hL : 0 < Real.log (q * (T + 2)) := Real.log_pos (by nlinarith)
  by_cases hq : 3 ≤ q
  · rcases exData_choose_spec q hq χ ρ h1 hz with h | h
    · left
      have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
      have hA : 0 < Real.log (q * max 1 |ρ.im|) :=
        Real.log_pos (by nlinarith [le_max_left 1 |ρ.im|])
      have := div_le_div_of_nonneg_left zfC1_pos.le hA (ps_log_region_le hq1 him)
      linarith
    · exact Or.inr h
  · left
    have hχ := dc_eq_one_of_le_two (by omega) χ
    by_contra hc
    have hc' : 1 - ρ.re ≤ zfC1 / Real.log (q * (T + 2)) := by linarith [not_lt.mp hc]
    have hB0 : 0 < Real.log (q * (|ρ.im| + 2)) := Real.log_pos (by nlinarith [abs_nonneg ρ.im])
    have hcore : 1 - ρ.re ≤ 1 / (zfM ^ 2 * Real.log (q * (|ρ.im| + 2))) := by
      refine hc'.trans ?_
      have hB := ps_log_core_le hq1 hT him
      have hM := zfM_pos
      unfold zfC1
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg zfM)]
    exact (zf_core_shape χ h1 hz hcore).1 hχ

/-- `χ` is the exceptional character mod `q`. -/
def IsExc (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : Prop := ∃ e ∈ exData q, e.χ = χ

open Classical in
/-- `ε_χ`: `1` if `χ` is the exceptional character mod `q`, `0` otherwise. -/
noncomputable def exEps (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  if IsExc q χ then 1 else 0

/-- `β₁`: the exceptional zero mod `q` if there is one, `0` otherwise. -/
noncomputable def exBeta (q : ℕ) [NeZero q] : ℝ :=
  match exData q with
  | some e => e.β
  | none => 0

theorem exBeta_of_mem {q : ℕ} [NeZero q] {e : ExceptionalData zfC1 q} (he : e ∈ exData q) :
    exBeta q = e.β := by
  rw [Option.mem_def] at he
  simp [exBeta, he]

theorem exEps_of_isExc {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : IsExc q χ) :
    exEps q χ = 1 := by simp [exEps, h]

theorem exEps_of_not_isExc {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : ¬ IsExc q χ) :
    exEps q χ = 0 := by simp [exEps, h]

/-- The properties of the exceptional character and zero. -/
theorem isExc_props {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : IsExc q χ) :
    3 ≤ q ∧ χ ≠ 1 ∧ χ ^ 2 = 1 ∧ 0 < exBeta q ∧ exBeta q < 1 ∧
      LFunction χ (exBeta q) = 0 ∧ analyticOrderAt (LFunction χ) (exBeta q) = 1 ∧
      1 - zfC1 / Real.log q ≤ exBeta q := by
  obtain ⟨e, he, rfl⟩ := h
  rw [exBeta_of_mem he]
  exact ⟨exData_three_le he, e.ne_one, e.sq_eq_one, e.pos, e.lt_one, e.isZero, e.simple, e.near⟩

/-- The exceptional zero is at least `1/2`. -/
theorem exBeta_ge_half {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : IsExc q χ) :
    1 / 2 ≤ exBeta q := by
  obtain ⟨hq, -, -, -, -, -, -, hnear⟩ := isExc_props h
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 1 < Real.log q := by
    have := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  have : zfC1 / Real.log q ≤ 1 / 200 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [zfC1_le, zfC1_pos]
  linarith

/-- The property of `exData_spec`, in terms of `IsExc` and `exBeta`. -/
theorem zero_alt (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) (T : ℝ)
    (hT : 0 ≤ T) (h1 : ρ ≠ 1) (hz : LFunction χ ρ = 0) (him : |ρ.im| ≤ T + 1) :
    ρ.re < 1 - zfC1 / Real.log (q * (T + 2)) ∨ (IsExc q χ ∧ ρ = exBeta q) := by
  rcases exData_spec q χ ρ T hT h1 hz him with h | ⟨e, he, hχ, hρ⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨e, he, hχ.symm⟩, by rw [hρ, exBeta_of_mem he]⟩

/-! ### WS1.3 `ψ(x, χ)`, `ψ(x; q, a)` and orthogonality -/

/-- `ψ(x, χ) = Σ_{1 ⩽ n ⩽ x} χ(n)Λ(n)`. -/
noncomputable def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)

/-- `ψ(x; q, a) = Σ_{1 ⩽ n ⩽ x, n ≡ a (mod q)} Λ(n)`. -/
noncomputable def psiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q]), Λ n

/-- `χ(a)⁻¹ = χ(a⁻¹)` at a reduced class. -/
theorem ps_char_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℕ}
    (ha : Nat.Coprime a q) : (χ a)⁻¹ = χ ((a : ZMod q)⁻¹) := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have h : χ ((a : ZMod q)⁻¹) * χ a = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit _ hu, map_one]
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- **Orthogonality** (WS1.3): for `(a, q) = 1`,
`ψ(x; q, a) = φ(q)⁻¹ Σ_χ χ(a)⁻¹ ψ(x, χ)`. Unconditional (mathlib's
`DirichletCharacter.sum_char_inv_mul_char_eq`). -/
theorem psiAP_orthogonality (q : ℕ) [NeZero q] (a : ℕ) (ha : Nat.Coprime a q) (x : ℝ) :
    (psiAP x q a : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, (χ a)⁻¹ * psiChi χ x := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have horth : ∀ n : ℕ, ∑ χ : DirichletCharacter ℂ q, (χ a)⁻¹ * χ n =
      if n ≡ a [MOD q] then (q.totient : ℂ) else 0 := by
    intro n
    simp_rw [ps_char_inv _ ha]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    by_cases h : n ≡ a [MOD q]
    · have h2 : (a : ZMod q) = n := (ZMod.natCast_eq_natCast_iff a n q).mpr h.symm
      simp [h, h2]
    · have h2 : ¬ ((a : ZMod q) = n) := fun h' => h ((ZMod.natCast_eq_natCast_iff a n q).mp h').symm
      simp [h, h2]
  have hsum : ∑ χ : DirichletCharacter ℂ q, (χ a)⁻¹ * psiChi χ x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if n ≡ a [MOD q] then (q.totient : ℂ) else 0) * (Λ n : ℂ) := by
    unfold psiChi
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← horth n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [hsum, psiAP, Finset.sum_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs
  · field_simp
  · simp

/-! ### WS2 (B4′): `L′/L` on the rectangle -/

/-- `L = log(q(T + 2)) ⩾ 1` for `q ⩾ 1`, `T ⩾ 2`. -/
theorem ps_L_ge_one {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 2 ≤ T) :
    1 ≤ Real.log (q * (T + 2)) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4 : ℝ) ≤ q * (T + 2) := by nlinarith
  have h1 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; have := Real.exp_one_lt_d9; linarith
  exact h1.trans (Real.log_le_log (by norm_num) h4)

/-- `1 − zfC1/(2L) ⩾ 9/10` for `L ⩾ 1`. -/
theorem ps_edge_ge {L : ℝ} (hL : 1 ≤ L) : 9 / 10 ≤ 1 - zfC1 / (2 * L) := by
  have : zfC1 / (2 * L) ≤ 1 / 10 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [zfC1_le, zfC1_pos]
  linarith

/-- A point of `closedBall (11/10 + it) (2/5)` with `|t| ⩽ T` has `|Im| ⩽ T + 1`. -/
theorem ps_mem_ball_im {u : ℂ} {t T : ℝ} (ht : |t| ≤ T)
    (hu : u ∈ closedBall (11 / 10 + t * I : ℂ) (2 / 5)) : |u.im| ≤ T + 1 := by
  rw [mem_closedBall, dist_eq_norm] at hu
  have h := Complex.abs_im_le_norm (u - (11 / 10 + t * I))
  have him : (u - (11 / 10 + t * I)).im = u.im - t := by simp
  rw [him] at h
  have h2 : |u.im| ≤ |t| + |u.im - t| := by
    have := abs_add_le t (u.im - t); rwa [add_sub_cancel] at this
  linarith

/-- **(B4′), the zero-free part.** On `Re s ⩾ 1 − zfC1/(2L)`, `|Im s| ⩽ T + 1`, `L(s, χ)` has no
zero other than `1` and the exceptional zero. -/
theorem rect_LFunction_ne_zero (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hT : 0 ≤ T) {s : ℂ} (hσ : 1 - zfC1 / (2 * Real.log (q * (T + 2))) ≤ s.re)
    (him : |s.im| ≤ T + 1) (hs1 : s ≠ 1) (hex : ¬ (IsExc q χ ∧ s = exBeta q)) :
    LFunction χ s ≠ 0 := by
  intro hz
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL : 0 < Real.log (q * (T + 2)) := Real.log_pos (by nlinarith)
  rcases zero_alt q χ s T hT hs1 hz him with h | h
  · have : zfC1 / (2 * Real.log (q * (T + 2))) < zfC1 / Real.log (q * (T + 2)) :=
      div_lt_div_of_pos_left zfC1_pos hL (by linarith)
    linarith
  · exact hex h

/-- The term of one zero `u` of the sum in B4, other than the exceptional zero: at most
`m(u)·2L/zfC1`. -/
theorem ps_zero_term_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T t : ℝ}
    (hT : 0 ≤ T) (ht : |t| ≤ T) {s u : ℂ}
    (hσ : 1 - zfC1 / (2 * Real.log (q * (T + 2))) ≤ s.re)
    (hD : divisor (lzeroFn χ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) u ≠ 0)
    (hne : ¬ (IsExc q χ ∧ u = exBeta q)) :
    ‖((divisor (lzeroFn χ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) u : ℤ) : ℂ) / (s - u)‖ ≤
      (divisor (lzeroFn χ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) u : ℝ) *
        (2 * Real.log (q * (T + 2)) / zfC1) := by
  set V := closedBall (11 / 10 + t * I : ℂ) (2 / 5) with hV
  set L := Real.log (q * (T + 2)) with hLdef
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL : 0 < L := Real.log_pos (by nlinarith)
  have hz : lzeroFn χ u = 0 := eq_zero_of_divisor_ne_zero (lzeroFn_analyticOnNhd χ V) hD
  have hu1 : u ≠ 1 := fun h => lzeroFn_at_one_ne_zero χ (h ▸ hz)
  have hLz : LFunction χ u = 0 := (lzeroFn_eq_zero_iff χ hu1).mp hz
  have hmem : u ∈ V := by
    by_contra hu; exact hD ((divisor (lzeroFn χ) V).apply_eq_zero_of_notMem hu)
  have him := ps_mem_ball_im ht hmem
  have hre : u.re < 1 - zfC1 / L := (zero_alt q χ u T hT hu1 hLz him).resolve_right hne
  have hc : 0 < zfC1 / (2 * L) := div_pos zfC1_pos (by linarith)
  have hcc : zfC1 / L = 2 * (zfC1 / (2 * L)) := by field_simp
  have hd : zfC1 / (2 * L) ≤ ‖s - u‖ := by
    have h1 := Complex.re_le_norm (s - u)
    have h2 : (s - u).re = s.re - u.re := by simp
    linarith
  have hDnn : 0 ≤ divisor (lzeroFn χ) V u := (lzeroFn_analyticOnNhd χ V).divisor_nonneg u
  have hDn : ‖((divisor (lzeroFn χ) V u : ℤ) : ℂ)‖ = (divisor (lzeroFn χ) V u : ℝ) := by
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hDnn)]
  rw [norm_div, hDn, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hDnn)
  have hpos : 0 < ‖s - u‖ := lt_of_lt_of_le hc hd
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  have hc0 := zfC1_pos.ne'
  have : 2 * L / zfC1 * (zfC1 / (2 * L)) = 1 := by field_simp
  nlinarith [this, mul_le_mul_of_nonneg_left hd (div_pos (by linarith : (0:ℝ) < 2 * L) zfC1_pos).le]

/-- The exceptional zero, if it lies in `V`, has divisor `1` there (it is simple). -/
theorem ps_divisor_exc (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hE : IsExc q χ)
    {V : Set ℂ} (hB : (exBeta q : ℂ) ∈ V) : divisor (lzeroFn χ) V (exBeta q) = 1 := by
  obtain ⟨-, -, -, -, hlt, -, hsimp, -⟩ := isExc_props hE
  have hB1 : (exBeta q : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [AnalyticOnNhd.divisor_apply (lzeroFn_analyticOnNhd χ V) hB,
    lzeroFn_analyticOrderAt_eq χ hB1, hsimp]
  rfl

/-- **The sum over zeros in B4, against the exceptional term.**
`‖Σ m(ρ)/(s − ρ) − ε_χ/(s − β₁)‖ ⩽ (2L/zfC1)·Σ m(ρ) + 5`. -/
theorem ps_zeros_sum_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T t : ℝ}
    (hT : 0 ≤ T) (ht : |t| ≤ T) {s : ℂ} (hs : ‖s - (11 / 10 + t * I)‖ ≤ 1 / 5)
    (hσ : 1 - zfC1 / (2 * Real.log (q * (T + 2))) ≤ s.re) :
    ‖(∑ᶠ ρ, (divisor (lzeroFn χ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) ρ : ℂ) / (s - ρ))
        - exEps q χ / (s - exBeta q)‖ ≤
      (2 * Real.log (q * (T + 2)) / zfC1) *
        ((∑ᶠ ρ, divisor (lzeroFn χ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) ρ : ℤ) : ℝ)
        + 5 := by
  set V := closedBall (11 / 10 + t * I : ℂ) (2 / 5) with hV
  set D := divisor (lzeroFn χ) V with hDdef
  set L := Real.log (q * (T + 2)) with hLdef
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL : 0 < L := Real.log_pos (by nlinarith)
  set A := 2 * L / zfC1 with hA
  have hApos : 0 < A := div_pos (by linarith) zfC1_pos
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  set S := hfin.toFinset with hS
  have hmemS : ∀ u, u ∈ S ↔ D u ≠ 0 := by intro u; simp [S]
  have hsum1 : ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) = ∑ u ∈ S, (D u : ℂ) / (s - u) := by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    rw [Function.mem_support] at hu
    rw [hS, Set.Finite.coe_toFinset, Function.mem_support]
    intro h0; apply hu; rw [h0]; simp
  have hsum2 : ((∑ᶠ ρ, D ρ : ℤ) : ℝ) = ∑ u ∈ S, (D u : ℝ) := by
    rw [finsum_eq_sum_of_support_subset (s := S) _ (by
      intro u hu; rw [hS, Set.Finite.coe_toFinset]; exact hu)]
    push_cast; rfl
  have hDnn : ∀ u, 0 ≤ D u := fun u => (lzeroFn_analyticOnNhd χ V).divisor_nonneg u
  have hgood : ∀ S' ⊆ S, (∀ u ∈ S', ¬ (IsExc q χ ∧ u = exBeta q)) →
      ‖∑ u ∈ S', (D u : ℂ) / (s - u)‖ ≤ A * ∑ u ∈ S, (D u : ℝ) := by
    intro S' hS' hne
    calc ‖∑ u ∈ S', (D u : ℂ) / (s - u)‖ ≤ ∑ u ∈ S', ‖(D u : ℂ) / (s - u)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ S', (D u : ℝ) * A := Finset.sum_le_sum fun u hu =>
          ps_zero_term_le q χ hT ht hσ ((hmemS u).mp (hS' hu)) (hne u hu)
      _ ≤ ∑ u ∈ S, (D u : ℝ) * A := Finset.sum_le_sum_of_subset_of_nonneg hS'
          (fun u _ _ => mul_nonneg (by exact_mod_cast hDnn u) hApos.le)
      _ = A * ∑ u ∈ S, (D u : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hSum0 : 0 ≤ ∑ u ∈ S, (D u : ℝ) := Finset.sum_nonneg fun u _ => by exact_mod_cast hDnn u
  rw [hsum1, hsum2]
  by_cases hE : IsExc q χ
  · rw [exEps_of_isExc hE]
    set B : ℂ := (exBeta q : ℂ) with hBdef
    have hsplit : ∑ u ∈ S, (D u : ℂ) / (s - u) =
        (if B ∈ S then (D B : ℂ) / (s - B) else 0) + ∑ u ∈ S.erase B, (D u : ℂ) / (s - u) := by
      split_ifs with hB
      · rw [← Finset.add_sum_erase _ _ hB]
      · rw [Finset.erase_eq_of_notMem hB, zero_add]
    have hrest := hgood (S.erase B) (Finset.erase_subset _ _)
      (fun u hu h => (Finset.ne_of_mem_erase hu) h.2)
    by_cases hB : B ∈ S
    · have hBV : B ∈ V := by
        by_contra hBV
        exact (hmemS B).mp hB (D.apply_eq_zero_of_notMem hBV)
      have hDB : D B = 1 := ps_divisor_exc q χ hE hBV
      rw [hsplit]; simp only [hB, ↓reduceIte]; rw [hDB]
      have : ((1 : ℤ) : ℂ) / (s - B) + ∑ u ∈ S.erase B, (D u : ℂ) / (s - u) - 1 / (s - B) =
          ∑ u ∈ S.erase B, (D u : ℂ) / (s - u) := by push_cast; ring
      rw [this]
      linarith
    · rw [hsplit]; simp only [hB, ↓reduceIte, zero_add]
      have hBV : B ∉ V := by
        intro hBV
        have := ps_divisor_exc q χ hE hBV
        exact ((hmemS B).not.mp hB) (by rw [this]; norm_num) |>.elim
      have hfar : 2 / 5 < ‖B - (11 / 10 + t * I)‖ := by
        rw [hV, mem_closedBall, dist_eq_norm, not_le] at hBV; exact hBV
      have hdist : 1 / 5 < ‖s - B‖ := by
        have := norm_add_le (B - s) (s - (11 / 10 + t * I))
        have he : B - s + (s - (11 / 10 + t * I)) = B - (11 / 10 + t * I) := by ring
        rw [he, norm_sub_rev B s] at this
        linarith
      have hinv : ‖(1 : ℂ) / (s - B)‖ ≤ 5 := by
        rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
      calc ‖∑ u ∈ S.erase B, (D u : ℂ) / (s - u) - 1 / (s - B)‖
          ≤ ‖∑ u ∈ S.erase B, (D u : ℂ) / (s - u)‖ + ‖(1 : ℂ) / (s - B)‖ := norm_sub_le _ _
        _ ≤ A * ∑ u ∈ S, (D u : ℝ) + 5 := add_le_add hrest hinv
  · rw [exEps_of_not_isExc hE, zero_div, sub_zero]
    have := hgood S subset_rfl (fun u _ h => hE h.1)
    linarith

/-- `log(q(|t| + 2)) ⩽ log(q(T + 2))` for `|t| ⩽ T`. -/
theorem ps_log_height_le {q : ℕ} (hq : 1 ≤ q) {t T : ℝ} (ht : |t| ≤ T) :
    Real.log (q * (|t| + 2)) ≤ Real.log (q * (T + 2)) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  apply Real.log_le_log (by nlinarith [abs_nonneg t])
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The arithmetic of (B4′): `K₁L + (2L/c)K₂(L + log 10) + 5 ⩽ K L²` for `L ⩾ 1`. -/
theorem ps_b4_arith {K₁ K₂ L N E₁ E₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hL : 1 ≤ L)
    (hN : N ≤ K₂ * (L + Real.log 10)) (hE₁ : E₁ ≤ K₁ * L)
    (hE₂ : E₂ ≤ 2 * L / zfC1 * N + 5) :
    E₁ + E₂ ≤ (K₁ + 2 * K₂ * (1 + Real.log 10) / zfC1 + 5) * L ^ 2 := by
  have hc := zfC1_pos
  have hl10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hA : 0 ≤ 2 * L / zfC1 := by positivity
  have h1 : 2 * L / zfC1 * N ≤ 2 * L / zfC1 * (K₂ * (L + Real.log 10)) :=
    mul_le_mul_of_nonneg_left hN hA
  have h2 : 2 * L / zfC1 * (K₂ * (L + Real.log 10)) ≤ 2 * K₂ * (1 + Real.log 10) / zfC1 * L ^ 2 := by
    have : 2 * L / zfC1 * (K₂ * (L + Real.log 10)) =
        2 * K₂ / zfC1 * (L ^ 2 + Real.log 10 * L) := by ring
    rw [this, show 2 * K₂ * (1 + Real.log 10) / zfC1 * L ^ 2 =
        2 * K₂ / zfC1 * (L ^ 2 + Real.log 10 * L ^ 2) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : Real.log 10 * L ≤ Real.log 10 * L ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hl10
    linarith
  have h3 : K₁ * L ≤ K₁ * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hK₁.le
  nlinarith

open Classical in
/-- **(B4′) on the strip** `1 − zfC1/(2L) ⩽ Re s ⩽ 13/10`, `|Im s| ⩽ T`, with
`L = log(q(T + 2))`: an absolute `K` such that, for every `q ⩾ 1` and `χ` mod `q`, `T ⩾ 2`,
and every such `s` other than the exceptional zero,
* `L(s, χ) ≠ 0` (when `χ ≠ 1` or `s ≠ 1`), and
* for `s ≠ 1`, `‖L′/L(s, χ) + δ_χ/(s − 1) − ε_χ/(s − β₁)‖ ⩽ K L²`.
Here `δ_χ/(s − 1)` is `(if χ = 1 then 1/(s − 1) else 0)` and `ε_χ/(s − β₁)` is
`exEps q χ / (s − exBeta q)`. Sign convention: this is the `L′/L` form of §42.4's (B4′),
which is written for `−L′/L`. Unconditional; the exceptional zero is not excluded. -/
theorem logDeriv_strip_bound : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ), 2 ≤ T → ∀ s : ℂ,
      1 - zfC1 / (2 * Real.log (q * (T + 2))) ≤ s.re → s.re ≤ 13 / 10 → |s.im| ≤ T →
      ¬ (IsExc q χ ∧ s = exBeta q) →
      ((χ ≠ 1 ∨ s ≠ 1) → LFunction χ s ≠ 0) ∧
      (s ≠ 1 → ‖deriv (LFunction χ) s / LFunction χ s + (if χ = 1 then 1 / (s - 1) else 0)
          - exEps q χ / (s - exBeta q)‖ ≤ K * Real.log (q * (T + 2)) ^ 2) := by
  obtain ⟨K₁, hK₁, hB4⟩ := lzero_logDeriv_tenth
  obtain ⟨K₂, hK₂, hB3⟩ := lzero_count
  refine ⟨K₁ + 2 * K₂ * (1 + Real.log 10) / zfC1 + 5, by
    have := zfC1_pos; have : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num); positivity,
    fun q _ χ T hT s hσ hσ2 him hex => ?_⟩
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL1 := ps_L_ge_one hq1 hT
  have hσ9 : 9 / 10 ≤ s.re := (ps_edge_ge hL1).trans hσ
  have hne : (χ ≠ 1 ∨ s ≠ 1) → LFunction χ s ≠ 0 := by
    intro h
    by_cases hs1 : s = 1
    · have hχ : χ ≠ 1 := h.resolve_right (not_not.mpr hs1)
      rw [hs1]; exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
    · exact rect_LFunction_ne_zero q χ (by linarith) hσ (by linarith) hs1 hex
  refine ⟨hne, fun hs1 => ?_⟩
  set t := s.im with htdef
  have hs_eq : s = (s.re : ℂ) + t * I := (Complex.re_add_im s).symm
  have hdisc : ‖s - (11 / 10 + t * I)‖ ≤ 1 / 5 := by
    rw [hs_eq]; exact strip_mem_tenth_disc hσ9 hσ2
  have hLne := hne (Or.inr hs1)
  have h1 := hB4 q χ t s hdisc hs1 hLne
  have h2 := ps_zeros_sum_le q χ (by linarith) him hdisc hσ
  have h3 := hB3 q χ (1 / 10) t (by norm_num) le_rfl
  have hc : (1 + ((1 / 10 : ℝ) : ℂ) + t * I) = 11 / 10 + t * I := by push_cast; ring
  rw [hc, show Real.log (1 / (1 / 10 : ℝ)) = Real.log 10 by norm_num] at h3
  have hlt := ps_log_height_le hq1 him
  set L := Real.log (q * (T + 2)) with hLdef
  set Z₀ := ∑ᶠ ρ, (divisor (lzeroFn χ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) ρ : ℂ) / (s - ρ)
  set X := deriv (LFunction χ) s / LFunction χ s + (if χ = 1 then 1 / (s - 1) else 0)
  have hsplit : X - exEps q χ / (s - exBeta q) = (X - Z₀) + (Z₀ - exEps q χ / (s - exBeta q)) := by
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hN : ((∑ᶠ ρ, divisor (lzeroFn χ) (closedBall (11 / 10 + t * I : ℂ) (2 / 5)) ρ : ℤ) : ℝ)
      ≤ K₂ * (L + Real.log 10) := h3.trans (by nlinarith)
  exact ps_b4_arith hK₁ hK₂ hL1 hN (h1.trans (by nlinarith)) h2

open Classical in
/-- **(B4′)** (WS2), on the rectangle `[1 − zfC1/(2L), α] × [−T, T]`, `α = 1 + 1/log x`,
`L = log(q(T + 2))`: an absolute `K` such that for all `q ⩾ 1`, `χ` mod `q`, `x` with
`log x ⩾ 5`, `T ⩾ 2`, and `s` in the rectangle other than the exceptional zero,
`L(s, χ) ≠ 0` (when `χ ≠ 1` or `s ≠ 1`), and for `s ≠ 1`,
`‖L′/L(s, χ) + δ_χ/(s − 1) − ε_χ/(s − β₁)‖ ⩽ K L²`. Unconditional; the exceptional zero is
carried explicitly, not excluded. -/
theorem logDeriv_rect_bound : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (x T : ℝ), 5 ≤ Real.log x → 2 ≤ T → ∀ s : ℂ,
      1 - zfC1 / (2 * Real.log (q * (T + 2))) ≤ s.re → s.re ≤ 1 + 1 / Real.log x →
      |s.im| ≤ T → ¬ (IsExc q χ ∧ s = exBeta q) →
      ((χ ≠ 1 ∨ s ≠ 1) → LFunction χ s ≠ 0) ∧
      (s ≠ 1 → ‖deriv (LFunction χ) s / LFunction χ s + (if χ = 1 then 1 / (s - 1) else 0)
          - exEps q χ / (s - exBeta q)‖ ≤ K * Real.log (q * (T + 2)) ^ 2) := by
  obtain ⟨K, hK, h⟩ := logDeriv_strip_bound
  refine ⟨K, hK, fun q _ χ x T hx hT s hσ hσ2 him hex => h q χ T hT s hσ ?_ him hex⟩
  have : 1 / Real.log x ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hx
  linarith

/-! ### WS3 E3: the contour shift

Notation: `L = log(q(T + 2))`, `a = 1 − zfC1/(2L)`, `b = 1 − zfC1/(3L)`; the left edge `σ₁` is `b`
if `χ` is exceptional with `|β₁ − a| < zfC1/(12L)`, and `a` otherwise (§42.4 Step 2). The pole
at `β₁` is crossed iff `χ` is exceptional and `σ₁ < β₁`. -/

/-- `x^s/s`. -/
noncomputable def xsDiv (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s / s

theorem xsDiv_differentiableAt {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (xsDiv x) s := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  exact (differentiableAt_id.const_cpow (Or.inl hx0)).div differentiableAt_id hs

theorem xsDiv_differentiableOn {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (xsDiv x) {s : ℂ | 1 / 4 < s.re} := by
  intro s hs
  have : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  exact (xsDiv_differentiableAt hx this).differentiableWithinAt

theorem ps_quarter_open : IsOpen {s : ℂ | 1 / 4 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `dslope (x^s/s) p` is differentiable on `Re s > 1/4`, for `Re p > 1/4`. -/
theorem dslope_xsDiv_differentiableAt {x : ℝ} (hx : 0 < x) {p s : ℂ} (hp : 1 / 4 < p.re)
    (hs : 1 / 4 < s.re) : DifferentiableAt ℂ (dslope (xsDiv x) p) s := by
  have hU := ps_quarter_open
  have hd := (Complex.differentiableOn_dslope (hU.mem_nhds (show p ∈ {s : ℂ | 1 / 4 < s.re} from hp))).mpr
    (xsDiv_differentiableOn hx)
  exact hd.differentiableAt (hU.mem_nhds hs)

/-- `φ(s)/(s − p) = φ(p)/(s − p) + dslope φ p s` for `s ≠ p`. -/
theorem ps_dslope_expand (φ : ℂ → ℂ) {p s : ℂ} (hs : s ≠ p) :
    φ s / (s - p) = φ p / (s - p) + dslope φ p s := by
  rw [dslope_of_ne _ hs, slope_def_field]
  have : s - p ≠ 0 := sub_ne_zero.mpr hs
  field_simp
  ring

/-- A zero of order one has non-zero derivative. -/
theorem ps_deriv_ne_zero_of_order_one {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (h : analyticOrderAt f z = 1) : deriv f z ≠ 0 := by
  obtain ⟨k, hk, hkz, hev⟩ := (hf.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa using h)
  have hev' : f =ᶠ[𝓝 z] fun w => (w - z) * k w := by
    filter_upwards [hev] with w hw; rw [hw, pow_one, smul_eq_mul]
  have hd : HasDerivAt (fun w => (w - z) * k w) (1 * k z + (z - z) * deriv k z) z :=
    ((hasDerivAt_id z).sub_const z).mul hk.differentiableAt.hasDerivAt
  rw [hev'.deriv_eq, hd.deriv]
  simpa using hkz

/-- The logarithmic derivative of `g = (s − B) k`, `k = dslope g B`, when `g(B) = 0`. -/
theorem ps_logDeriv_dslope {g : ℂ → ℂ} (hg : Differentiable ℂ g) {B s : ℂ} (hB : g B = 0)
    (hs : s ≠ B) (hk : dslope g B s ≠ 0) :
    deriv g s / g s = 1 / (s - B) + deriv (dslope g B) s / dslope g B s := by
  have hkd : Differentiable ℂ (dslope g B) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      hg.differentiableOn)
  have geq : g = fun w => (w - B) * dslope g B w := by
    funext w
    have := sub_smul_dslope g B w
    rw [hB, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hd : HasDerivAt (fun w => (w - B) * dslope g B w)
      (1 * dslope g B s + (s - B) * deriv (dslope g B) s) s :=
    ((hasDerivAt_id s).sub_const B).mul (hkd s).hasDerivAt
  have hsB : s - B ≠ 0 := sub_ne_zero.mpr hs
  have hderiv : deriv g s = 1 * dslope g B s + (s - B) * deriv (dslope g B) s := by
    rw [show deriv g s = deriv (fun w => (w - B) * dslope g B w) s by rw [← geq] ]
    exact hd.deriv
  have hval : g s = (s - B) * dslope g B s := congrFun geq s
  rw [hderiv, hval]
  field_simp

/-- The left edge `σ₁` (§42.4 Step 2). -/
noncomputable def sigmaOne (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  open Classical in
  if IsExc q χ ∧ |exBeta q - (1 - zfC1 / (2 * Real.log (q * (T + 2))))|
      < zfC1 / (12 * Real.log (q * (T + 2)))
  then 1 - zfC1 / (3 * Real.log (q * (T + 2))) else 1 - zfC1 / (2 * Real.log (q * (T + 2)))

/-- The properties of `σ₁`: `a ⩽ σ₁ ⩽ b`, and `|σ₁ − β₁| ⩾ zfC1/(12L)` for exceptional `χ`. -/
theorem sigmaOne_props (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hL : 0 < Real.log (q * (T + 2))) :
    1 - zfC1 / (2 * Real.log (q * (T + 2))) ≤ sigmaOne q χ T ∧
      sigmaOne q χ T ≤ 1 - zfC1 / (3 * Real.log (q * (T + 2))) ∧
      (IsExc q χ → zfC1 / (12 * Real.log (q * (T + 2))) ≤ |sigmaOne q χ T - exBeta q|) := by
  set L := Real.log (q * (T + 2)) with hLdef
  have hc := zfC1_pos
  have e2 : zfC1 / (2 * L) = 6 * (zfC1 / (12 * L)) := by field_simp; ring
  have e3 : zfC1 / (3 * L) = 4 * (zfC1 / (12 * L)) := by field_simp; ring
  have h12 : 0 < zfC1 / (12 * L) := by positivity
  unfold sigmaOne
  rw [← hLdef]
  split_ifs with h
  · refine ⟨by linarith, le_rfl, fun _ => ?_⟩
    have h1 := h.2
    rw [abs_lt] at h1
    rw [le_abs]; left; linarith
  · refine ⟨le_rfl, by linarith, fun hE => ?_⟩
    have : ¬ (|exBeta q - (1 - zfC1 / (2 * L))| < zfC1 / (12 * L)) := fun h' => h ⟨hE, h'⟩
    rw [not_lt] at this
    rwa [abs_sub_comm]

/-- The pole at `β₁` is crossed: `χ` is exceptional and `σ₁ < β₁`. -/
def poleP (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Prop :=
  IsExc q χ ∧ sigmaOne q χ T < exBeta q

/-- `lzeroFn χ` has no zero on the strip `Re s ⩾ 1 − zfC1/(2L)`, `|Im s| ⩽ T + 1`, other than the
exceptional zero. -/
theorem ps_lzeroFn_ne_zero (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hT : 0 ≤ T) {s : ℂ} (hσ : 1 - zfC1 / (2 * Real.log (q * (T + 2))) ≤ s.re)
    (him : |s.im| ≤ T + 1) (hex : ¬ (IsExc q χ ∧ s = exBeta q)) : lzeroFn χ s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1]; exact lzeroFn_at_one_ne_zero χ
  · rw [Ne, lzeroFn_eq_zero_iff χ hs1]
    exact rect_LFunction_ne_zero q χ hT hσ him hs1 hex

/-- On the closed rectangle, a point equal to `β₁` for exceptional `χ` is the crossed pole. -/
theorem ps_exc_in_rect_pole (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hL : 0 < Real.log (q * (T + 2))) {s : ℂ} (hre : sigmaOne q χ T ≤ s.re)
    (h : IsExc q χ ∧ s = exBeta q) : poleP q χ T := by
  refine ⟨h.1, ?_⟩
  have hsre : s.re = exBeta q := by rw [h.2]; simp
  have hne := (sigmaOne_props q χ hL).2.2 h.1
  have h12 : 0 < zfC1 / (12 * Real.log (q * (T + 2))) := div_pos zfC1_pos (by linarith)
  rcases lt_or_eq_of_le (hsre ▸ hre) with h' | h'
  · exact h'
  · rw [h', sub_self, abs_zero] at hne; linarith

/-- The exceptional zero is a zero of `lzeroFn χ`, with non-zero derivative. -/
theorem ps_exc_lzeroFn {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hE : IsExc q χ) :
    lzeroFn χ (exBeta q) = 0 ∧ deriv (lzeroFn χ) (exBeta q) ≠ 0 := by
  obtain ⟨-, -, -, -, hlt, hz, hsimp, -⟩ := isExc_props hE
  have hB1 : (exBeta q : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  refine ⟨(lzeroFn_eq_zero_iff χ hB1).mpr hz, ?_⟩
  apply ps_deriv_ne_zero_of_order_one ((lzeroFn_differentiable χ).analyticAt _)
  rw [lzeroFn_analyticOrderAt_eq χ hB1, hsimp]

open Classical in
/-- `G`: `lzeroFn χ` with the crossed exceptional zero divided out. -/
noncomputable def shiftG (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℂ → ℂ :=
  if poleP q χ T then dslope (lzeroFn χ) (exBeta q) else lzeroFn χ

theorem shiftG_differentiable (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Differentiable ℂ (shiftG q χ T) := by
  unfold shiftG
  split_ifs
  · exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (lzeroFn_differentiable χ).differentiableOn)
  · exact lzeroFn_differentiable χ

/-- `G` has no zero on the closed rectangle `[σ₁, ·] × [−T, T]`. -/
theorem shiftG_ne_zero (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 2 ≤ T)
    {s : ℂ} (hre : sigmaOne q χ T ≤ s.re) (him : |s.im| ≤ T) : shiftG q χ T s ≠ 0 := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL1 := ps_L_ge_one hq1 hT
  have hL : 0 < Real.log (q * (T + 2)) := by linarith
  have hσ : 1 - zfC1 / (2 * Real.log (q * (T + 2))) ≤ s.re :=
    (sigmaOne_props q χ hL).1.trans hre
  have him1 : |s.im| ≤ T + 1 := by linarith
  unfold shiftG
  split_ifs with hp
  · obtain ⟨hz, hd⟩ := ps_exc_lzeroFn hp.1
    by_cases hsB : s = exBeta q
    · rw [hsB, dslope_same]; exact hd
    · rw [dslope_of_ne _ hsB, slope_def_field, hz, sub_zero]
      exact div_ne_zero (ps_lzeroFn_ne_zero q χ (by linarith) hσ him1 (fun h => hsB h.2))
        (sub_ne_zero.mpr hsB)
  · exact ps_lzeroFn_ne_zero q χ (by linarith) hσ him1
      (fun h => hp (ps_exc_in_rect_pole q χ hL hre h))

open Classical in
/-- `h = F − (principal parts)`, written so that it is holomorphic on the rectangle:
`−(G′/G)(s)·x^s/s + δ_χ·dslope(x^s/s, 1) − 1_{pole}·dslope(x^s/s, β₁)`. -/
noncomputable def shiftH (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x T : ℝ)
    (s : ℂ) : ℂ :=
  -(deriv (shiftG q χ T) s / shiftG q χ T s) * xsDiv x s
    + (if χ = 1 then dslope (xsDiv x) 1 s else 0)
    - (if poleP q χ T then dslope (xsDiv x) (exBeta q) s else 0)

open Classical in
/-- `h` is complex differentiable at every point of the closed rectangle. -/
theorem shiftH_differentiableAt (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {x T : ℝ}
    (hx : 0 < x) (hT : 2 ≤ T) {s : ℂ} (hre : sigmaOne q χ T ≤ s.re) (him : |s.im| ≤ T) :
    DifferentiableAt ℂ (shiftH q χ x T) s := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL1 := ps_L_ge_one hq1 hT
  have hσ9 : 9 / 10 ≤ s.re := (ps_edge_ge hL1).trans ((sigmaOne_props q χ (by linarith)).1.trans hre)
  have hs4 : 1 / 4 < s.re := by linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hσ9; norm_num at hσ9
  have hG := shiftG_differentiable q χ T
  have hGd : DifferentiableAt ℂ (deriv (shiftG q χ T)) s := hG.deriv s
  have hGne := shiftG_ne_zero q χ hT hre him
  have h1 : DifferentiableAt ℂ (fun s => -(deriv (shiftG q χ T) s / shiftG q χ T s) * xsDiv x s) s :=
    ((hGd.div (hG s) hGne).neg).mul (xsDiv_differentiableAt hx hs0)
  have h2 : DifferentiableAt ℂ (fun s => if χ = 1 then dslope (xsDiv x) 1 s else 0) s := by
    split_ifs
    · exact dslope_xsDiv_differentiableAt hx (by norm_num) hs4
    · exact differentiableAt_const _
  have h3 : DifferentiableAt ℂ
      (fun s => if poleP q χ T then dslope (xsDiv x) (exBeta q) s else 0) s := by
    split_ifs with hp
    · have := exBeta_ge_half hp.1
      exact dslope_xsDiv_differentiableAt hx (by simp; linarith) hs4
    · exact differentiableAt_const _
  exact (h1.add h2).sub h3

open Classical in
/-- The poles inside the rectangle: `{1}` for `χ = 1`, `{β₁}` if the pole at `β₁` is crossed. -/
noncomputable def shiftP (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ :=
  if χ = 1 then {1} else if poleP q χ T then {(exBeta q : ℂ)} else ∅

open Classical in
/-- The residues: `x` at `s = 1`, `−x^{β₁}/β₁` at `β₁`. -/
noncomputable def shiftC (x B : ℝ) : ℂ → ℕ → ℂ :=
  fun p _ => if p = 1 then (x : ℂ) else -xsDiv x B

open Classical in
/-- The sum of the residues, `δ_χ x − 1_{pole} x^{β₁}/β₁`. -/
noncomputable def shiftRes (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  (if χ = 1 then (x : ℂ) else 0) - (if poleP q χ T then xsDiv x (exBeta q) else 0)

theorem poleP_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T : ℝ}
    (hp : poleP q χ T) : χ ≠ 1 := (isExc_props hp.1).2.1

theorem exBeta_ne_one_of_isExc {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hE : IsExc q χ) : (exBeta q : ℂ) ≠ 1 := by
  have := (isExc_props hE).2.2.2.2.1
  intro h; have h' := congrArg Complex.re h; simp at h'; linarith

theorem xsDiv_one (x : ℝ) : xsDiv x 1 = x := by simp [xsDiv]

/-- `psiIntegrand = −(L′/L)(s)·(x^s/s)`. -/
theorem psiIntegrand_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ) (s : ℂ) :
    psiIntegrand χ x s = -(deriv (LFunction χ) s / LFunction χ s) * xsDiv x s := by
  simp only [psiIntegrand, xsDiv]; ring

open Classical in
/-- **The decomposition** `F = (principal parts) + h` at every point of the closed rectangle other
than the poles. -/
theorem shift_identity_pt (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {x T : ℝ}
    (hT : 2 ≤ T) {s : ℂ} (hre : sigmaOne q χ T ≤ s.re) (him : |s.im| ≤ T) (hs1 : s ≠ 1)
    (hsB : ¬ (poleP q χ T ∧ s = exBeta q)) :
    psiIntegrand χ x s = principalPart (shiftP q χ T) 1 (shiftC x (exBeta q)) s +
      shiftH q χ x T s := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL1 := ps_L_ge_one hq1 hT
  have hL : 0 < Real.log (q * (T + 2)) := by linarith
  have hσ : 1 - zfC1 / (2 * Real.log (q * (T + 2))) ≤ s.re :=
    (sigmaOne_props q χ hL).1.trans hre
  have hex : ¬ (IsExc q χ ∧ s = exBeta q) := fun h =>
    hsB ⟨ps_exc_in_rect_pole q χ hL hre h, h.2⟩
  have hLne : LFunction χ s ≠ 0 := rect_LFunction_ne_zero q χ (by linarith) hσ (by linarith) hs1 hex
  have hGne := shiftG_ne_zero q χ hT hre him
  rw [psiIntegrand_eq]
  by_cases hχ : χ = 1
  · subst hχ
    have hp : ¬ poleP q (1 : DirichletCharacter ℂ q) T := fun hp => poleP_ne_one hp rfl
    have hP : shiftP q (1 : DirichletCharacter ℂ q) T = {1} := by simp [shiftP]
    have hG : shiftG q (1 : DirichletCharacter ℂ q) T = lzeroFn (1 : DirichletCharacter ℂ q) := by
      simp [shiftG, hp]
    have hgl := lzeroFn_logDeriv_eq (1 : DirichletCharacter ℂ q) hs1 hLne
    simp only [↓reduceIte] at hgl
    rw [hP]
    simp only [principalPart, Finset.sum_singleton, Finset.Icc_self, shiftC, shiftH, hG,
      hp, ↓reduceIte, pow_one]
    rw [hgl]
    have hexp := ps_dslope_expand (xsDiv x) hs1
    rw [xsDiv_one] at hexp
    linear_combination hexp
  · rw [← lzeroFn_of_ne_one hχ]
    by_cases hp : poleP q χ T
    · have hP : shiftP q χ T = {(exBeta q : ℂ)} := by simp [shiftP, hχ, hp]
      have hG : shiftG q χ T = dslope (lzeroFn χ) (exBeta q) := by simp [shiftG, hp]
      have hsB' : s ≠ exBeta q := fun h => hsB ⟨hp, h⟩
      obtain ⟨hz, -⟩ := ps_exc_lzeroFn hp.1
      have hk : dslope (lzeroFn χ) (exBeta q) s ≠ 0 := by rw [← hG]; exact hGne
      have hgl := ps_logDeriv_dslope (lzeroFn_differentiable χ) hz hsB' hk
      have hB1 := exBeta_ne_one_of_isExc hp.1
      rw [hP]
      simp only [principalPart, Finset.sum_singleton, Finset.Icc_self, shiftC, shiftH, hG, hgl,
        hχ, hp, hB1, ↓reduceIte, pow_one]
      have hexp := ps_dslope_expand (xsDiv x) hsB'
      linear_combination (-1 : ℂ) * hexp
    · have hP : shiftP q χ T = ∅ := by simp [shiftP, hχ, hp]
      have hG : shiftG q χ T = lzeroFn χ := by simp [shiftG, hp]
      rw [hP]
      simp only [principalPart, Finset.sum_empty, shiftH, hG, hχ, hp, ↓reduceIte]
      ring

/-- The sum of the residues is `shiftRes`. -/
theorem shift_residue_sum (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x T : ℝ) :
    ∑ p ∈ shiftP q χ T, shiftC x (exBeta q) p 1 = shiftRes q χ x T := by
  classical
  by_cases hχ : χ = 1
  · subst hχ
    have hp : ¬ poleP q (1 : DirichletCharacter ℂ q) T := fun hp => poleP_ne_one hp rfl
    simp [shiftP, shiftC, shiftRes, hp]
  · by_cases hp : poleP q χ T
    · have hB1 := exBeta_ne_one_of_isExc hp.1
      simp [shiftP, shiftC, shiftRes, hχ, hp, hB1]
    · simp [shiftP, shiftRes, hχ, hp]

/-- `α = 1 + 1/log x ∈ (1, 6/5]` for `log x ⩾ 5`. -/
theorem ps_alpha_bounds {x : ℝ} (hx : 5 ≤ Real.log x) :
    1 < 1 + 1 / Real.log x ∧ 1 + 1 / Real.log x ≤ 6 / 5 := by
  have h0 : 0 < 1 / Real.log x := by apply div_pos one_pos; linarith
  have h1 : 1 / Real.log x ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hx
  constructor <;> linarith

/-- `σ₁ < 1` and `σ₁ ⩾ 9/10`. -/
theorem sigmaOne_bounds (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 2 ≤ T) :
    9 / 10 ≤ sigmaOne q χ T ∧ sigmaOne q χ T < 1 := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL1 := ps_L_ge_one hq1 hT
  obtain ⟨h1, h2, -⟩ := sigmaOne_props q χ (by linarith : 0 < Real.log (q * (T + 2)))
  have : 0 < zfC1 / (3 * Real.log (q * (T + 2))) := div_pos zfC1_pos (by linarith)
  exact ⟨(ps_edge_ge hL1).trans h1, by linarith⟩

/-- The poles lie strictly inside the rectangle `[σ₁, α] × [−T, T]`. -/
theorem shiftP_inOpenRect (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {x T : ℝ}
    (hx : 5 ≤ Real.log x) (hT : 2 ≤ T) :
    ∀ p ∈ shiftP q χ T, InOpenRect ((sigmaOne q χ T : ℂ) - T * I)
      ((1 + 1 / Real.log x : ℝ) + T * I) p := by
  classical
  obtain ⟨hσ9, hσ1⟩ := sigmaOne_bounds q χ hT
  obtain ⟨hα1, -⟩ := ps_alpha_bounds hx
  intro p hp
  unfold shiftP at hp
  split_ifs at hp with hχ hpole
  · rw [Finset.mem_singleton] at hp; subst hp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · rw [Finset.mem_singleton] at hp; subst hp
    have hlt := (isExc_props hpole.1).2.2.2.2.1
    have hinv : 0 < (Real.log x)⁻¹ := by apply inv_pos.mpr; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · exact hpole.2
    · linarith
    · linarith
    · linarith
  · simp at hp

theorem ps_re_add (u v : ℝ) : ((u : ℂ) + v * I).re = u := by simp

theorem ps_im_add (u v : ℝ) : ((u : ℂ) + v * I).im = v := by simp

/-- The boundary integral depends only on the values on the four edges. -/
theorem rectBoundary_congr_edges {f g : ℂ → ℂ} {z w : ℂ}
    (hh : ∀ u ∈ [[z.re, w.re]], f (u + z.im * I) = g (u + z.im * I) ∧
      f (u + w.im * I) = g (u + w.im * I))
    (hv : ∀ y ∈ [[z.im, w.im]], f (w.re + y * I) = g (w.re + y * I) ∧
      f (z.re + y * I) = g (z.re + y * I)) :
    rectBoundary f z w = rectBoundary g z w := by
  unfold rectBoundary
  rw [intervalIntegral.integral_congr (fun u hu => (hh u hu).1),
    intervalIntegral.integral_congr (fun u hu => (hh u hu).2),
    intervalIntegral.integral_congr (fun y hy => (hv y hy).1),
    intervalIntegral.integral_congr (fun y hy => (hv y hy).2)]

/-- A point of an edge of the rectangle is neither `1` nor the crossed pole. -/
theorem shift_edge_avoid (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {x T : ℝ}
    (hx : 5 ≤ Real.log x) (hT : 2 ≤ T) {s : ℂ}
    (he : s.re = sigmaOne q χ T ∨ s.re = 1 + 1 / Real.log x ∨ |s.im| = T) :
    s ≠ 1 ∧ ¬ (poleP q χ T ∧ s = exBeta q) := by
  obtain ⟨hσ9, hσ1⟩ := sigmaOne_bounds q χ hT
  obtain ⟨hα1, -⟩ := ps_alpha_bounds hx
  constructor
  · rintro rfl
    rw [Complex.one_re, Complex.one_im, abs_zero] at he
    rcases he with h | h | h <;> linarith
  · rintro ⟨hp, rfl⟩
    have hlt := (isExc_props hp.1).2.2.2.2.1
    rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero] at he
    rcases he with h | h | h
    · linarith [hp.2]
    · linarith
    · linarith

open Classical in
/-- **The residue step.** The boundary integral of `F` over `[σ₁, α] × [−T, T]` is
`2πi (δ_χ x − 1_{pole} x^{β₁}/β₁)`, through `rectBoundary_residue` applied to the filled-in `h`
(`shiftH`, holomorphic on the closed rectangle), never to `F` minus its principal parts. -/
theorem shift_rectBoundary (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {x T : ℝ}
    (hxpos : 0 < x) (hx : 5 ≤ Real.log x) (hT : 2 ≤ T) :
    rectBoundary (psiIntegrand χ x) ((sigmaOne q χ T : ℂ) - T * I)
      ((1 + 1 / Real.log x : ℝ) + T * I) = 2 * Real.pi * I * shiftRes q χ x T := by
  set σ₁ := sigmaOne q χ T with hσdef
  set α := 1 + 1 / Real.log x with hαdef
  obtain ⟨hσ9, hσ1⟩ := sigmaOne_bounds q χ hT
  obtain ⟨hα1, hα6⟩ := ps_alpha_bounds hx
  have hσα : σ₁ ≤ α := by linarith
  have hT0 : 0 ≤ T := by linarith
  have ez1 : ((σ₁ : ℂ) - T * I).re = σ₁ := by simp
  have ez2 : ((σ₁ : ℂ) - T * I).im = -T := by simp
  have ew1 : ((α : ℂ) + T * I).re = α := by simp
  have ew2 : ((α : ℂ) + T * I).im = T := by simp
  have hpt : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ α → |s.im| ≤ T →
      (s.re = σ₁ ∨ s.re = α ∨ |s.im| = T) →
      psiIntegrand χ x s = principalPart (shiftP q χ T) 1 (shiftC x (exBeta q)) s +
        shiftH q χ x T s := by
    intro s h1 _ h3 he
    obtain ⟨hs1, hsB⟩ := shift_edge_avoid q χ hx hT he
    exact shift_identity_pt q χ hT h1 h3 hs1 hsB
  rw [rectBoundary_congr_edges (g := fun s => principalPart (shiftP q χ T) 1 (shiftC x (exBeta q)) s +
      shiftH q χ x T s)]
  · rw [rectBoundary_residue _ _ (shiftP q χ T) (shiftP_inOpenRect q χ hx hT) 1 le_rfl _
      (shiftH q χ x T) ∅ Set.countable_empty, shift_residue_sum]
    · intro s hs
      rw [ez1, ez2, ew1, ew2, mem_reProdIm, Set.uIcc_of_le hσα, Set.uIcc_of_le (by linarith)] at hs
      obtain ⟨⟨h1, _⟩, h3, h4⟩ := hs
      exact (shiftH_differentiableAt q χ hxpos hT h1 (abs_le.mpr ⟨h3, h4⟩)).continuousAt.continuousWithinAt
    · intro s hs
      rw [ez1, ez2, ew1, ew2, min_eq_left hσα, max_eq_right hσα, min_eq_left (by linarith),
        max_eq_right (by linarith), Set.sdiff_empty, mem_reProdIm] at hs
      obtain ⟨⟨h1, _⟩, h3, h4⟩ := hs
      exact shiftH_differentiableAt q χ hxpos hT h1.le (abs_le.mpr ⟨h3.le, h4.le⟩)
  · intro u hu
    rw [ez1, ew1, Set.uIcc_of_le hσα] at hu
    rw [ez2, ew2]
    have hTa : |(-T : ℝ)| = T := by rw [abs_neg, abs_of_nonneg hT0]
    have hTb : |T| = T := abs_of_nonneg hT0
    constructor
    · exact hpt _ (by rw [ps_re_add]; exact hu.1) (by rw [ps_re_add]; exact hu.2)
        (by rw [ps_im_add]; exact hTa.le) (Or.inr (Or.inr (by rw [ps_im_add]; exact hTa)))
    · exact hpt _ (by rw [ps_re_add]; exact hu.1) (by rw [ps_re_add]; exact hu.2)
        (by rw [ps_im_add]; exact hTb.le) (Or.inr (Or.inr (by rw [ps_im_add]; exact hTb)))
  · intro y hy
    rw [ez2, ew2, Set.uIcc_of_le (by linarith)] at hy
    rw [ez1, ew1]
    have hy' : |y| ≤ T := abs_le.mpr hy
    constructor
    · exact hpt _ (by rw [ps_re_add]; exact hσα) (by rw [ps_re_add])
        (by rw [ps_im_add]; exact hy') (Or.inr (Or.inl (ps_re_add _ _)))
    · exact hpt _ (by rw [ps_re_add]) (by rw [ps_re_add]; exact hσα)
        (by rw [ps_im_add]; exact hy') (Or.inl (ps_re_add _ _))

/-! ### WS3: the bounds on the edges (§42.4 Steps 4–5) -/

theorem ps_norm_sub_ge_re (s p : ℂ) : |s.re - p.re| ≤ ‖s - p‖ := by
  have := Complex.abs_re_le_norm (s - p); simpa using this

theorem ps_norm_sub_ge_im (s p : ℂ) : |s.im - p.im| ≤ ‖s - p‖ := by
  have := Complex.abs_im_le_norm (s - p); simpa using this

open Classical in
theorem ps_delta_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) {m : ℝ} (hm : 0 < m)
    (h : m ≤ ‖s - 1‖) : ‖(if χ = 1 then 1 / (s - 1) else 0 : ℂ)‖ ≤ 1 / m := by
  split_ifs
  · rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hm h
  · rw [norm_zero]; positivity

theorem ps_eps_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) {m : ℝ}
    (hm : 0 < m) (h : IsExc q χ → m ≤ ‖s - exBeta q‖) :
    ‖exEps q χ / (s - exBeta q)‖ ≤ 1 / m := by
  by_cases hE : IsExc q χ
  · rw [exEps_of_isExc hE, norm_div, norm_one]; exact one_div_le_one_div_of_le hm (h hE)
  · rw [exEps_of_not_isExc hE, zero_div, norm_zero]; positivity

/-- The triangle inequality for (B4′): `‖A‖ ⩽ ‖A + d − e‖ + ‖d‖ + ‖e‖`. -/
theorem ps_tri {A d e : ℂ} {M : ℝ} (h : ‖A + d - e‖ ≤ M) : ‖A‖ ≤ M + ‖d‖ + ‖e‖ := by
  have h1 : A = (A + d - e) - d + e := by ring
  calc ‖A‖ = ‖(A + d - e) - d + e‖ := by rw [← h1]
    _ ≤ ‖(A + d - e) - d‖ + ‖e‖ := norm_add_le _ _
    _ ≤ ‖A + d - e‖ + ‖d‖ + ‖e‖ := by linarith [norm_sub_le (A + d - e) d]
    _ ≤ M + ‖d‖ + ‖e‖ := by linarith

/-- `‖F(s)‖ = ‖L′/L(s)‖ x^{Re s}/‖s‖`. -/
theorem psiIntegrand_norm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x)
    (s : ℂ) : ‖psiIntegrand χ x s‖ =
      ‖deriv (LFunction χ) s / LFunction χ s‖ * x ^ s.re / ‖s‖ := by
  rw [psiIntegrand, norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx]

/-- `x^u ⩽ e·x` for `u ⩽ 1 + 1/log x`, `x ⩾ 2`. -/
theorem ps_rpow_le_ex {x u : ℝ} (hx : 2 ≤ x) (hu : u ≤ 1 + 1 / Real.log x) :
    x ^ u ≤ Real.exp 1 * x := by
  have hx1 : 1 < x := by linarith
  calc x ^ u ≤ x ^ (1 + 1 / Real.log x) := Real.rpow_le_rpow_of_exponent_le hx1.le hu
    _ = Real.exp 1 * x := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, pc_rpow_inv_log x hx1]; ring

/-- **The integrand on the left edge** (§42.4 Step 5): for `s = σ₁ + it`, `|t| ⩽ T`,
`‖F(s)‖ ⩽ K L² x^{σ₁}/√(σ₁² + t²)`. -/
theorem left_integrand_bound : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (x T : ℝ), 2 ≤ x → 2 ≤ T → ∀ t : ℝ, |t| ≤ T →
      ‖psiIntegrand χ x ((sigmaOne q χ T : ℂ) + t * I)‖ ≤
        K * Real.log (q * (T + 2)) ^ 2 * x ^ sigmaOne q χ T /
          Real.sqrt (sigmaOne q χ T ^ 2 + t ^ 2) := by
  obtain ⟨K, hK, hB4⟩ := logDeriv_strip_bound
  have hc := zfC1_pos
  refine ⟨K + 15 / zfC1, by positivity, fun q _ χ x T hx hT t ht => ?_⟩
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL1 := ps_L_ge_one hq1 hT
  set L := Real.log (q * (T + 2)) with hLdef
  have hL : 0 < L := by linarith
  set σ₁ := sigmaOne q χ T with hσdef
  obtain ⟨ha, hb, hE⟩ := sigmaOne_props q χ hL
  obtain ⟨hσ9, hσ1⟩ := sigmaOne_bounds q χ hT
  set s : ℂ := (σ₁ : ℂ) + t * I with hsdef
  have hsre : s.re = σ₁ := ps_re_add _ _
  have hsim : s.im = t := ps_im_add _ _
  have h3 : 0 < zfC1 / (3 * L) := by positivity
  have h12 : 0 < zfC1 / (12 * L) := by positivity
  have hs1d : zfC1 / (3 * L) ≤ ‖s - 1‖ := by
    have := ps_norm_sub_ge_re s 1
    rw [hsre, Complex.one_re, abs_of_neg (by linarith)] at this
    linarith
  have hsBd : IsExc q χ → zfC1 / (12 * L) ≤ ‖s - exBeta q‖ := by
    intro hEx
    have := ps_norm_sub_ge_re s (exBeta q)
    rw [hsre, Complex.ofReal_re] at this
    exact (hE hEx).trans this
  have hs1 : s ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hs1d; linarith
  have hex : ¬ (IsExc q χ ∧ s = exBeta q) := by
    rintro ⟨hEx, h⟩; have := hsBd hEx; rw [h, sub_self, norm_zero] at this; linarith
  have hY := (hB4 q χ T hT s (by rw [hsre]; exact ha) (by rw [hsre]; linarith)
    (by rw [hsim]; exact ht) hex).2 hs1
  have hA := ps_tri hY
  have hd := ps_delta_norm_le χ s h3 hs1d
  have he := ps_eps_norm_le χ s h12 hsBd
  have e3 : 1 / (zfC1 / (3 * L)) = 3 * L / zfC1 := by field_simp
  have e12 : 1 / (zfC1 / (12 * L)) = 12 * L / zfC1 := by field_simp
  rw [e3] at hd; rw [e12] at he
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hlog : ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ (K + 15 / zfC1) * L ^ 2 := by
    have : 3 * L / zfC1 + 12 * L / zfC1 = 15 / zfC1 * L := by field_simp; ring
    have h15 : 15 / zfC1 * L ≤ 15 / zfC1 * L ^ 2 := mul_le_mul_of_nonneg_left hLL (by positivity)
    nlinarith
  have hxpos : 0 < x := by linarith
  rw [psiIntegrand_norm χ hxpos, hsre, hsdef, Complex.norm_add_mul_I]
  have hsq : 0 < Real.sqrt (σ₁ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff_of_pos_right hsq]
  exact mul_le_mul_of_nonneg_right hlog (by positivity)

/-- **The integrand on the horizontal edges** (§42.4 Step 4): for `σ₁ ⩽ Re s ⩽ α` and
`|Im s| = T`, `‖F(s)‖ ⩽ K L² x/T`. -/
theorem horiz_integrand_bound : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (x T : ℝ), 2 ≤ x → 5 ≤ Real.log x → 2 ≤ T → ∀ s : ℂ,
      sigmaOne q χ T ≤ s.re → s.re ≤ 1 + 1 / Real.log x → |s.im| = T →
      ‖psiIntegrand χ x s‖ ≤ K * Real.log (q * (T + 2)) ^ 2 * x / T := by
  obtain ⟨K, hK, hB4⟩ := logDeriv_strip_bound
  refine ⟨(K + 1) * Real.exp 1, by positivity, fun q _ χ x T hx hlx hT s hre hre2 him => ?_⟩
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL1 := ps_L_ge_one hq1 hT
  set L := Real.log (q * (T + 2)) with hLdef
  have hL : 0 < L := by linarith
  obtain ⟨ha, -, -⟩ := sigmaOne_props q χ hL
  obtain ⟨-, hα6⟩ := ps_alpha_bounds hlx
  have hT0 : (0 : ℝ) < T := by linarith
  have hs1d : T ≤ ‖s - 1‖ := by
    have := ps_norm_sub_ge_im s 1; rwa [Complex.one_im, sub_zero, him] at this
  have hsBd : IsExc q χ → T ≤ ‖s - exBeta q‖ := by
    intro _
    have := ps_norm_sub_ge_im s (exBeta q); rwa [Complex.ofReal_im, sub_zero, him] at this
  have hs1 : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hs1d; linarith
  have hex : ¬ (IsExc q χ ∧ s = exBeta q) := by
    rintro ⟨hEx, h⟩; have := hsBd hEx; rw [h, sub_self, norm_zero] at this; linarith
  have hY := (hB4 q χ T hT s (ha.trans hre) (by linarith) him.le hex).2 hs1
  have hA := ps_tri hY
  have hd := ps_delta_norm_le χ s hT0 hs1d
  have he := ps_eps_norm_le χ s hT0 hsBd
  have hT2 : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT
  have hlog : ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ (K + 1) * L ^ 2 := by nlinarith
  have hxpos : 0 < x := by linarith
  have hsn : T ≤ ‖s‖ := by have := Complex.abs_im_le_norm s; rwa [him] at this
  have hxs := ps_rpow_le_ex hx hre2
  rw [psiIntegrand_norm χ hxpos]
  calc ‖deriv (LFunction χ) s / LFunction χ s‖ * x ^ s.re / ‖s‖
      ≤ (K + 1) * L ^ 2 * (Real.exp 1 * x) / T := by
        apply div_le_div₀ (by positivity) _ hT0 hsn
        exact mul_le_mul hlog hxs (by positivity) (by positivity)
    _ = (K + 1) * Real.exp 1 * L ^ 2 * x / T := by ring

/-- `∫_{−T}^{T} dt/√(σ² + t²) = 2 arsinh(T/σ)` for `σ > 0`. -/
theorem ps_integral_inv_sqrt {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    ∫ t in (-T)..T, 1 / Real.sqrt (σ ^ 2 + t ^ 2) = 2 * Real.arsinh (T / σ) := by
  have hpos : ∀ t : ℝ, 0 < Real.sqrt (σ ^ 2 + t ^ 2) := fun t => Real.sqrt_pos.mpr (by positivity)
  have hder : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt (fun t => Real.arsinh (t / σ))
      (1 / Real.sqrt (σ ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 := (Real.hasDerivAt_arsinh (t / σ)).comp t ((hasDerivAt_id t).div_const σ)
    refine HasDerivAt.congr_deriv h1 ?_
    have hs : Real.sqrt (1 + (t / σ) ^ 2) = Real.sqrt (σ ^ 2 + t ^ 2) / σ := by
      rw [show 1 + (t / σ) ^ 2 = (σ ^ 2 + t ^ 2) / σ ^ 2 by field_simp, Real.sqrt_div
        (by positivity), Real.sqrt_sq hσ.le]
    rw [hs]
    have := hpos t
    field_simp
  have hcont : Continuous fun t : ℝ => 1 / Real.sqrt (σ ^ 2 + t ^ 2) :=
    continuous_const.div (by fun_prop) (fun t => (hpos t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _),
    neg_div, Real.arsinh_neg]
  ring

/-- `arsinh y ⩽ log(1 + 2y)` for `y ⩾ 0`. -/
theorem ps_arsinh_le {y : ℝ} (hy : 0 ≤ y) : Real.arsinh y ≤ Real.log (1 + 2 * y) := by
  unfold Real.arsinh
  have hs : Real.sqrt (1 + y ^ 2) ≤ 1 + y := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have hp : 0 < y + Real.sqrt (1 + y ^ 2) :=
    add_pos_of_nonneg_of_pos hy (Real.sqrt_pos.mpr (by positivity))
  exact Real.log_le_log hp (by linarith)

/-- `∫_{−T}^{T} dt/√(σ² + t²) ⩽ 8 log T` for `σ ⩾ 1/2`, `T ⩾ 2`. -/
theorem ps_integral_inv_sqrt_le {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hT : 2 ≤ T) :
    ∫ t in (-T)..T, 1 / Real.sqrt (σ ^ 2 + t ^ 2) ≤ 8 * Real.log T := by
  have hσ0 : 0 < σ := by linarith
  rw [ps_integral_inv_sqrt hσ0]
  have hy : 0 ≤ T / σ := by positivity
  have h1 := ps_arsinh_le hy
  have hTσ : T / σ ≤ 2 * T := by rw [div_le_iff₀ hσ0]; nlinarith
  have h2 : Real.log (1 + 2 * (T / σ)) ≤ Real.log (1 + 4 * T) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log (1 + 4 * T) ≤ 4 * Real.log T := by
    rw [show (4 : ℝ) * Real.log T = Real.log (T ^ 4) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    have : 8 * T ≤ T ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hT 3]
    nlinarith
  linarith

theorem ps_norm_two_pi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num

theorem ps_norm_two_pi_I : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
  rw [norm_mul, ps_norm_two_pi, Complex.norm_I, mul_one]

/-- **The left integral** (§42.4 Step 5): `‖(2π)⁻¹ ∫_{−T}^{T} F(σ₁ + it) dt‖ ⩽ K L² x^{σ₁} log T`. -/
theorem left_integral_bound : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (x T : ℝ), 2 ≤ x → 2 ≤ T →
      ‖(∫ t in (-T)..T, psiIntegrand χ x ((sigmaOne q χ T : ℂ) + t * I)) / (2 * Real.pi)‖ ≤
        K * Real.log (q * (T + 2)) ^ 2 * x ^ sigmaOne q χ T * Real.log T := by
  obtain ⟨K, hK, hF⟩ := left_integrand_bound
  refine ⟨2 * K, by positivity, fun q _ χ x T hx hT => ?_⟩
  set σ₁ := sigmaOne q χ T with hσdef
  obtain ⟨hσ9, -⟩ := sigmaOne_bounds q χ hT
  set C := K * Real.log (q * (T + 2)) ^ 2 * x ^ σ₁ with hC
  have hC0 : 0 ≤ C := by positivity
  have hsqp : ∀ t : ℝ, 0 < Real.sqrt (σ₁ ^ 2 + t ^ 2) := fun t => Real.sqrt_pos.mpr (by positivity)
  have hcont : Continuous fun t : ℝ => C * (1 / Real.sqrt (σ₁ ^ 2 + t ^ 2)) :=
    continuous_const.mul (continuous_const.div (by fun_prop) (fun t => (hsqp t).ne'))
  have hI : ‖∫ t in (-T)..T, psiIntegrand χ x ((σ₁ : ℂ) + t * I)‖ ≤
      ∫ t in (-T)..T, C * (1 / Real.sqrt (σ₁ ^ 2 + t ^ 2)) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    · refine Filter.Eventually.of_forall (fun t ht => ?_)
      have ht' : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have := hF q χ x T hx hT t ht'
      rw [← hσdef] at this
      rw [mul_one_div]; exact this
    · exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul] at hI
  have hJ := ps_integral_inv_sqrt_le (σ := σ₁) (by linarith) hT
  have hpi : 6 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [norm_div, ps_norm_two_pi, div_le_iff₀ (by linarith)]
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  calc ‖∫ t in (-T)..T, psiIntegrand χ x ((σ₁ : ℂ) + t * I)‖ ≤ C * (8 * Real.log T) :=
        hI.trans (mul_le_mul_of_nonneg_left hJ hC0)
    _ ≤ 2 * C * Real.log T * 6 := by nlinarith
    _ ≤ 2 * C * Real.log T * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hpi (by positivity)
    _ = 2 * K * Real.log (q * (T + 2)) ^ 2 * x ^ σ₁ * Real.log T * (2 * Real.pi) := by
        rw [hC]; ring

/-- **The horizontal integrals** (§42.4 Step 4): with `α = 1 + 1/log x`,
`‖(∫_{σ₁}^{α} F(u + iT) du − ∫_{σ₁}^{α} F(u − iT) du)/(2πi)‖ ⩽ K L² x/T`. -/
theorem horiz_integral_bound : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (x T : ℝ), 2 ≤ x → 5 ≤ Real.log x → 2 ≤ T →
      ‖((∫ u in (sigmaOne q χ T)..(1 + 1 / Real.log x), psiIntegrand χ x ((u : ℂ) + T * I))
        - (∫ u in (sigmaOne q χ T)..(1 + 1 / Real.log x), psiIntegrand χ x ((u : ℂ) - T * I)))
          / (2 * Real.pi * I)‖ ≤ K * Real.log (q * (T + 2)) ^ 2 * x / T := by
  obtain ⟨K, hK, hF⟩ := horiz_integrand_bound
  refine ⟨K, hK, fun q _ χ x T hx hlx hT => ?_⟩
  set σ₁ := sigmaOne q χ T with hσdef
  set α := 1 + 1 / Real.log x with hαdef
  obtain ⟨hσ9, hσ1⟩ := sigmaOne_bounds q χ hT
  obtain ⟨hα1, hα6⟩ := ps_alpha_bounds hlx
  have hσα : σ₁ ≤ α := by linarith
  set C := K * Real.log (q * (T + 2)) ^ 2 * x / T with hC
  have hC0 : 0 ≤ C := by have : 0 < T := by linarith
                         positivity
  have hT0 : 0 ≤ T := by linarith
  have htop : ‖∫ u in σ₁..α, psiIntegrand χ x ((u : ℂ) + T * I)‖ ≤ C * |α - σ₁| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Set.uIoc_of_le hσα] at hu
    have := hF q χ x T hx hlx hT ((u : ℂ) + T * I) (by rw [ps_re_add]; exact hu.1.le)
      (by rw [ps_re_add]; exact hu.2) (by rw [ps_im_add, abs_of_nonneg hT0])
    exact this
  have hbot : ‖∫ u in σ₁..α, psiIntegrand χ x ((u : ℂ) - T * I)‖ ≤ C * |α - σ₁| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Set.uIoc_of_le hσα] at hu
    have hre : ((u : ℂ) - T * I).re = u := by simp
    have him : ((u : ℂ) - T * I).im = -T := by simp
    have := hF q χ x T hx hlx hT ((u : ℂ) - T * I) (by rw [hre]; exact hu.1.le)
      (by rw [hre]; exact hu.2) (by rw [him, abs_neg, abs_of_nonneg hT0])
    exact this
  have hlen : |α - σ₁| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hpi : 2 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [norm_div, ps_norm_two_pi_I, div_le_iff₀ (by linarith)]
  calc ‖(∫ u in σ₁..α, psiIntegrand χ x ((u : ℂ) + T * I)) -
        ∫ u in σ₁..α, psiIntegrand χ x ((u : ℂ) - T * I)‖
      ≤ C * |α - σ₁| + C * |α - σ₁| := (norm_sub_le _ _).trans (add_le_add htop hbot)
    _ ≤ C * 2 := by nlinarith
    _ ≤ C * (2 * Real.pi) := mul_le_mul_of_nonneg_left hpi hC0

/-! ### WS3: E3 in general form -/

/-- `x^{β}/β` as a real number: `xsDiv x β = x^β/β` for `x > 0`. -/
theorem xsDiv_ofReal {x : ℝ} (hx : 0 < x) (B : ℝ) :
    xsDiv x (B : ℂ) = ((x ^ B / B : ℝ) : ℂ) := by
  rw [xsDiv, Complex.ofReal_div, Complex.ofReal_cpow hx.le]

/-- `‖x^β/β‖ ⩽ 2 x^σ` for `1/2 ⩽ β ⩽ σ`, `x ⩾ 1`. -/
theorem ps_xsDiv_le {x B σ : ℝ} (hx : 1 ≤ x) (hB : 1 / 2 ≤ B) (hBσ : B ≤ σ) :
    ‖xsDiv x (B : ℂ)‖ ≤ 2 * x ^ σ := by
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  rw [xsDiv_ofReal hx0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : x ^ B ≤ x ^ σ := Real.rpow_le_rpow_of_exponent_le hx hBσ
  rw [div_le_iff₀ hB0]
  have : 0 ≤ x ^ σ := by positivity
  nlinarith

open Classical in
/-- **The exceptional-term mismatch.** The residue crossed is `1_{pole} x^{β₁}/β₁`, the term in the
statement is `ε x^{β₁}/β₁`; they differ only when `β₁ ⩽ σ₁`, where `x^{β₁}/β₁ ⩽ 2x^{σ₁}`
(the two-edge rule). -/
theorem exc_mismatch_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {x T : ℝ} (hx : 1 ≤ x) :
    ‖(exEps q χ - (if poleP q χ T then 1 else 0)) * xsDiv x (exBeta q)‖ ≤
      2 * x ^ sigmaOne q χ T := by
  have h0 : 0 ≤ 2 * x ^ sigmaOne q χ T := by positivity
  by_cases hE : IsExc q χ
  · rw [exEps_of_isExc hE]
    by_cases hp : poleP q χ T
    · simp [hp, h0]
    · have hle : exBeta q ≤ sigmaOne q χ T := by
        by_contra h; exact hp ⟨hE, lt_of_not_ge h⟩
      simp only [hp, ↓reduceIte, sub_zero, one_mul]
      exact ps_xsDiv_le hx (exBeta_ge_half hE) hle
  · have hp : ¬ poleP q χ T := fun hp => hE hp.1
    simp [exEps_of_not_isExc hE, hp, h0]

/-- `x^{σ₁} ⩽ x^{b}` with `b = 1 − c/(3L)`. -/
theorem ps_rpow_sigmaOne_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {x T : ℝ}
    (hx : 1 ≤ x) (hT : 2 ≤ T) :
    x ^ sigmaOne q χ T ≤ x ^ (1 - zfC1 / (3 * Real.log (q * (T + 2)))) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL1 := ps_L_ge_one hq1 hT
  exact Real.rpow_le_rpow_of_exponent_le hx (sigmaOne_props q χ (by linarith)).2.1

/-- The exact decomposition behind E3. -/
theorem ps_assembly_identity (ψ Va Vs H R δ e p φ : ℂ) (hshift : Va = Vs + R + H)
    (hR : R = δ - p * φ) :
    ψ - δ + e * φ = (ψ - Va) + Vs + H + (e - p) * φ := by
  rw [hshift, hR]; ring

open Classical in
/-- **E3, general form** (headline 1). For every `q ⩾ 1`, every character `χ` mod `q`,
`log x ⩾ 5` and `T ⩾ 2`, with `L = log(q(T + 2))` and `b = 1 − c₁/(3L)`,
`|ψ(x, χ) − δ_χ x + ε_χ x^{β₁}/β₁| ⩽ K (x log²x/T + log x + L² x/T + L² x^{b} log T)`.
Here `δ_χ = 1_{χ = 1}`, `ε_χ = 1` exactly when `χ` is the exceptional character mod `q`
(`exData q`), and `β₁ = exBeta q`. Unconditional: no Siegel-type input, and the exceptional zero is
neither assumed absent nor bounded away from 1; `x^{b}` stands in for `x^{σ₁}` (`σ₁ ⩽ b`). -/
theorem psiChi_estimate : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (x T : ℝ), 2 ≤ x → 5 ≤ Real.log x → 2 ≤ T →
      ‖psiChi χ x - (if χ = 1 then (x : ℂ) else 0) + exEps q χ * xsDiv x (exBeta q)‖ ≤
        K * (x * Real.log x ^ 2 / T + Real.log x + Real.log (q * (T + 2)) ^ 2 * x / T +
          Real.log (q * (T + 2)) ^ 2 * x ^ (1 - zfC1 / (3 * Real.log (q * (T + 2)))) *
            Real.log T) := by
  classical
  obtain ⟨K₀, hK₀, hP⟩ := perronPsiChi_LFunction
  obtain ⟨K₁, hK₁, hLft⟩ := left_integral_bound
  obtain ⟨K₂, hK₂, hHor⟩ := horiz_integral_bound
  refine ⟨K₀ + K₁ + K₂ + 4, by linarith, fun q _ χ x T hx2 hlx hT => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL1 := ps_L_ge_one hq1 hT
  set L := Real.log (q * (T + 2)) with hLdef
  set b := 1 - zfC1 / (3 * L) with hbdef
  set σ₁ := sigmaOne q χ T with hσdef
  set α := 1 + 1 / Real.log x with hαdef
  set F := psiIntegrand χ x with hFdef
  set Va := (∫ t in (-T)..T, F ((α : ℂ) + t * I)) / (2 * Real.pi) with hVa
  set Vs := (∫ t in (-T)..T, F ((σ₁ : ℂ) + t * I)) / (2 * Real.pi) with hVs
  set H := ((∫ u in σ₁..α, F ((u : ℂ) + T * I)) - (∫ u in σ₁..α, F ((u : ℂ) - T * I)))
    / (2 * Real.pi * I) with hH
  have hshift : Va = Vs + shiftRes q χ x T + H :=
    rectBoundary_shift F σ₁ α T (shiftRes q χ x T) (shift_rectBoundary q χ hxpos hlx hT)
  have hR : shiftRes q χ x T = (if χ = 1 then (x : ℂ) else 0) -
      (if poleP q χ T then (1 : ℂ) else 0) * xsDiv x (exBeta q) := by
    unfold shiftRes; split_ifs <;> ring
  rw [ps_assembly_identity _ _ _ _ _ _ _ _ _ hshift hR]
  have h1 : ‖psiChi χ x - Va‖ ≤ K₀ * (x * Real.log x ^ 2 / T + Real.log x) := hP q χ x T hx2 hT
  have h2 : ‖Vs‖ ≤ K₁ * L ^ 2 * x ^ σ₁ * Real.log T := hLft q χ x T hx2 hT
  have h3 : ‖H‖ ≤ K₂ * L ^ 2 * x / T := hHor q χ x T hx2 hlx hT
  have h4 := exc_mismatch_le q χ (T := T) hx1
  have hσb : x ^ σ₁ ≤ x ^ b := ps_rpow_sigmaOne_le q χ hx1 hT
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlog2 : 1 / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLL : 1 ≤ L ^ 2 := by nlinarith
  have hxb0 : 0 ≤ x ^ b := by positivity
  have hxσ0 : 0 ≤ x ^ σ₁ := by positivity
  have hA : 0 ≤ x * Real.log x ^ 2 / T + Real.log x := by
    have : 0 ≤ Real.log x := by linarith
    have : 0 < T := by linarith
    positivity
  have hB : 0 ≤ L ^ 2 * x / T := by have : 0 < T := by linarith
                                    positivity
  have hC : 0 ≤ L ^ 2 * x ^ b * Real.log T := by
    have : 0 ≤ Real.log T := by linarith
    positivity
  have h2' : ‖Vs‖ ≤ K₁ * (L ^ 2 * x ^ b * Real.log T) := by
    calc ‖Vs‖ ≤ K₁ * L ^ 2 * x ^ σ₁ * Real.log T := h2
      _ ≤ K₁ * L ^ 2 * x ^ b * Real.log T := by
        have : 0 ≤ Real.log T := by linarith
        gcongr
      _ = K₁ * (L ^ 2 * x ^ b * Real.log T) := by ring
  have h4' : 2 * x ^ σ₁ ≤ 4 * (L ^ 2 * x ^ b * Real.log T) := by
    have : x ^ b ≤ L ^ 2 * x ^ b := le_mul_of_one_le_left hxb0 hLL
    have : (1 / 2) * (L ^ 2 * x ^ b) ≤ L ^ 2 * x ^ b * Real.log T := by
      have := mul_le_mul_of_nonneg_left (hlog2.trans hlogT) (by positivity : 0 ≤ L ^ 2 * x ^ b)
      linarith
    nlinarith
  have h3' : ‖H‖ ≤ K₂ * (L ^ 2 * x / T) := by rw [mul_div_assoc] at h3 ⊢; nlinarith
  calc ‖psiChi χ x - Va + Vs + H + (exEps q χ - (if poleP q χ T then 1 else 0)) *
        xsDiv x (exBeta q)‖
      ≤ ‖psiChi χ x - Va‖ + ‖Vs‖ + ‖H‖ +
          ‖(exEps q χ - (if poleP q χ T then 1 else 0)) * xsDiv x (exBeta q)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ K₀ * (x * Real.log x ^ 2 / T + Real.log x) + K₁ * (L ^ 2 * x ^ b * Real.log T) +
          K₂ * (L ^ 2 * x / T) + 4 * (L ^ 2 * x ^ b * Real.log T) := by linarith
    _ ≤ (K₀ + K₁ + K₂ + 4) * (x * Real.log x ^ 2 / T + Real.log x + L ^ 2 * x / T +
          L ^ 2 * x ^ b * Real.log T) := by nlinarith

/-! ### WS3: E3 at `T = exp(√log x)` -/

/-- `L = log(q(T + 2)) ⩽ 3u` for `q ⩽ e^u`, `T = e^u`, `u ⩾ 2`. -/
theorem ps_L_le_three_u {q : ℕ} (hq : 1 ≤ q) {u : ℝ} (hu : 2 ≤ u) (hqu : (q : ℝ) ≤ Real.exp u) :
    Real.log (q * (Real.exp u + 2)) ≤ 3 * u := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hT : 2 ≤ Real.exp u := by
    have := Real.add_one_le_exp u; linarith
  rw [Real.log_mul hq0.ne' (by positivity)]
  have h1 : Real.log q ≤ u := by
    rw [← Real.log_exp u]; exact Real.log_le_log hq0 hqu
  have h2 : Real.log (Real.exp u + 2) ≤ Real.log (2 * Real.exp u) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp] at h2
  have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  linarith

/-- `x log²x/T = u⁴ x e^{−u}` for `log x = u²`, `T = e^u`. -/
theorem ps_term1 {x u : ℝ} (hlx : Real.log x = u ^ 2) :
    x * Real.log x ^ 2 / Real.exp u = u ^ 4 * (x * Real.exp (-u)) := by
  rw [hlx, Real.exp_neg]; field_simp

/-- `log x ⩽ u⁴ x e^{−u}` for `log x = u²`, `u ⩾ 1`, `x > 0`. -/
theorem ps_term2 {x u : ℝ} (hx : 0 < x) (hu : 1 ≤ u) (hlx : Real.log x = u ^ 2) :
    Real.log x ≤ u ^ 4 * (x * Real.exp (-u)) := by
  have hxe : x = Real.exp (u ^ 2) := by rw [← hlx, Real.exp_log hx]
  have h1 : Real.exp u ≤ x := by rw [hxe]; exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : 1 ≤ x * Real.exp (-u) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u), one_mul]; exact h1
  have h3 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
  rw [hlx]
  have h4 : 0 ≤ u ^ 4 := by positivity
  nlinarith

/-- `x^{1 − c/(3L)} ⩽ x e^{−cu/9}` for `log x = u²`, `0 < L ⩽ 3u`, `c ⩾ 0`. -/
theorem ps_term4 {x u L c : ℝ} (hx : 0 < x) (hu : 0 < u) (hL : 0 < L) (hLu : L ≤ 3 * u)
    (hc : 0 ≤ c) (hlx : Real.log x = u ^ 2) :
    x ^ (1 - c / (3 * L)) ≤ x * Real.exp (-(c * u / 9)) := by
  have hxe : x = Real.exp (u ^ 2) := by rw [← hlx, Real.exp_log hx]
  rw [Real.rpow_def_of_pos hx, hlx, hxe, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : c * u / 9 ≤ u ^ 2 * (c / (3 * L)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have : c * u * (3 * L) ≤ c * u * (9 * u) := by
      apply mul_le_mul_of_nonneg_left (by linarith); positivity
    nlinarith
  nlinarith

/-- `u⁴ e^{−cu/9} ⩽ 24 (72/c)⁴ e^{−cu/18}` for `u ⩾ 0`, `c > 0`. -/
theorem ps_poly_exp {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    u ^ 4 * Real.exp (-(c * u / 9)) ≤ 24 * (72 / c) ^ 4 * Real.exp (-(c / 18 * u)) := by
  have hy : 0 ≤ c * u / 72 := by positivity
  have h1 := Real.pow_div_factorial_le_exp (c * u / 72) hy 4
  have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h1
  have hu4 : u ^ 4 = (72 / c) ^ 4 * (c * u / 72) ^ 4 := by field_simp
  have h2 : u ^ 4 ≤ 24 * (72 / c) ^ 4 * Real.exp (c * u / 72) := by
    rw [hu4]
    have : (c * u / 72) ^ 4 ≤ 24 * Real.exp (c * u / 72) := by
      rw [div_le_iff₀ (by norm_num)] at h1; linarith
    have hp : 0 ≤ (72 / c) ^ 4 := by positivity
    nlinarith
  have h3 : Real.exp (c * u / 72) * Real.exp (-(c * u / 9)) ≤ Real.exp (-(c / 18 * u)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  calc u ^ 4 * Real.exp (-(c * u / 9))
      ≤ 24 * (72 / c) ^ 4 * Real.exp (c * u / 72) * Real.exp (-(c * u / 9)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 24 * (72 / c) ^ 4 * (Real.exp (c * u / 72) * Real.exp (-(c * u / 9))) := by ring
    _ ≤ 24 * (72 / c) ^ 4 * Real.exp (-(c / 18 * u)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The four terms of E3 at `T = e^u`, `log x = u²`, `1 ⩽ L ⩽ 3u`:
together at most `20 u⁴ x e^{−cu/9}`. -/
theorem ps_terms_le {x u L c : ℝ} (hx : 0 < x) (hu : 2 ≤ u) (hL1 : 1 ≤ L) (hLu : L ≤ 3 * u)
    (hc : 0 < c) (hc1 : c ≤ 9) (hlx : Real.log x = u ^ 2) :
    x * Real.log x ^ 2 / Real.exp u + Real.log x + L ^ 2 * x / Real.exp u +
        L ^ 2 * x ^ (1 - c / (3 * L)) * Real.log (Real.exp u) ≤
      20 * (u ^ 4 * (x * Real.exp (-(c * u / 9)))) := by
  have hu0 : 0 < u := by linarith
  have e1 := ps_term1 (x := x) hlx
  have e2 := ps_term2 hx (by linarith) hlx
  have e4 := ps_term4 hx hu0 (by linarith) hLu hc.le hlx
  have hE : Real.exp (-u) ≤ Real.exp (-(c * u / 9)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hX : 0 ≤ x * Real.exp (-u) := by positivity
  have hXc : x * Real.exp (-u) ≤ x * Real.exp (-(c * u / 9)) :=
    mul_le_mul_of_nonneg_left hE hx.le
  have hL2 : L ^ 2 ≤ 9 * u ^ 2 := by nlinarith
  have hu1 : 1 ≤ u := by linarith
  have hu24 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu34 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
  have e3 : L ^ 2 * x / Real.exp u = L ^ 2 * (x * Real.exp (-u)) := by
    rw [Real.exp_neg]; field_simp
  rw [Real.log_exp, e1, e3]
  have hY : 0 ≤ x * Real.exp (-(c * u / 9)) := by positivity
  have t1 : u ^ 4 * (x * Real.exp (-u)) ≤ u ^ 4 * (x * Real.exp (-(c * u / 9))) :=
    mul_le_mul_of_nonneg_left hXc (by positivity)
  have t3 : L ^ 2 * (x * Real.exp (-u)) ≤ 9 * u ^ 4 * (x * Real.exp (-(c * u / 9))) := by
    calc L ^ 2 * (x * Real.exp (-u)) ≤ (9 * u ^ 2) * (x * Real.exp (-(c * u / 9))) :=
          mul_le_mul hL2 hXc hX (by positivity)
      _ ≤ 9 * u ^ 4 * (x * Real.exp (-(c * u / 9))) := by nlinarith
  have t4 : L ^ 2 * x ^ (1 - c / (3 * L)) * u ≤ 9 * u ^ 4 * (x * Real.exp (-(c * u / 9))) := by
    calc L ^ 2 * x ^ (1 - c / (3 * L)) * u ≤ (9 * u ^ 2) * (x * Real.exp (-(c * u / 9))) * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul hL2 e4 (by positivity) (by positivity)) hu0.le
      _ = 9 * u ^ 3 * (x * Real.exp (-(c * u / 9))) := by ring
      _ ≤ 9 * u ^ 4 * (x * Real.exp (-(c * u / 9))) := by nlinarith
  have t2 : Real.log x ≤ u ^ 4 * (x * Real.exp (-(c * u / 9))) := e2.trans t1
  linarith

open Classical in
/-- **E3 at `T = exp(√log x)`** (headline 2). For `x ⩾ 2`, `log x ⩾ 5`, `1 ⩽ q ⩽ exp(√log x)`
and every character `χ` mod `q`,
`|ψ(x, χ) − δ_χ x + ε_χ x^{β₁}/β₁| ⩽ K x exp(−c₃ √log x)` with `c₃ = c₁/18`, `c₁ = zfC1`.
Unconditional, exceptional zero kept: `ε_χ = 1` exactly for the exceptional character mod `q`. -/
theorem psiChi_estimate_sqrt : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ), 2 ≤ x → 5 ≤ Real.log x →
      (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log x)) →
      ‖psiChi χ x - (if χ = 1 then (x : ℂ) else 0) + exEps q χ * xsDiv x (exBeta q)‖ ≤
        K * x * Real.exp (-(zfC1 / 18 * Real.sqrt (Real.log x))) := by
  obtain ⟨K, hK, hE3⟩ := psiChi_estimate
  have hc := zfC1_pos
  have hc9 : zfC1 ≤ 9 := by have := zfC1_le; linarith
  refine ⟨K * (20 * (24 * (72 / zfC1) ^ 4)), by positivity, fun q _ χ x hx2 hlx hq => ?_⟩
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hxpos : 0 < x := by linarith
  set u := Real.sqrt (Real.log x) with hudef
  have hlu : Real.log x = u ^ 2 := by rw [hudef, Real.sq_sqrt (by linarith)]
  have hu : 2 ≤ u := by
    rw [hudef, show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
    exact Real.sqrt_le_sqrt (by linarith)
  have hT : 2 ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
  have hL1 := ps_L_ge_one hq1 hT
  have hLu := ps_L_le_three_u hq1 hu hq
  have h1 := hE3 q χ x (Real.exp u) hx2 hlx hT
  have h2 := ps_terms_le hxpos hu hL1 hLu hc hc9 hlu
  have h3 := ps_poly_exp (u := u) (by linarith) hc
  calc _ ≤ _ := h1
    _ ≤ K * (20 * (u ^ 4 * (x * Real.exp (-(zfC1 * u / 9))))) :=
        mul_le_mul_of_nonneg_left h2 hK.le
    _ = K * 20 * x * (u ^ 4 * Real.exp (-(zfC1 * u / 9))) := by ring
    _ ≤ K * 20 * x * (24 * (72 / zfC1) ^ 4 * Real.exp (-(zfC1 / 18 * u))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = K * (20 * (24 * (72 / zfC1) ^ 4)) * x * Real.exp (-(zfC1 / 18 * u)) := by ring

/-! ### WS4: E4, Theorem 12.4 (in the `x^{β₁}/β₁` form, §45.0) -/

/-- `ε(a) = χ₁(a)` if there is an exceptional character `χ₁` mod `q`, `0` otherwise. -/
noncomputable def exChar (q : ℕ) [NeZero q] (a : ℕ) : ℂ :=
  match exData q with
  | some e => e.χ a
  | none => 0

theorem ps_unit_of_coprime {q a : ℕ} (ha : Nat.Coprime a q) : IsUnit (a : ZMod q) :=
  (ZMod.isUnit_iff_coprime a q).mpr ha

/-- For a real character, `χ(a)·χ(a) = 1` at a reduced class. -/
theorem ps_real_char_mul_self {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1)
    {a : ℕ} (ha : Nat.Coprime a q) : χ a * χ a = 1 := by
  have hu := ps_unit_of_coprime ha
  have h1 := congrArg (fun ψ : DirichletCharacter ℂ q => ψ (a : ZMod q)) h
  simp only [sq, MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply hu] at h1
  exact h1

/-- **`χ₁(a)⁻¹ = χ₁(a)`.** -/
theorem exChar_inv (q : ℕ) [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) :
    (exChar q a)⁻¹ = exChar q a := by
  unfold exChar
  rcases hq : exData q with _ | e
  · simp
  · simp only
    exact inv_eq_of_mul_eq_one_right (ps_real_char_mul_self e.sq_eq_one ha)

/-- `ε(a) ∈ {1, −1, 0}`: the exceptional term is real. -/
theorem exChar_trichotomy (q : ℕ) [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) :
    exChar q a = 1 ∨ exChar q a = -1 ∨ exChar q a = 0 := by
  unfold exChar
  rcases hq : exData q with _ | e
  · simp
  · simp only
    rcases mul_self_eq_one_iff.mp (ps_real_char_mul_self e.sq_eq_one ha) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem ps_isExc_iff_of_some {q : ℕ} [NeZero q] {e : ExceptionalData zfC1 q}
    (he : exData q = some e) (χ : DirichletCharacter ℂ q) : IsExc q χ ↔ e.χ = χ := by
  unfold IsExc
  rw [he]
  constructor
  · rintro ⟨e', he', rfl⟩
    rw [Option.mem_def, Option.some_inj] at he'
    rw [he']
  · intro h; exact ⟨e, rfl, h⟩

open Classical in
theorem ps_sum_delta (q : ℕ) [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) (x : ℝ) :
    ∑ χ : DirichletCharacter ℂ q, (χ a)⁻¹ * (if χ = 1 then (x : ℂ) else 0) = x := by
  have hu := ps_unit_of_coprime ha
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q), ite_eq_left (Finset.mem_univ _)]
  rw [show ((1 : DirichletCharacter ℂ q) a) = 1 from MulChar.one_apply hu, inv_one, one_mul]

theorem ps_sum_eps (q : ℕ) [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) (φ : ℂ) :
    ∑ χ : DirichletCharacter ℂ q, (χ a)⁻¹ * (exEps q χ * φ) = exChar q a * φ := by
  classical
  rcases hq : exData q with _ | e
  · have hn : ∀ χ : DirichletCharacter ℂ q, ¬ IsExc q χ := by
      rintro χ ⟨e, he, -⟩; rw [hq] at he; simp at he
    simp [exEps, hn, exChar, hq]
  · have hE : ∀ χ : DirichletCharacter ℂ q,
        (χ a)⁻¹ * (exEps q χ * φ) = if e.χ = χ then (χ a)⁻¹ * φ else 0 := by
      intro χ
      by_cases h : e.χ = χ
      · rw [exEps_of_isExc ((ps_isExc_iff_of_some hq χ).mpr h), ite_eq_left h, one_mul]
      · rw [exEps_of_not_isExc (fun h' => h ((ps_isExc_iff_of_some hq χ).mp h')), ite_eq_right h,
          zero_mul, mul_zero]
    rw [Finset.sum_congr rfl (fun χ _ => hE χ), Finset.sum_ite_eq Finset.univ e.χ,
      ite_eq_left (Finset.mem_univ _)]
    have hinv := exChar_inv q ha
    unfold exChar at hinv ⊢
    rw [hq] at hinv ⊢
    simp only at hinv ⊢
    rw [hinv]

theorem ps_norm_char_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℕ}
    (ha : Nat.Coprime a q) : ‖(χ a)⁻¹‖ = 1 := by
  have hu := ps_unit_of_coprime ha
  rw [norm_inv, show (a : ZMod q) = ((hu.unit : (ZMod q)ˣ) : ZMod q) from hu.unit_spec.symm,
    DirichletCharacter.unit_norm_eq_one, inv_one]

theorem ps_card_chars (q : ℕ) [NeZero q] :
    ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) = q.totient := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]

open Classical in
/-- The orthogonality step of E4: the error for `ψ(x; q, a)` is the average of the errors for
`ψ(x, χ)` against `χ̄(a)`. -/
theorem ps_e4_identity (q : ℕ) [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) (x : ℝ) (φ : ℂ) :
    (psiAP x q a : ℂ) - x / (q.totient : ℂ) + exChar q a * φ / (q.totient : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, (χ a)⁻¹ *
        (psiChi χ x - (if χ = 1 then (x : ℂ) else 0) + exEps q χ * φ) := by
  classical
  rw [psiAP_orthogonality q a ha x]
  have h1 : ∀ χ : DirichletCharacter ℂ q, (χ a)⁻¹ *
      (psiChi χ x - (if χ = 1 then (x : ℂ) else 0) + exEps q χ * φ) =
        (χ a)⁻¹ * psiChi χ x - (χ a)⁻¹ * (if χ = 1 then (x : ℂ) else 0) +
          (χ a)⁻¹ * (exEps q χ * φ) := fun χ => by ring
  rw [Finset.sum_congr rfl (fun χ _ => h1 χ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ps_sum_delta q ha, ps_sum_eps q ha]
  ring

/-- **E4: Theorem 12.4** (Koukoulopoulos GSM 203, p. 121, in the form §45.0 establishes: the
exceptional term is `ε(a) x^{β₁}/(β₁ φ(q))`, following Davenport ch. 20 (9)). For `x ⩾ 2`,
`log x ⩾ 5`, `1 ⩽ q ⩽ exp(√log x)` and `(a, q) = 1`,
`|ψ(x; q, a) − x/φ(q) + ε(a) x^{β₁}/(β₁ φ(q))| ⩽ K x exp(−c₂ √log x)`, `c₂ = zfC1/18`,
with `ε(a) = χ₁(a)` (a real number, `exChar_trichotomy`) if `exData q` is `some`, else `0`.
Unconditional: no Siegel-type input, and the exceptional zero is neither assumed absent nor
bounded away from `1`. This is not the Siegel–Walfisz theorem; `siegelWalfisz_obligation` stays
open. -/
theorem theorem12_4 : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q →
    ∀ x : ℝ, 2 ≤ x → 5 ≤ Real.log x → (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log x)) →
      ‖(psiAP x q a : ℂ) - x / (q.totient : ℂ) +
          exChar q a * ((x ^ exBeta q / exBeta q : ℝ) : ℂ) / (q.totient : ℂ)‖ ≤
        K * x * Real.exp (-(zfC1 / 18 * Real.sqrt (Real.log x))) := by
  classical
  obtain ⟨K, hK, hE⟩ := psiChi_estimate_sqrt
  refine ⟨K, hK, fun q _ a ha x hx2 hlx hq => ?_⟩
  have hxpos : 0 < x := by linarith
  rw [← xsDiv_ofReal hxpos, ps_e4_identity q ha x]
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  set B := K * x * Real.exp (-(zfC1 / 18 * Real.sqrt (Real.log x))) with hB
  have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), ‖(χ a)⁻¹ *
      (psiChi χ x - (if χ = 1 then (x : ℂ) else 0) + exEps q χ * xsDiv x (exBeta q))‖ ≤ B := by
    intro χ _
    rw [norm_mul, ps_norm_char_inv χ ha, one_mul]
    exact hE q χ x hx2 hlx hq
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, (χ a)⁻¹ *
        (psiChi χ x - (if χ = 1 then (x : ℂ) else 0) + exEps q χ * xsDiv x (exBeta q))‖
      ≤ (q.totient : ℝ)⁻¹ * ((Finset.univ : Finset (DirichletCharacter ℂ q)).card * B) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_sum_le _ _).trans (by
          have := Finset.sum_le_card_nsmul _ _ _ hterm
          simpa [nsmul_eq_mul] using this)
    _ = B := by rw [ps_card_chars]; field_simp

/-- **The inclusion lemma.** `(log x)^A ⩽ exp(√log x)` once `log x ⩾ ((⌈2A⌉₊ + 1)!)²`, so the
range `q ⩽ (log x)^A` of the Siegel–Walfisz theorem lies inside the range of Theorem 12.4. -/
theorem log_pow_le_exp_sqrt_log {A x : ℝ}
    (hx : ((Nat.factorial (⌈2 * A⌉₊ + 1) : ℕ) : ℝ) ^ 2 ≤ Real.log x) :
    Real.log x ^ A ≤ Real.exp (Real.sqrt (Real.log x)) := by
  set n := ⌈2 * A⌉₊ with hn
  set F : ℝ := ((Nat.factorial (n + 1) : ℕ) : ℝ) with hF
  have hF1 : 1 ≤ F := by rw [hF]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlx0 : 0 ≤ Real.log x := le_trans (by positivity) hx
  set u := Real.sqrt (Real.log x) with hu
  have hlu : Real.log x = u ^ 2 := by rw [hu, Real.sq_sqrt hlx0]
  have huF : F ≤ u := by
    rw [hu]; calc F = Real.sqrt (F ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hx
  have hu1 : 1 ≤ u := hF1.trans huF
  have hu0 : 0 ≤ u := by linarith
  have h1 : Real.log x ^ A = u ^ (2 * A) := by
    rw [hlu, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu0]; norm_num
  have h2 : u ^ (2 * A) ≤ u ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (Nat.le_ceil _)
  have h3 := Real.pow_div_factorial_le_exp u hu0 (n + 1)
  rw [div_le_iff₀ (by positivity), ← hF] at h3
  have h4 : u ^ n * F ≤ u ^ n * u := mul_le_mul_of_nonneg_left huF (by positivity)
  have h5 : u ^ n ≤ Real.exp u := by
    have : u ^ n * F ≤ Real.exp u * F := by rw [pow_succ] at h3; linarith
    exact le_of_mul_le_mul_right this (by linarith)
  rw [h1]; exact h2.trans h5

/-- Theorem 12.4 at `q ⩽ (log x)^A`: the inclusion lemma composed with `theorem12_4`. -/
theorem theorem12_4_logPower (A : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q]
    (a : ℕ), Nat.Coprime a q → ∀ x : ℝ, 2 ≤ x → 5 ≤ Real.log x →
      ((Nat.factorial (⌈2 * A⌉₊ + 1) : ℕ) : ℝ) ^ 2 ≤ Real.log x →
      (q : ℝ) ≤ Real.log x ^ A →
      ‖(psiAP x q a : ℂ) - x / (q.totient : ℂ) +
          exChar q a * ((x ^ exBeta q / exBeta q : ℝ) : ℂ) / (q.totient : ℂ)‖ ≤
        K * x * Real.exp (-(zfC1 / 18 * Real.sqrt (Real.log x))) := by
  obtain ⟨K, hK, h⟩ := theorem12_4
  exact ⟨K, hK, fun q _ a ha x hx2 hlx hfx hq =>
    h q a ha x hx2 hlx (hq.trans (log_pow_le_exp_sqrt_log hfx))⟩

end PsiQ2
