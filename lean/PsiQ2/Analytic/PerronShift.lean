import PsiQ2.Analytic.ZeroFreeRegion
import PsiQ2.Analytic.PerronPsiChi
import PsiQ2.Analytic.RectangleResidue
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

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

end PsiQ2
