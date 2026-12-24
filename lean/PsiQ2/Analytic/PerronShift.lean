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

end PsiQ2
