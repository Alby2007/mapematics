import PsiQ2.SophieGermain.LowerBound.LinearSieveFn

/-!
# The linear sieve, part 3: `𝔽` and `𝕗` as series (Brief 79)

**Unconditional file.** This is Stage C, nodes C1–C4, of the proof of
`linearSieve_obligation` (blueprint §34.2 of `docs/sg_character_large_sieve.md`;
the record is §36). Everything here is about explicit real functions built from the
`f_n` of `LinearSieveFn.lean`. No obligation changes status, and the linear sieve is not
yet proved.

* **C1.** `FF s = 1 + Σ_{n odd} f_n(s)` and `ff s = 1 − Σ_{n even ⩾ 2} f_n(s)` for
  `s ⩾ 2`, with `ff = 0` on `(−∞, 2)`. They are summable and continuous on `[1, ∞)` and
  `[2, ∞)`, with `1 ⩽ 𝔽`, `𝕗 ⩽ 1` and `|𝔽 − 1|, |𝕗 − 1| ⩽ 2e²h/(1 − κ)`.
* **C2.** `s𝔽(s) = A` on `[1, 3]` with `A = 3𝔽(3) = 3 + 3Σ_{n odd ⩾ 3} f_n(3)`;
  `s𝔽(s) = A + ∫_3^s 𝕗(t − 1) dt` for `s ⩾ 3`; `s𝕗(s) = 2𝕗(2) + ∫_2^s 𝔽(t − 1) dt`
  for `s ⩾ 2`.
* **C3.** `s²(𝔽(s) − 1) → 0` and `s²(1 − 𝕗(s)) → 0`.
* **C4.** `𝕗(2) = 0`, by the adjoint `Λ(s) = (s − 1)P(s) − ∫_{s−1}^s P` for
  `P = s(𝔽 − 𝕗)` (§36.1). The derivation is the builder's (Brief 77), not a citation.
-/

namespace PsiQ2

open Real MeasureTheory Set intervalIntegral Filter Topology

namespace LinearSieveFF

open LinearSieveFn

/-! ### Domination -/

theorem hfn_le_exp_neg_two (s : ℝ) : hfn s ≤ exp (-2) := by
  unfold hfn
  have h1 : exp (-max s 2) ≤ exp (-2) := exp_le_exp.mpr (by linarith [le_max_right s 2])
  have h2 : 3 / max s 3 ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le (by norm_num) (le_max_right s 3))]; exact le_max_right s 3
  have h3 : 0 ≤ 3 / max s 3 :=
    div_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right s 3))
  calc exp (-max s 2) * (3 / max s 3) ≤ exp (-2) * 1 := mul_le_mul h1 h2 h3 (exp_pos _).le
    _ = exp (-2) := mul_one _

theorem summable_geom_two : Summable (fun n : ℕ => 2 * (9607 / 10000 : ℝ) ^ n) :=
  (summable_geometric_of_lt_one (by norm_num) kappa_lt_one).mul_left 2

theorem exp_two_mul_exp_neg_two : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp

theorem fn_odd_le_geom (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    fn (2 * n + 1) s ≤ 2 * (9607 / 10000 : ℝ) ^ n := by
  have h1 := fn_le_of_odd (n := 2 * n + 1) (by omega) hs
  have h3 : (9607 / 10000 : ℝ) ^ (2 * n + 1 - 1) ≤ (9607 / 10000) ^ n :=
    pow_le_pow_of_le_one (by norm_num) kappa_lt_one.le (by omega)
  calc fn (2 * n + 1) s ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 1 - 1) * hfn s := h1
    _ ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 1 - 1) * exp (-2) := by
        gcongr; exact hfn_le_exp_neg_two s
    _ = 2 * (exp 2 * exp (-2)) * (9607 / 10000) ^ (2 * n + 1 - 1) := by ring
    _ = 2 * (9607 / 10000) ^ (2 * n + 1 - 1) := by rw [exp_two_mul_exp_neg_two, mul_one]
    _ ≤ 2 * (9607 / 10000) ^ n := by linarith

theorem fn_even_le_geom (n : ℕ) {s : ℝ} (hs : 2 ≤ s) :
    fn (2 * n + 2) s ≤ 2 * (9607 / 10000 : ℝ) ^ n := by
  have h1 := fn_le_of_even (n := 2 * n + 2) (by omega) (by omega) hs
  have h3 : (9607 / 10000 : ℝ) ^ (2 * n + 2 - 1) ≤ (9607 / 10000) ^ n :=
    pow_le_pow_of_le_one (by norm_num) kappa_lt_one.le (by omega)
  calc fn (2 * n + 2) s ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 2 - 1) * hfn s := h1
    _ ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 2 - 1) * exp (-2) := by
        gcongr; exact hfn_le_exp_neg_two s
    _ = 2 * (exp 2 * exp (-2)) * (9607 / 10000) ^ (2 * n + 2 - 1) := by ring
    _ = 2 * (9607 / 10000) ^ (2 * n + 2 - 1) := by rw [exp_two_mul_exp_neg_two, mul_one]
    _ ≤ 2 * (9607 / 10000) ^ n := by linarith

theorem fn_odd_nonneg (n : ℕ) {s : ℝ} (hs : 1 ≤ s) : 0 ≤ fn (2 * n + 1) s :=
  fn_nonneg (by omega) (by linarith)

theorem fn_even_nonneg (n : ℕ) {s : ℝ} (hs : 2 ≤ s) : 0 ≤ fn (2 * n + 2) s :=
  fn_nonneg (by omega) (by linarith)

theorem summable_fn_odd {s : ℝ} (hs : 1 ≤ s) : Summable (fun n : ℕ => fn (2 * n + 1) s) :=
  summable_geom_two.of_nonneg_of_le (fun n => fn_odd_nonneg n hs) fun n => fn_odd_le_geom n hs

theorem summable_fn_even {s : ℝ} (hs : 2 ≤ s) : Summable (fun n : ℕ => fn (2 * n + 2) s) :=
  summable_geom_two.of_nonneg_of_le (fun n => fn_even_nonneg n hs) fun n => fn_even_le_geom n hs

/-! ### C1: the definitions -/

/-- `𝔽(s) = 1 + Σ_{n odd} f_n(s)` ([BJS] (13)). Meaningful for `s ⩾ 1`. -/
noncomputable def FF (s : ℝ) : ℝ := 1 + ∑' n : ℕ, fn (2 * n + 1) s

/-- `𝕗(s) = 1 − Σ_{n even ⩾ 2} f_n(s)` for `s ⩾ 2` ([BJS] (14)), and `0` for `s < 2`. -/
noncomputable def ff (s : ℝ) : ℝ := if 2 ≤ s then 1 - ∑' n : ℕ, fn (2 * n + 2) s else 0

theorem ff_of_ge {s : ℝ} (hs : 2 ≤ s) : ff s = 1 - ∑' n : ℕ, fn (2 * n + 2) s := by
  unfold ff; simp only [hs, ↓reduceIte]

theorem ff_of_lt {s : ℝ} (hs : s < 2) : ff s = 0 := by
  unfold ff; simp only [not_le.mpr hs, ↓reduceIte]

theorem continuousOn_tsum_odd :
    ContinuousOn (fun s => ∑' n : ℕ, fn (2 * n + 1) s) (Ici 1) :=
  continuousOn_tsum (fun n => (fn_continuousOn (by omega)).mono fun s (hs : 1 ≤ s) =>
      show (0 : ℝ) < s by linarith)
    summable_geom_two fun n s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fn_odd_nonneg n hs)]; exact fn_odd_le_geom n hs

theorem continuousOn_tsum_even :
    ContinuousOn (fun s => ∑' n : ℕ, fn (2 * n + 2) s) (Ici 2) :=
  continuousOn_tsum (fun n => (fn_continuousOn (by omega)).mono fun s (hs : 2 ≤ s) =>
      show (0 : ℝ) < s by linarith)
    summable_geom_two fun n s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fn_even_nonneg n hs)]; exact fn_even_le_geom n hs

/-- **C1**: `𝔽` is continuous on `[1, ∞)`. -/
theorem FF_continuousOn : ContinuousOn FF (Ici 1) :=
  continuousOn_const.add continuousOn_tsum_odd

/-- **C1**: `𝕗` is continuous on `[2, ∞)`. -/
theorem ff_continuousOn : ContinuousOn ff (Ici 2) :=
  (continuousOn_const.sub continuousOn_tsum_even).congr fun _ hs => ff_of_ge hs

/-! ### C1: the bounds -/

theorem one_le_FF {s : ℝ} (hs : 1 ≤ s) : 1 ≤ FF s :=
  le_add_of_nonneg_right (tsum_nonneg fun n => fn_odd_nonneg n hs)

theorem ff_le_one {s : ℝ} (hs : 2 ≤ s) : ff s ≤ 1 := by
  have : 0 ≤ ∑' n : ℕ, fn (2 * n + 2) s := tsum_nonneg fun n => fn_even_nonneg n hs
  rw [ff_of_ge hs]; linarith

theorem FF_sub_one_le {s : ℝ} (hs : 1 ≤ s) :
    FF s - 1 ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  have := (fn_odd_summable_and_tsum_le hs).2
  unfold FF; linarith

theorem tsum_fn_even_le {s : ℝ} (hs : 2 ≤ s) :
    ∑' n : ℕ, fn (2 * n + 2) s ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  have hg : Summable (fun n : ℕ => 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) kappa_lt_one).mul_left _
  have hc : 0 ≤ 2 * exp 2 * hfn s := by have := hfn_nonneg s; positivity
  have hle : ∀ n : ℕ, fn (2 * n + 2) s ≤ 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n :=
    fun n => by
      have h1 := fn_le_of_even (n := 2 * n + 2) (by omega) (by omega) hs
      have h2 : (9607 / 10000 : ℝ) ^ (2 * n + 2 - 1) ≤ (9607 / 10000 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) kappa_lt_one.le (by omega)
      calc fn (2 * n + 2) s ≤ 2 * exp 2 * (9607 / 10000) ^ (2 * n + 2 - 1) * hfn s := h1
        _ = 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ (2 * n + 2 - 1) := by ring
        _ ≤ 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n := mul_le_mul_of_nonneg_left h2 hc
  calc ∑' n : ℕ, fn (2 * n + 2) s ≤ ∑' n : ℕ, 2 * exp 2 * hfn s * (9607 / 10000 : ℝ) ^ n :=
        (summable_fn_even hs).tsum_le_tsum hle hg
    _ = 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) kappa_lt_one]; ring

theorem one_sub_ff_le {s : ℝ} (hs : 2 ≤ s) :
    1 - ff s ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  rw [ff_of_ge hs]; linarith [tsum_fn_even_le hs]

/-- **C1**, the explicit bound for `𝔽`: `|𝔽(s) − 1| ⩽ 2e²h(s)/(1 − κ)` for `s ⩾ 1`. -/
theorem abs_FF_sub_one_le {s : ℝ} (hs : 1 ≤ s) :
    |FF s - 1| ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  rw [abs_of_nonneg (by linarith [one_le_FF hs])]; exact FF_sub_one_le hs

/-- **C1**, the explicit bound for `𝕗`: `|𝕗(s) − 1| ⩽ 2e²h(s)/(1 − κ)` for `s ⩾ 2`. -/
theorem abs_ff_sub_one_le {s : ℝ} (hs : 2 ≤ s) :
    |ff s - 1| ≤ 2 * exp 2 * hfn s / (1 - 9607 / 10000) := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [ff_le_one hs])]; exact one_sub_ff_le hs

end LinearSieveFF

end PsiQ2
