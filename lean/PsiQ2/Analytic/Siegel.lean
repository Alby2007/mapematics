import PsiQ2.Analytic.PerronShift

/-!
# Siegel's theorem by Goldfeld's argument (Brief 89, Stage S)

Koukoulopoulos, GSM 203, Theorems 12.9–12.10 (pp. 125–127), by Goldfeld's argument (p. 126), in
the form derived in §46.0 of `docs/sg_character_large_sieve.md`: the weight `(1 − u)₊⁵`, the
shift to `Re s = −1/2`, no Theorem 12.8 and no Pólya–Vinogradov.

* WS1 (positivity): `goldF χ χ₁ = 1 ∗ χ ∗ χ₁ ∗ χχ₁` is multiplicative, `goldF χ χ₁ 1 = 1`,
  `0 ≤ goldF χ χ₁ n` for real `χ`, `χ₁` (`goldF_nonneg`), and its L-series is
  `ζ(s) L(s, χ) L(s, χ₁) L(s, χχ₁)` on `Re s > 1` (`LSeries_goldF`), with `χχ₁` the product of
  the lifts to modulus `q q₁` (`liftMul`).

**The constant of Siegel's theorem is ineffective** (it depends on a hypothetical exceptional
character, about which nothing is known). Everything in this file is unconditional.
-/

open Complex ArithmeticFunction DirichletCharacter Finset
open scoped ComplexOrder LSeries.notation ArithmeticFunction.zeta

namespace PsiQ2

/-! ### WS1: the arithmetic function `f = 1 ∗ χ ∗ χ₁ ∗ χχ₁` -/

/-- A Dirichlet character as an arithmetic function (value `0` at `0`). -/
noncomputable def charAF {q : ℕ} (χ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n => χ n)

theorem charAF_apply {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n ≠ 0) :
    charAF χ n = χ n := by
  simp [charAF, toArithmeticFunction, hn]

theorem charAF_isMultiplicative {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (charAF χ).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [charAF_apply χ one_ne_zero]; simp, fun {m n} hm hn _ => ?_⟩
  rw [charAF_apply χ (mul_ne_zero hm hn), charAF_apply χ hm, charAF_apply χ hn, Nat.cast_mul,
    map_mul]

/-- **Goldfeld's function** `f = 1 ∗ χ ∗ χ₁ ∗ χχ₁`, with `χχ₁` the pointwise product. -/
noncomputable def goldF {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    ArithmeticFunction ℂ :=
  (ζ : ArithmeticFunction ℂ) * charAF χ * charAF χ₁ * (charAF χ).pmul (charAF χ₁)

theorem goldF_isMultiplicative {q q₁ : ℕ} (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) : (goldF χ χ₁).IsMultiplicative :=
  ((isMultiplicative_zeta.natCast.mul (charAF_isMultiplicative χ)).mul
    (charAF_isMultiplicative χ₁)).mul
    ((charAF_isMultiplicative χ).pmul (charAF_isMultiplicative χ₁))

/-- **`f(1) = 1`.** -/
theorem goldF_one {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    goldF χ χ₁ 1 = 1 := (goldF_isMultiplicative χ χ₁).map_one

/-- `c ∗ (d · c) = c · (1 ∗ d)` for `c = charAF χ₁`. -/
theorem charAF_mul_pmul {q₁ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (d : ArithmeticFunction ℂ) :
    charAF χ₁ * d.pmul (charAF χ₁) = (charAF χ₁).pmul ((ζ : ArithmeticFunction ℂ) * d) := by
  ext n
  rw [pmul_apply, coe_zeta_mul_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => charAF χ₁ a * (d.pmul (charAF χ₁)) b),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hi).2
  have hi0 : i ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hi)
  have hid : i ∣ n := Nat.dvd_of_mem_divisors hi
  have hni : n / i ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hid)
    (Nat.pos_of_ne_zero hi0)).ne'
  rw [pmul_apply, charAF_apply χ₁ hni, charAF_apply χ₁ hi0, charAF_apply χ₁ hn]
  have hc : χ₁ ((n / i : ℕ) : ZMod q₁) * χ₁ (i : ZMod q₁) = χ₁ (n : ZMod q₁) := by
    rw [← map_mul, ← Nat.cast_mul, Nat.div_mul_cancel hid]
  rw [← hc]; ring

/-- **The first decomposition** `f = (1 ∗ χ) ∗ χ₁·(1 ∗ χ)`. -/
theorem goldF_eq_left {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    goldF χ χ₁ = ((ζ : ArithmeticFunction ℂ) * charAF χ) *
      (charAF χ₁).pmul ((ζ : ArithmeticFunction ℂ) * charAF χ) := by
  rw [← charAF_mul_pmul, goldF]; ring

/-- **The second decomposition** `f = (1 ∗ χ₁) ∗ χ·(1 ∗ χ₁)`. -/
theorem goldF_eq_right {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    goldF χ χ₁ = ((ζ : ArithmeticFunction ℂ) * charAF χ₁) *
      (charAF χ).pmul ((ζ : ArithmeticFunction ℂ) * charAF χ₁) := by
  rw [← charAF_mul_pmul, goldF, pmul_comm]; ring

/-- `(1 ∗ χ)(p^i) = Σ_{j ⩽ i} χ(p)^j`. -/
theorem zeta_mul_charAF_prime_pow {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (i : ℕ) : ((ζ : ArithmeticFunction ℂ) * charAF χ) (p ^ i) =
      ∑ j ∈ range (i + 1), χ (p : ZMod q) ^ j := by
  rw [coe_zeta_mul_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [charAF_apply χ (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, map_pow]

/-- `(g ∗ (c · g))(p^m) = Σ_{k ⩽ m} g(p^k) c(p)^{m−k} g(p^{m−k})` for `c = charAF χ₁`. -/
theorem mul_pmul_prime_pow {q₁ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (g : ArithmeticFunction ℂ)
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (g * (charAF χ₁).pmul g) (p ^ m) =
      ∑ k ∈ range (m + 1), g (p ^ k) * (χ₁ (p : ZMod q₁) ^ (m - k) * g (p ^ (m - k))) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => g a * ((charAF χ₁).pmul g) b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Function.Embedding.coeFn_mk]
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.pow_div hkm hp.pos, pmul_apply, charAF_apply χ₁ (pow_ne_zero _ hp.ne_zero),
    Nat.cast_pow, map_pow χ₁]

/-- The values of a real character: `0`, `1` or `−1`. -/
theorem real_char_val {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1) (a : ZMod q) :
    χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases hu : IsUnit a
  · have h1 := congrArg (fun ψ : DirichletCharacter ℂ q => ψ a) h
    simp only [sq, MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply hu] at h1
    rcases mul_self_eq_one_iff.mp h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  · exact Or.inl (MulChar.map_nonunit χ hu)

/-- The real partial geometric sums `G(a, i) = Σ_{j ⩽ i} a^j`. -/
noncomputable def geomR (a : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), a ^ j

theorem geomR_neg_one (i : ℕ) : geomR (-1) i = if Even i then 1 else 0 := by
  induction i with
  | zero => simp [geomR]
  | succ i ih =>
    rw [geomR, Finset.sum_range_succ, ← geomR, ih]
    rcases Nat.even_or_odd i with he | ho
    · have ho' : _root_.Odd (i + 1) := Even.add_one he
      have hn : ¬ _root_.Even (i + 1) := Nat.not_even_iff_odd.mpr ho'
      simp only [he, hn, ↓reduceIte, Odd.neg_one_pow ho']
      norm_num
    · have he' : _root_.Even (i + 1) := Odd.add_one ho
      have hn : ¬ _root_.Even i := Nat.not_even_iff_odd.mpr ho
      simp only [he', hn, ↓reduceIte, Even.neg_one_pow he']
      norm_num

theorem geomR_nonneg {a : ℝ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (i : ℕ) : 0 ≤ geomR a i := by
  rcases ha with rfl | rfl | rfl
  · unfold geomR
    exact Finset.sum_nonneg fun j _ => pow_nonneg le_rfl j
  · unfold geomR
    exact Finset.sum_nonneg fun j _ => by rw [one_pow]; exact zero_le_one
  · rw [geomR_neg_one]; split_ifs <;> norm_num

/-- **The local positivity.** `Σ_{k ⩽ m} G(a, k) b^{m−k} G(a, m−k) ⩾ 0` when `b ⩾ 0` or
`a = −1`. -/
theorem local_sum_nonneg {a b : ℝ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (hcase : 0 ≤ b ∨ a = -1)
    (m : ℕ) : 0 ≤ ∑ k ∈ range (m + 1), geomR a k * (b ^ (m - k) * geomR a (m - k)) := by
  refine Finset.sum_nonneg fun k _ => ?_
  have h1 := geomR_nonneg ha k
  rcases hcase with hb | rfl
  · exact mul_nonneg h1 (mul_nonneg (pow_nonneg hb _) (geomR_nonneg ha _))
  · rw [geomR_neg_one (m - k)]
    split_ifs with he
    · rw [mul_one]; exact mul_nonneg h1 (he.pow_nonneg b)
    · simp

/-- A complex value of a real character is the cast of a real one in `{0, 1, −1}`. -/
theorem real_char_val_real {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1) (a : ZMod q) :
    ∃ r : ℝ, (r = 0 ∨ r = 1 ∨ r = -1) ∧ χ a = r := by
  rcases real_char_val h a with h0 | h1 | h2
  · exact ⟨0, Or.inl rfl, by simp [h0]⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by simp [h1]⟩
  · exact ⟨-1, Or.inr (Or.inr rfl), by simp [h2]⟩

/-- `(1 ∗ χ)(p^i) = G(χ(p), i)` as a real number. -/
theorem zeta_mul_charAF_eq_geomR {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    {r : ℝ} (hr : χ (p : ZMod q) = r) (i : ℕ) :
    ((ζ : ArithmeticFunction ℂ) * charAF χ) (p ^ i) = (geomR r i : ℂ) := by
  rw [zeta_mul_charAF_prime_pow χ hp, hr, geomR]; push_cast; rfl

/-- The local value of a decomposition `g ∗ (c · g)` at `p^m`, as a real number. -/
theorem local_value_eq {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁)
    {p : ℕ} (hp : p.Prime) {r r₁ : ℝ} (hr : χ (p : ZMod q) = r) (hr₁ : χ₁ (p : ZMod q₁) = r₁)
    (m : ℕ) :
    (((ζ : ArithmeticFunction ℂ) * charAF χ) *
        (charAF χ₁).pmul ((ζ : ArithmeticFunction ℂ) * charAF χ)) (p ^ m) =
      ((∑ k ∈ range (m + 1), geomR r k * (r₁ ^ (m - k) * geomR r (m - k)) : ℝ) : ℂ) := by
  rw [mul_pmul_prime_pow χ₁ _ hp m]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zeta_mul_charAF_eq_geomR χ hp hr, zeta_mul_charAF_eq_geomR χ hp hr, hr₁]

/-- **Positivity at prime powers.** -/
theorem goldF_prime_pow_nonneg {q q₁ : ℕ} {χ : DirichletCharacter ℂ q}
    {χ₁ : DirichletCharacter ℂ q₁} (h : χ ^ 2 = 1) (h₁ : χ₁ ^ 2 = 1) {p : ℕ} (hp : p.Prime)
    (m : ℕ) : 0 ≤ goldF χ χ₁ (p ^ m) := by
  obtain ⟨r, hr3, hr⟩ := real_char_val_real h (p : ZMod q)
  obtain ⟨r₁, hr₁3, hr₁⟩ := real_char_val_real h₁ (p : ZMod q₁)
  by_cases hcase : 0 ≤ r₁ ∨ r = -1
  · rw [goldF_eq_left, local_value_eq χ χ₁ hp hr hr₁]
    exact Complex.zero_le_real.mpr (local_sum_nonneg hr3 hcase m)
  · simp only [not_or, not_le] at hcase
    have hr0 : 0 ≤ r := by
      rcases hr3 with h0 | h1 | h2
      · rw [h0]
      · rw [h1]; norm_num
      · exact absurd h2 hcase.2
    rw [goldF_eq_right, local_value_eq χ₁ χ hp hr₁ hr]
    exact Complex.zero_le_real.mpr (local_sum_nonneg hr₁3 (Or.inl hr0) m)

/-- **WS1: positivity.** For real characters `χ`, `χ₁` (of any moduli), `f(n) ⩾ 0` for every
`n` (in the order of `ℂ`: `f(n)` is a non-negative real number). Unconditional. -/
theorem goldF_nonneg {q q₁ : ℕ} {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁}
    (h : χ ^ 2 = 1) (h₁ : χ₁ ^ 2 = 1) (n : ℕ) : 0 ≤ goldF χ χ₁ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero]
  rw [IsMultiplicative.multiplicative_factorization _ (goldF_isMultiplicative χ χ₁) hn, Finsupp.prod]
  exact Finset.prod_nonneg fun p hp =>
    goldF_prime_pow_nonneg h h₁ (Nat.prime_of_mem_primeFactors (by
      rwa [Nat.support_factorization] at hp)) _

/-- `f(n)` is real and non-negative, without the complex order. -/
theorem goldF_re_nonneg {q q₁ : ℕ} {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁}
    (h : χ ^ 2 = 1) (h₁ : χ₁ ^ 2 = 1) (n : ℕ) :
    0 ≤ (goldF χ χ₁ n).re ∧ (goldF χ χ₁ n).im = 0 := by
  have := goldF_nonneg h h₁ n
  rw [Complex.nonneg_iff] at this
  exact ⟨this.1, this.2.symm⟩

/-! ### WS1: the Dirichlet series -/

/-- The character `χχ₁` mod `q q₁`: the product of the lifts. -/
noncomputable def liftMul {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    DirichletCharacter ℂ (q * q₁) :=
  changeLevel (dvd_mul_right q q₁) χ * changeLevel (dvd_mul_left q₁ q) χ₁

theorem changeLevel_apply_nat {n m : ℕ} {χ : DirichletCharacter ℂ n} (hm : n ∣ m) (k : ℕ)
    (hk : Nat.Coprime k m) : changeLevel hm χ (k : ZMod m) = χ (k : ZMod n) := by
  have := changeLevel_eq_cast_of_dvd χ hm (ZMod.unitOfCoprime k hk)
  rwa [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hm] at this

/-- `(χχ₁)(n) = χ(n) χ₁(n)` for every natural `n`. -/
theorem liftMul_apply {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁)
    (n : ℕ) : liftMul χ χ₁ (n : ZMod (q * q₁)) = χ (n : ZMod q) * χ₁ (n : ZMod q₁) := by
  rw [liftMul, MulChar.coeToFun_mul, Pi.mul_apply]
  by_cases hc : Nat.Coprime n (q * q₁)
  · rw [changeLevel_apply_nat _ n hc, changeLevel_apply_nat _ n hc]
  · have hnu : ¬ IsUnit (n : ZMod (q * q₁)) := fun h => hc ((ZMod.isUnit_iff_coprime n _).mp h)
    rw [MulChar.map_nonunit _ hnu, zero_mul]
    rw [Nat.coprime_mul_iff_right] at hc
    by_cases h1 : Nat.Coprime n q
    · have h2 : ¬ Nat.Coprime n q₁ := fun h2 => hc ⟨h1, h2⟩
      rw [MulChar.map_nonunit χ₁ (fun h => h2 ((ZMod.isUnit_iff_coprime n _).mp h)), mul_zero]
    · rw [MulChar.map_nonunit χ (fun h => h1 ((ZMod.isUnit_iff_coprime n _).mp h)), zero_mul]

theorem LSeriesSummable_charAF {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(charAF χ) s :=
  (LSeriesSummable_congr s fun {_} hn => charAF_apply χ hn).mpr
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)

theorem LSeries_charAF {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(charAF χ) s = LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs]
  exact LSeries_congr (fun {_} hn => charAF_apply χ hn) s

theorem pmul_charAF_eq {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) : (charAF χ).pmul (charAF χ₁) = charAF (liftMul χ χ₁) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [pmul_apply, charAF_apply _ hn, charAF_apply _ hn, charAF_apply _ hn, liftMul_apply]

theorem LSeries_zetaAF {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(ζ : ArithmeticFunction ℂ) s = riemannZeta s := by
  rw [← LSeries_zeta_eq_riemannZeta hs]
  congr 1

theorem LSeriesSummable_zetaAF {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(ζ : ArithmeticFunction ℂ) s := by
  have : ↗(ζ : ArithmeticFunction ℂ) = ↗ζ := by ext n; simp [natCoe_apply]
  rw [this]; exact LSeriesSummable_zeta_iff.mpr hs

/-- **WS1: the Dirichlet series.** For `Re s > 1`,
`Σ f(n) n^{−s} = ζ(s) L(s, χ) L(s, χ₁) L(s, χχ₁)`, with `χχ₁ = liftMul χ χ₁` mod `q q₁`. -/
theorem LSeries_goldF {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(goldF χ χ₁) s =
      riemannZeta s * LFunction χ s * LFunction χ₁ s * LFunction (liftMul χ χ₁) s := by
  have h0 := LSeriesSummable_zetaAF hs
  have h1 := LSeriesSummable_charAF χ hs
  have h2 := LSeriesSummable_charAF χ₁ hs
  have h3 := LSeriesSummable_charAF (liftMul χ χ₁) hs
  rw [goldF, pmul_charAF_eq, LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul h0 h1) h2) h3,
    LSeries_mul' (LSeriesSummable_mul h0 h1) h2, LSeries_mul' h0 h1, LSeries_zetaAF hs,
    LSeries_charAF χ hs, LSeries_charAF χ₁ hs, LSeries_charAF _ hs]

/-- `f` has a summable L-series on `Re s > 1`. -/
theorem LSeriesSummable_goldF {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(goldF χ χ₁) s := by
  rw [goldF, pmul_charAF_eq]
  exact LSeriesSummable_mul (LSeriesSummable_mul (LSeriesSummable_mul (LSeriesSummable_zetaAF hs)
    (LSeriesSummable_charAF χ hs)) (LSeriesSummable_charAF χ₁ hs))
    (LSeriesSummable_charAF _ hs)

end PsiQ2
