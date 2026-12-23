import PsiQ2.SophieGermain.LowerBound.SmallConductor

/-!
# Corollary 13.4 from Theorem 13.2 and Siegel–Walfisz (Brief 67)

Koukoulopoulos (GSM 203) proves Corollary 13.4, Möbius sums in arithmetic
progressions with a coprimality condition (book page 135), from Theorem 13.2,
a mean-value theorem for multiplicative functions (book page 134), and
Theorem 12.1, the Siegel–Walfisz theorem (book page 118). This module
formalises that proof:

- `theorem13_2_obligation` registers Theorem 13.2, in the case `κ ∈ {0, −1}`,
  `k = 1` that the proof uses, as a named obligation, implied by the printed
  statement;
- `primeInputForThm13_2` is the exact prime-sum input that the proof feeds
  into the hypothesis (13.1). It is a named `Prop`, not an obligation: it is
  proved from `siegelWalfisz_obligation`;
- `corollary13_4_of_theorem13_2_and_primeInput` is the Möbius side: the
  reduction through `d = (a, q)`, the character expansion (13.13) and the
  application of Theorem 13.2;
- `primeInputForThm13_2_of_siegelWalfisz` is the prime side: partial
  summation from `π(x; q, a)` to `θ(x; q, a)`, orthogonality, and the primes
  dividing `dm`;
- `corollary13_4_of_theorem13_2` and
  `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz` are the final
  endpoints.

The source extraction is `docs/sg_character_large_sieve.md` §23.1.

**Honesty frame.**
- Everything is **conditional**, now on two named inputs the project has not
  proved: `theorem13_2_obligation` and `siegelWalfisz_obligation`.
  Siegel–Walfisz rests on Siegel's theorem, so no constant is effective, and
  nothing here asserts an effective constant.
- "Siegel–Walfisz is the only prime input" is a statement about the
  hypotheses. It is not a claim that Theorem 13.2 is elementary or free of
  analytic input: the book's proof of Theorem 13.2 uses Perron inversion and
  the non-vanishing of `ζ` on the line `Re s = 1`.
- `corollary13_4_obligation` and `smallConductorInput_obligation` are
  **reduced, not discharged**. They stay registered and frozen.
- This is not the Sophie Germain conjecture and not evidence for it. It
  discharges none of `wellFactorableBV_obligation`, `typeI_obligation` or the
  Chen-chain input.
- Formalising a proof printed in a textbook is not new mathematics.
-/

namespace PsiQ2

open Finset

noncomputable section

namespace MoebiusProgressions

section Obligation

/-- **OBLIGATION: Theorem 13.2 at `κ ∈ {0, −1}`, `k = 1`** — Koukoulopoulos,
*The Distribution of Prime Numbers*, GSM 203, Theorem 13.2, book page 134
(PDF index 144); its setting (13.1), (13.2) on pages 130–131 and the
coefficients (13.7) on page 133.

*What it is.* A mean-value theorem for multiplicative functions: if the prime
values of a multiplicative `f` have mean `κ`, in the sense (13.1), and
`|f| ⩽ τ_k` (13.2), then the partial sums of `f` are governed by
`(log x)^{κ−1}` and lower-order terms.

*The printed statement.* "Fix ε > 0 and J ∈ ℕ. If f, c_j and c̃_j are as
above, then
`Σ_{n⩽x} f(n) = x Σ_{j=0}^{J−1} c̃_j (log x)^{κ−j−1}/Γ(κ−j)
  + O(x(log Q)^{2k+J−1}/(log x)^{J+1−Re(κ)})` (13.11)
for x ⩾ e^{(log Q)^{1+ε}}. The implied constants depend at most on k, J, ε and
the implied constant in (13.1) for A large enough in terms of k, J and ε."
"As above": `f` is multiplicative; for some `κ ∈ ℂ` and `Q ⩾ 2`,
`Σ_{p⩽x} f(p) log p = κx + O_A(x/(log x)^A)` for every real `x ⩾ Q` and every
fixed `A > 0` (13.1); and `|f| ⩽ τ_k` for a fixed `k ∈ ℕ` (13.2).

*The specialisation, and why the printed statement implies it.*
- **Fixed parameters.** `κ ∈ {0, −1}` and `k = 1`, the values Corollary 13.4's
  proof uses. With `k = 1`, (13.2) reads `|f(n)| ⩽ τ_1(n) = 1`; it is stated
  as `‖f n‖ ≤ 1` for all `n`, which is the same, since `f 0 = 0` for an
  arithmetic function. `ε > 0` and `J ⩾ 1` stay free.
- **The main terms vanish.** Each main term of (13.11) is
  `x c̃_j (log x)^{κ−j−1}/Γ(κ−j)` for `0 ⩽ j ⩽ J−1`. For `κ ∈ {0, −1}` and
  `j ⩾ 0`, `κ − j` is a non-positive integer, a pole of `Γ`, so
  `1/Γ(κ−j) = 0`. `c̃_j` is finite (Lemma 13.5(b)), so every main term is
  zero. The book says the same in Remark 13.3 (page 134): "when κ ∈ ℤ_{⩽0},
  then all the main terms in (13.10) vanish because of the poles of the Gamma
  function". No `c̃_j` term survives. What remains is the error term,
  `|Σ_{n⩽x} f(n)| ⩽ K x (log Q)^{2k+J−1}/(log x)^{J+1−κ}`, with
  `2k + J − 1 = J + 1` at `k = 1` and `Re κ = κ`.
- **Hypotheses kept as printed.** `f` multiplicative; `Q ⩾ 2` real; (13.1)
  for every `A > 0` and every real `x ⩾ Q`, with the prime sum over
  `p ⩽ ⌊x⌋₊` and the right side at real `x`; its constant `C A` depends on
  `A` only.
- **Range and constant kept as printed.** The bound holds for
  `x ⩾ e^{(log Q)^{1+ε}}`. `K` is chosen after `ε`, `J`, `κ` and the (13.1)
  constants `C`, and is uniform in `f`, `Q` and `x`. The book lets it depend
  on `k`, `J`, `ε` and one (13.1) constant. Letting it depend on all of `C`
  and on `κ` is weaker.
- **Weaker in one recorded way.** Natural `x` in place of real `x` in the
  conclusion.

Nothing in it is more general than the book: `κ` only in `{0, −1}`, `k = 1`,
`J ⩾ 1`.

*What consumes it.* `corollary13_4_of_theorem13_2_and_primeInput`, with
`f = 1_{(n,dm)=1} μ χ`, as in the book's proof of Corollary 13.4.

*What its proof in the book uses* (pages 136–140): a smoothed Perron
inversion, Theorem 7.4, Lemma 13.1 (Mellin inversion) and Lemma 13.5. The
proof of Lemma 13.5 uses that `ζ(s)(s − 1)` is analytic and non-zero near
`Re s ⩾ 1` (the non-vanishing of `ζ` on `Re s = 1`), Exercise 8.4(c), and
partial summation against (13.1). The only arithmetic information about `f`
it uses is (13.1) and (13.2). It is not elementary.

**Not proved here.** Declared as a `Prop`; it is a hypothesis of every
theorem that uses it. -/
def theorem13_2_obligation : Prop :=
  ∀ (ε : ℝ) (J : ℕ) (κ : ℤ) (C : ℝ → ℝ), 0 < ε → 1 ≤ J → (κ = 0 ∨ κ = -1) →
    ∃ K : ℝ, ∀ (f : ArithmeticFunction ℂ) (Q : ℝ), f.IsMultiplicative → 2 ≤ Q →
      (∀ n : ℕ, ‖f n‖ ≤ 1) →
      (∀ A : ℝ, 0 < A → ∀ x : ℝ, Q ≤ x →
        ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) -
            (κ : ℂ) * (x : ℂ)‖ ≤ C A * x / Real.log x ^ A) →
      ∀ x : ℕ, Real.exp (Real.log Q ^ (1 + ε)) ≤ x →
        ‖∑ n ∈ Finset.Icc 1 x, f n‖ ≤
          K * x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 1 - κ)

end Obligation

attribute [local instance 10] Classical.propDecidable

section PrimeInput

/-- **The prime input of Theorem 13.2, as Corollary 13.4's proof uses it.**
For a character `χ` mod `q` and `n₀ ⩾ 1`:
`‖Σ_{p⩽w, (p,n₀)=1} χ(p) log p − 1_{χ=χ₀} w‖ ⩽ C w/(log w)^A`.
It holds for every `M, δ, A > 0`, with `C` and `w₀` depending only on them,
for all real `w ⩾ w₀`, `1 ⩽ q ⩽ (log w)^M` and `ω(n₀) ⩽ exp{(log w)^{1−δ}}`.

This is what the hypothesis (13.1) of Theorem 13.2 needs for
`f = 1_{(n,n₀)=1} μ χ`, whose prime values are `−χ(p)1_{(p,n₀)=1}`. It is the
first display of the book's proof of Corollary 13.4 (book page 135), with the
error `w e^{−c√log w} + ω(dm) log w` already turned into `w/(log w)^A`.

**Not an obligation.** It is a named hypothesis of the intermediate endpoint
`corollary13_4_of_theorem13_2_and_primeInput`, and it is proved from
`siegelWalfisz_obligation` by `primeInputForThm13_2_of_siegelWalfisz`. -/
def primeInputForThm13_2 : Prop :=
  ∀ M δ A : ℝ, 0 < M → 0 < δ → 0 < A → ∃ C w₀ : ℝ,
    ∀ w : ℝ, w₀ ≤ w → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ),
      1 ≤ q → 1 ≤ n₀ → (q : ℝ) ≤ Real.log w ^ M →
      (ArithmeticFunction.cardDistinctFactors n₀ : ℝ) ≤ Real.exp (Real.log w ^ (1 - δ)) →
      ‖∑ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter (fun p => p.Prime ∧ Nat.Coprime p n₀),
          χ p * (Real.log p : ℂ) - (if χ = 1 then (w : ℂ) else 0)‖ ≤
        C * w / Real.log w ^ A

end PrimeInput

section Reduction

/-! ## WS2 The reduction through `d = (a, q)` -/

/-- The Möbius class sum of Corollary 13.4. -/
def moebiusAP (x q a m : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n m),
    (ArithmeticFunction.moebius n : ℝ)

/-- If `(d, m) > 1`, with `d = (a, q)`, the class sum is empty. -/
theorem moebiusAP_eq_zero (x q a m : ℕ) (h : ¬ Nat.Coprime (Nat.gcd a q) m) :
    moebiusAP x q a m = 0 := by
  unfold moebiusAP
  apply Finset.sum_eq_zero
  intro n hn
  exfalso
  obtain ⟨_, hna, hnm⟩ := Finset.mem_filter.mp hn
  have hdn : Nat.gcd a q ∣ n :=
    (hna.dvd_iff (Nat.gcd_dvd_right a q)).mpr (Nat.gcd_dvd_left a q)
  exact h (Nat.Coprime.coprime_dvd_left hdn hnm)

/-- `n ↦ n/d` and `r ↦ dr` match the class `n ≡ a (mod q)`, `(n, m) = 1` with
`r ≡ a/d (mod q/d)`, `(r, m) = 1`, for `d = (a, q)` coprime to `m`. -/
theorem moebiusAP_eq_sum_mul (x q a m : ℕ) (hq : 1 ≤ q) :
    moebiusAP x q a m =
      ∑ r ∈ (Finset.Icc 1 (x / Nat.gcd a q)).filter
          (fun r => r ≡ a / Nat.gcd a q [MOD q / Nat.gcd a q] ∧
            Nat.Coprime (Nat.gcd a q * r) m),
        (ArithmeticFunction.moebius (Nat.gcd a q * r) : ℝ) := by
  set d := Nat.gcd a q with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right a (by omega)
  have hda : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a q)
  have hdq : d * (q / d) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right a q)
  unfold moebiusAP
  symm
  apply Finset.sum_nbij' (fun r => d * r) (fun n => n / d)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    obtain ⟨⟨hr1, hrx⟩, hra, hrm⟩ := hr
    refine ⟨⟨?_, ?_⟩, ?_, hrm⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd0.ne' (by omega))
    · exact (Nat.le_div_iff_mul_le hd0).mp hrx |>.trans' (by rw [Nat.mul_comm])
    · have := Nat.ModEq.mul_left' d hra
      rwa [hda, hdq] at this
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hnx⟩, hna, hnm⟩ := hn
    have hdn : d ∣ n := (hna.dvd_iff (Nat.gcd_dvd_right a q)).mpr (Nat.gcd_dvd_left a q)
    have hdn' : d * (n / d) = n := Nat.mul_div_cancel' hdn
    refine ⟨⟨?_, Nat.div_le_div_right hnx⟩, ?_, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd0
    · apply Nat.ModEq.mul_left_cancel' hd0.ne'
      rw [hdn', hda, hdq]
      exact hna
    · rwa [hdn']
  · intro r _
    simp [Nat.mul_div_cancel_left r hd0]
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' ((hn.2.1.dvd_iff (Nat.gcd_dvd_right a q)).mpr (Nat.gcd_dvd_left a q))
  · intro r _
    rfl

/-- **The reduction** (book page 135): for `d = (a, q)` coprime to `m`,
`Σ_{n⩽x, (n,m)=1, n≡a (q)} μ(n) = μ(d) Σ_{r⩽x/d, (r,dm)=1, r≡a/d (q/d)} μ(r)`. -/
theorem moebiusAP_eq (x q a m : ℕ) (hq : 1 ≤ q) (hdm : Nat.Coprime (Nat.gcd a q) m) :
    moebiusAP x q a m =
      (ArithmeticFunction.moebius (Nat.gcd a q) : ℝ) *
        moebiusAP (x / Nat.gcd a q) (q / Nat.gcd a q) (a / Nat.gcd a q)
          (Nat.gcd a q * m) := by
  rw [moebiusAP_eq_sum_mul x q a m hq]
  set d := Nat.gcd a q
  unfold moebiusAP
  rw [Finset.mul_sum]
  have hfilt : (Finset.Icc 1 (x / d)).filter
        (fun r => r ≡ a / d [MOD q / d] ∧ Nat.Coprime r (d * m)) =
      ((Finset.Icc 1 (x / d)).filter
        (fun r => r ≡ a / d [MOD q / d] ∧ Nat.Coprime (d * r) m)).filter
        (fun r => Nat.Coprime d r) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro r _
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, hdm, h3⟩, h2.symm⟩
    · rintro ⟨⟨h1, _, h3⟩, h4⟩
      exact ⟨h1, h4.symm, h3⟩
  rw [hfilt]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with hc
  · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]
    push_cast
    ring
  · have hns : ¬ Squarefree (d * r) := fun hs => hc (Nat.squarefree_mul_iff.mp hs).1
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
    simp

/-- `|Σ μ(n)| ⩽ |Σ μ(r)|` after the reduction, in every case. -/
theorem abs_moebiusAP_le (x q a m : ℕ) (hq : 1 ≤ q) :
    |moebiusAP x q a m| ≤
      |moebiusAP (x / Nat.gcd a q) (q / Nat.gcd a q) (a / Nat.gcd a q) (Nat.gcd a q * m)| := by
  by_cases hdm : Nat.Coprime (Nat.gcd a q) m
  · rw [moebiusAP_eq x q a m hq hdm, abs_mul]
    have h1 : |(ArithmeticFunction.moebius (Nat.gcd a q) : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := Nat.gcd a q)
      exact_mod_cast this
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  · rw [moebiusAP_eq_zero x q a m hdm, abs_zero]
    exact abs_nonneg _

end Reduction

section Expansion

/-! ## WS2 The character expansion (13.13) -/

/-- The class detector: for `(a, q) = 1`,
`Σ_χ χ(a)⁻¹χ(r) = φ(q)·1_{r≡a (q)}`. -/
theorem sum_char_inv_mul_char_natCast (q : ℕ) [NeZero q] (a r : ℕ) (ha : Nat.Coprime a q) :
    ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ r =
      if r ≡ a [MOD q] then (q.totient : ℂ) else 0 := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  congr 1
  rw [ZMod.natCast_eq_natCast_iff]
  exact propext ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

/-- **The character expansion** (13.13), in norm: if every twisted sum
`Σ_{r∈s} g(r)χ(r)` is at most `B`, so is the class sum
`Σ_{r∈s, r≡a (q)} g(r)`, for `(a, q) = 1`. -/
theorem norm_sum_class_le (q : ℕ) [NeZero q] (a : ℕ) (ha : Nat.Coprime a q)
    (s : Finset ℕ) (g : ℕ → ℂ) (B : ℝ)
    (hB : ∀ χ : DirichletCharacter ℂ q, ‖∑ r ∈ s, g r * χ r‖ ≤ B) :
    ‖∑ r ∈ s.filter (fun r => r ≡ a [MOD q]), g r‖ ≤ B := by
  have hexp : (q.totient : ℂ) * ∑ r ∈ s.filter (fun r => r ≡ a [MOD q]), g r =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * ∑ r ∈ s, g r * χ r := by
    rw [Finset.sum_filter, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    have h := sum_char_inv_mul_char_natCast q a r ha
    calc (q.totient : ℂ) * (if r ≡ a [MOD q] then g r else 0)
        = g r * (if r ≡ a [MOD q] then (q.totient : ℂ) else 0) := by
          split_ifs <;> ring
      _ = g r * ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ r := by rw [h]
      _ = ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * (g r * χ r) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ _
          ring
  have hφ : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 1)
  have hmain : (q.totient : ℝ) * ‖∑ r ∈ s.filter (fun r => r ≡ a [MOD q]), g r‖ ≤
      (q.totient : ℝ) * B := by
    have h1 := congrArg norm hexp
    rw [norm_mul, Complex.norm_natCast] at h1
    rw [h1]
    calc ‖∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * ∑ r ∈ s, g r * χ r‖
        ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ ((a : ZMod q)⁻¹) * ∑ r ∈ s, g r * χ r‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul]
          exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) (hB χ) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul _)
      _ = (q.totient : ℝ) * B := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hmain (by linarith)

end Expansion

section TwistedMoebius

/-! ## WS2 The function `f = 1_{(n,n₀)=1} μ χ` -/

/-- `f(n) = 1_{(n,n₀)=1} μ(n) χ(n)`, the function of the book's proof. -/
def twistedMoebius (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if Nat.Coprime n n₀ then (ArithmeticFunction.moebius n : ℂ) * χ n else 0,
    by simp⟩

theorem twistedMoebius_apply (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ n : ℕ) :
    twistedMoebius q χ n₀ n =
      if Nat.Coprime n n₀ then (ArithmeticFunction.moebius n : ℂ) * χ n else 0 := rfl

/-- `f` is multiplicative. -/
theorem twistedMoebius_isMultiplicative (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ) :
    (twistedMoebius q χ n₀).IsMultiplicative := by
  refine ⟨by simp [twistedMoebius_apply], ?_⟩
  intro m n hmn
  simp only [twistedMoebius_apply]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.cast_mul,
    map_mul]
  simp only [Nat.coprime_mul_iff_left]
  split_ifs <;> first | (push_cast; ring1) | (exfalso; tauto)

/-- `|f| ⩽ 1`, which is (13.2) with `k = 1`. -/
theorem norm_twistedMoebius_le (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ n : ℕ) :
    ‖twistedMoebius q χ n₀ n‖ ≤ 1 := by
  rw [twistedMoebius_apply]
  split_ifs
  · rw [norm_mul]
    have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact (mul_le_mul h1 (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  · simp

/-- At primes, `f(p) = −χ(p)1_{(p,n₀)=1}`, so the prime sum of (13.1) is minus
the coprime prime sum of `χ`. -/
theorem sum_prime_twistedMoebius (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, twistedMoebius q χ n₀ p * (Real.log p : ℂ) =
      -∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ Nat.Coprime p n₀),
        χ p * (Real.log p : ℂ) := by
  rw [← Finset.filter_filter, Finset.sum_filter (fun p => Nat.Coprime p n₀),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpp := (Finset.mem_filter.mp hp).2
  rw [twistedMoebius_apply, ArithmeticFunction.moebius_apply_prime hpp]
  split_ifs <;> simp

/-- The partial sums of `f` are the coprime twisted Möbius sums. -/
theorem sum_twistedMoebius (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, twistedMoebius q χ n₀ n =
      ∑ n ∈ Finset.Icc 1 X,
        (if Nat.Coprime n n₀ then (ArithmeticFunction.moebius n : ℂ) else 0) * χ n := by
  apply Finset.sum_congr rfl
  intro n _
  rw [twistedMoebius_apply]
  split_ifs <;> simp

end TwistedMoebius

section Hypothesis131

/-! ## WS2 Feeding the hypothesis (13.1) -/

/-- The coprime prime sum of `χ` minus its main term. -/
def primeSumDev (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ) (w : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter (fun p => p.Prime ∧ Nat.Coprime p n₀),
      χ p * (Real.log p : ℂ) - (if χ = 1 then (w : ℂ) else 0)

/-- The trivial bound `‖Σ_{p⩽w} χ(p) log p − 1_{χ=χ₀}w‖ ⩽ w log w + w`. -/
theorem norm_primeSumDev_le (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ) (w : ℝ)
    (hw : 1 ≤ w) : ‖primeSumDev q χ n₀ w‖ ≤ w * Real.log w + w := by
  unfold primeSumDev
  have hlw : 0 ≤ Real.log w := Real.log_nonneg hw
  have hfl : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (by linarith)
  have hsum : ‖∑ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter (fun p => p.Prime ∧ Nat.Coprime p n₀),
      χ p * (Real.log p : ℂ)‖ ≤ w * Real.log w := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter (fun p => p.Prime ∧ Nat.Coprime p n₀),
        ‖χ p * (Real.log p : ℂ)‖ ≤ Real.log w := by
      intro p hp
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1)
      have hpw : (p : ℝ) ≤ w := (Nat.cast_le.mpr hp1.2).trans hfl
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg
        (by exact_mod_cast hp1.1))]
      exact (mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hp1.1))
        (DirichletCharacter.norm_le_one χ _)).trans (Real.log_le_log hp0 hpw)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 ⌊w⌋₊).filter
        (fun p => p.Prime ∧ Nat.Coprime p n₀)).card ≤ ⌊w⌋₊ :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hc : (((Finset.Icc 1 ⌊w⌋₊).filter
        (fun p => p.Prime ∧ Nat.Coprime p n₀)).card : ℝ) ≤ w :=
      (Nat.cast_le.mpr hcard).trans hfl
    exact mul_le_mul_of_nonneg_right hc hlw
  have hmain : ‖(if χ = 1 then (w : ℂ) else 0)‖ ≤ w := by
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    · simp
      linarith
  exact (norm_sub_le _ _).trans (add_le_add hsum hmain)

/-- **The prime input at every scale** — the threshold `w₀` of
`primeInputForThm13_2` removed by the trivial bound: for each `M, δ > 0`
there is a function `A ↦ C(A)` such that the (13.1)-type bound holds for every
real `w ⩾ 2` meeting the conditions on `q` and `n₀`. -/
theorem primeInput_all_scales (h : primeInputForThm13_2) (M δ : ℝ) (hM : 0 < M)
    (hδ : 0 < δ) :
    ∃ Cf : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∀ w : ℝ, 2 ≤ w →
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ),
        1 ≤ q → 1 ≤ n₀ → (q : ℝ) ≤ Real.log w ^ M →
        (ArithmeticFunction.cardDistinctFactors n₀ : ℝ) ≤ Real.exp (Real.log w ^ (1 - δ)) →
        ‖primeSumDev q χ n₀ w‖ ≤ Cf A * w / Real.log w ^ A := by
  have h' : ∀ A : ℝ, 0 < A → ∃ C w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w →
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ),
        1 ≤ q → 1 ≤ n₀ → (q : ℝ) ≤ Real.log w ^ M →
        (ArithmeticFunction.cardDistinctFactors n₀ : ℝ) ≤ Real.exp (Real.log w ^ (1 - δ)) →
        ‖primeSumDev q χ n₀ w‖ ≤ C * w / Real.log w ^ A := fun A hA => h M δ A hM hδ hA
  choose C w₀ hC using h'
  refine ⟨fun A => if hA : 0 < A then
      max (C A hA) ((Real.log (max (w₀ A hA) 2) + 1) ^ (A + 1)) else 0, ?_⟩
  intro A hA w hw q χ n₀ hq hn₀ hqw hω
  simp only [hA, ↓reduceDIte]
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hLA : 0 < Real.log w ^ A := Real.rpow_pos_of_pos hlw A
  have hw0 : 0 < w := by linarith
  by_cases hww : w₀ A hA ≤ w
  · refine (hC A hA w hww q χ n₀ hq hn₀ hqw hω).trans ?_
    apply div_le_div_of_nonneg_right _ hLA.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw0.le
  · have hW : w ≤ max (w₀ A hA) 2 := (le_of_lt (not_le.mp hww)).trans (le_max_left _ _)
    set lW := Real.log (max (w₀ A hA) 2)
    have hlwW : Real.log w ≤ lW := Real.log_le_log hw0 hW
    have hpow : (Real.log w + 1) * Real.log w ^ A ≤ (lW + 1) ^ (A + 1) := by
      have h1 : Real.log w ^ A ≤ (lW + 1) ^ A :=
        Real.rpow_le_rpow hlw.le (by linarith) hA.le
      have h2 : (lW + 1) ^ (A + 1) = (lW + 1) * (lW + 1) ^ A := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      rw [h2]
      exact mul_le_mul (by linarith) h1 hLA.le (by linarith)
    refine (norm_primeSumDev_le q χ n₀ w (by linarith)).trans ?_
    rw [le_div_iff₀ hLA]
    calc (w * Real.log w + w) * Real.log w ^ A = w * ((Real.log w + 1) * Real.log w ^ A) := by
          ring
      _ ≤ w * (lW + 1) ^ (A + 1) := mul_le_mul_of_nonneg_left hpow hw0.le
      _ ≤ max (C A hA) ((lW + 1) ^ (A + 1)) * w := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hw0.le

/-- `κ = −1_{χ=χ₀}`: the mean of `f(p)` for `f = 1_{(n,n₀)=1} μ χ`. -/
def kappaOf (q : ℕ) (χ : DirichletCharacter ℂ q) : ℤ := if χ = 1 then -1 else 0

/-- The (13.1) deviation of `f = 1_{(n,n₀)=1} μ χ` is minus `primeSumDev`. -/
theorem hyp131_eq (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ) (w : ℝ) :
    ‖∑ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime, twistedMoebius q χ n₀ p * (Real.log p : ℂ) -
        ((kappaOf q χ : ℤ) : ℂ) * (w : ℂ)‖ = ‖primeSumDev q χ n₀ w‖ := by
  rw [sum_prime_twistedMoebius, primeSumDev, ← norm_neg]
  congr 1
  unfold kappaOf
  split_ifs <;> push_cast <;> ring

end Hypothesis131

section ApplyTheorem132

/-! ## WS2 Applying Theorem 13.2 -/

/-- **Theorem 13.2 applied to `f = 1_{(n,n₀)=1} μ χ`.** For fixed `ε′`, `J`
and (13.1)-constants `Cf`, there is one `K ⩾ 0` such that, whenever the
prime-sum bound holds at every `w ⩾ Q` (`Q ⩾ 2`), the twisted Möbius sum up to
`X ⩾ e^{(log Q)^{1+ε′}}` (with `log X ⩾ 1`) is at most
`K X (log Q)^{J+1}/(log X)^{J+1}`. Both `κ = 0` and `κ = −1` are covered,
and the exponent `J + 1 − κ` is replaced by the smaller `J + 1`. -/
theorem twistedMoebius_sum_le (h₁ : theorem13_2_obligation) (ε' : ℝ) (J : ℕ)
    (Cf : ℝ → ℝ) (hε' : 0 < ε') (hJ : 1 ≤ J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ) (Q : ℝ), 2 ≤ Q →
      (∀ A : ℝ, 0 < A → ∀ w : ℝ, Q ≤ w →
        ‖primeSumDev q χ n₀ w‖ ≤ Cf A * w / Real.log w ^ A) →
      ∀ X : ℕ, Real.exp (Real.log Q ^ (1 + ε')) ≤ X → 1 ≤ Real.log X →
        ‖∑ n ∈ Finset.Icc 1 X, twistedMoebius q χ n₀ n‖ ≤
          K * X * Real.log Q ^ (J + 1) / Real.log X ^ (J + 1) := by
  obtain ⟨K₀, hK₀⟩ := h₁ ε' J 0 Cf hε' hJ (Or.inl rfl)
  obtain ⟨K₁, hK₁⟩ := h₁ ε' J (-1) Cf hε' hJ (Or.inr rfl)
  refine ⟨max (max K₀ K₁) 0, le_max_right _ _, ?_⟩
  intro q χ n₀ Q hQ hdev X hX hlX
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hlX0 : 0 < Real.log X := by linarith
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h131 : ∀ A : ℝ, 0 < A → ∀ w : ℝ, Q ≤ w →
      ‖∑ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime, twistedMoebius q χ n₀ p * (Real.log p : ℂ) -
        ((kappaOf q χ : ℤ) : ℂ) * (w : ℂ)‖ ≤ Cf A * w / Real.log w ^ A := by
    intro A hA w hw
    rw [hyp131_eq]
    exact hdev A hA w hw
  have hmult := twistedMoebius_isMultiplicative q χ n₀
  have hbd := norm_twistedMoebius_le q χ n₀
  -- the common comparison
  have hcmp : ∀ (κ : ℤ) (Kκ : ℝ), κ ≤ 0 → Kκ ≤ max (max K₀ K₁) 0 →
      Kκ * X * Real.log Q ^ (J + 1) / Real.log X ^ ((J : ℝ) + 1 - κ) ≤
        max (max K₀ K₁) 0 * X * Real.log Q ^ (J + 1) / Real.log X ^ (J + 1) := by
    intro κ Kκ hκ hKκ
    have hpos : 0 < Real.log X ^ ((J : ℝ) + 1 - κ) := Real.rpow_pos_of_pos hlX0 _
    have hpos' : 0 < Real.log X ^ (J + 1) := pow_pos hlX0 _
    have hexp : Real.log X ^ (J + 1) ≤ Real.log X ^ ((J : ℝ) + 1 - κ) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hlX
      have : (κ : ℝ) ≤ 0 := by exact_mod_cast hκ
      push_cast
      linarith
    have ht : 0 ≤ X * Real.log Q ^ (J + 1) := mul_nonneg hX0 (pow_nonneg hlQ _)
    calc Kκ * X * Real.log Q ^ (J + 1) / Real.log X ^ ((J : ℝ) + 1 - κ)
        ≤ max (max K₀ K₁) 0 * X * Real.log Q ^ (J + 1) / Real.log X ^ ((J : ℝ) + 1 - κ) := by
          apply div_le_div_of_nonneg_right _ hpos.le
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right hKκ ht
      _ ≤ max (max K₀ K₁) 0 * X * Real.log Q ^ (J + 1) / Real.log X ^ (J + 1) := by
          apply div_le_div_of_nonneg_left _ hpos' hexp
          exact mul_nonneg (mul_nonneg (le_max_right _ _) hX0) (pow_nonneg hlQ _)
  by_cases hχ : χ = 1
  · have hk : kappaOf q χ = -1 := by simp [kappaOf, hχ]
    rw [hk] at h131
    refine (hK₁ _ Q hmult hQ hbd h131 X hX).trans ?_
    exact hcmp (-1) K₁ (by norm_num) ((le_max_right K₀ K₁).trans (le_max_left _ _))
  · have hk : kappaOf q χ = 0 := by simp [kappaOf, hχ]
    rw [hk] at h131
    refine (hK₀ _ Q hmult hQ hbd h131 X hX).trans ?_
    exact hcmp 0 K₀ le_rfl ((le_max_left K₀ K₁).trans (le_max_left _ _))

end ApplyTheorem132



end MoebiusProgressions

end

end PsiQ2
