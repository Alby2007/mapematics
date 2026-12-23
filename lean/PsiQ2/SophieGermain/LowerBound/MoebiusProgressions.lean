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

section Eventual

/-! ## WS2 Eventual inequalities, each with an explicit threshold -/

/-- `log L ⩽ 2√L`. -/
theorem log_le_two_sqrt (L : ℝ) (hL : 0 < L) : Real.log L ≤ 2 * Real.sqrt L := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL)
  have h2 : Real.log (Real.sqrt L ^ 2) = 2 * Real.log (Real.sqrt L) := by
    rw [Real.log_pow]
    norm_num
  rw [Real.sq_sqrt hL.le] at h2
  linarith

/-- **Threshold `L ⩾ max(4, (8C)²)`** — `log 2 + C log L ⩽ L/2`. -/
theorem log_two_add_mul_log_le (C L : ℝ) (hC : 0 ≤ C) (h8 : (8 * C) ^ 2 ≤ L) (h4 : 4 ≤ L) :
    Real.log 2 + C * Real.log L ≤ L / 2 := by
  have hL0 : 0 < L := by linarith
  have hlog := log_le_two_sqrt L hL0
  have hsq : 8 * C ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt h8
    rwa [Real.sqrt_sq (by linarith)] at this
  have hss := Real.mul_self_sqrt hL0.le
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h1 : C * Real.log L ≤ C * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlog hC
  nlinarith [Real.sqrt_nonneg L]

/-- **Threshold `L ⩾ 2^{1/t}`** — `2 ⩽ L^t`. -/
theorem two_le_rpow_of_le (L t : ℝ) (ht : 0 < t) (hL : (2 : ℝ) ^ (1 / t) ≤ L) :
    2 ≤ L ^ t := by
  calc (2 : ℝ) = ((2 : ℝ) ^ (1 / t)) ^ t := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel ht.ne', Real.rpow_one]
    _ ≤ L ^ t := Real.rpow_le_rpow (by positivity) hL ht.le

/-- **Threshold `L ⩾ 512`** — `2L ⩽ e^{√L}`. -/
theorem two_mul_le_exp_sqrt_of_le (L : ℝ) (hL : 512 ≤ L) : 2 * L ≤ Real.exp (Real.sqrt L) := by
  have hL0 : 0 < L := by linarith
  set t := Real.sqrt L / 4 with ht
  have ht0 : 0 ≤ t := by positivity
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h4 : Real.exp (Real.sqrt L) = Real.exp t ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [ht]
    push_cast
    ring
  have hpow : t ^ 4 ≤ Real.exp t ^ 4 := pow_le_pow_left₀ ht0 hte 4
  have hss := Real.sq_sqrt hL0.le
  have ht4 : t ^ 4 = L ^ 2 / 256 := by
    rw [ht, div_pow, show Real.sqrt L ^ 4 = (Real.sqrt L ^ 2) ^ 2 by ring, hss]
    norm_num
  rw [h4]
  nlinarith

/-- **Threshold `L ⩾ max(512, 2^{2/ε})`** — for `0 < ε ⩽ 1/2`,
`2L + e^{L^{1−ε}} ⩽ e^{L^{1−ε/2}}`. This is where the `ω(m)` condition is
spent: `ω(dm) ⩽ ω(d) + ω(m) ⩽ 2 log x + e^{(log x)^{1−ε}}`. -/
theorem two_mul_add_exp_le (L ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (h512 : 512 ≤ L)
    (h2 : (2 : ℝ) ^ (1 / (ε / 2)) ≤ L) :
    2 * L + Real.exp (L ^ (1 - ε)) ≤ Real.exp (L ^ (1 - ε / 2)) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have ha : Real.sqrt L ≤ L ^ (1 - ε) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h2L : 2 * L ≤ Real.exp (L ^ (1 - ε)) :=
    (two_mul_le_exp_sqrt_of_le L h512).trans (Real.exp_le_exp.mpr ha)
  have ha1 : 1 ≤ L ^ (1 - ε) := Real.one_le_rpow hL1 (by linarith)
  have hsplit : L ^ (1 - ε / 2) = L ^ (1 - ε) * L ^ (ε / 2) := by
    rw [← Real.rpow_add hL0]
    ring_nf
  have hhalf := two_le_rpow_of_le L (ε / 2) (by linarith) h2
  have hb : L ^ (1 - ε) + 1 ≤ L ^ (1 - ε / 2) := by
    rw [hsplit]
    nlinarith
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * L + Real.exp (L ^ (1 - ε)) ≤ 2 * Real.exp (L ^ (1 - ε)) := by linarith
    _ ≤ Real.exp 1 * Real.exp (L ^ (1 - ε)) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp (L ^ (1 - ε) + 1) := by rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp (L ^ (1 - ε / 2)) := Real.exp_le_exp.mpr hb

/-- `ω(dm) ⩽ ω(d) + ω(m)`. -/
theorem cardDistinctFactors_mul_le (d m : ℕ) (hd : d ≠ 0) (hm : m ≠ 0) :
    ArithmeticFunction.cardDistinctFactors (d * m) ≤
      ArithmeticFunction.cardDistinctFactors d + ArithmeticFunction.cardDistinctFactors m := by
  simp only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_mul hd hm]
  exact Finset.card_union_le _ _

/-- The shortened range: `⌊x/d⌋ ⩾ x/(2 (log x)^C)` when `d ⩽ q ⩽ (log x)^C`
and `2(log x)^C ⩽ x`. -/
theorem div_ge_of_le (x d q : ℕ) (P : ℝ) (hd : 1 ≤ d) (hdq : d ≤ q) (hqP : (q : ℝ) ≤ P)
    (hP : 2 * P ≤ x) : (x : ℝ) / (2 * P) ≤ ((x / d : ℕ) : ℝ) := by
  have hq0 : 0 < q := by omega
  have hP0 : 0 < P := lt_of_lt_of_le (by exact_mod_cast hq0) hqP
  have hxq : ((x / q : ℕ) : ℝ) ≤ ((x / d : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.div_le_div_left hdq (by omega))
  have hlt : x < q * (x / q + 1) := Nat.lt_mul_div_succ x hq0
  have hlt' : (x : ℝ) < q * (((x / q : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have h1 : (x : ℝ) / q - 1 ≤ ((x / q : ℕ) : ℝ) := by
    rw [div_sub_one hq0'.ne', div_le_iff₀ hq0']
    linarith
  have h2 : (x : ℝ) / P ≤ (x : ℝ) / q :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg x) hq0' hqP
  have h3 : (x : ℝ) / (2 * P) ≤ (x : ℝ) / P - 1 := by
    have : (x : ℝ) / P - 1 - (x : ℝ) / (2 * P) = ((x : ℝ) - 2 * P) / (2 * P) := by
      field_simp
      ring
    have h4 : 0 ≤ ((x : ℝ) - 2 * P) / (2 * P) := div_nonneg (by linarith) (by positivity)
    linarith
  linarith

/-- `log ⌊x/d⌋ ⩾ (log x)/2` once `log 2 + C log log x ⩽ (log x)/2`. -/
theorem half_log_le_log_div (x : ℕ) (C : ℝ) (X : ℝ) (hx : 0 < (x : ℝ))
    (hL : 0 < Real.log x) (hX : (x : ℝ) / (2 * Real.log x ^ C) ≤ X)
    (hE : Real.log 2 + C * Real.log (Real.log x) ≤ Real.log x / 2) :
    Real.log x / 2 ≤ Real.log X := by
  have hP : 0 < Real.log x ^ C := Real.rpow_pos_of_pos hL C
  have hpos : 0 < (x : ℝ) / (2 * Real.log x ^ C) := by positivity
  have h1 : Real.log ((x : ℝ) / (2 * Real.log x ^ C)) =
      Real.log x - Real.log 2 - C * Real.log (Real.log x) := by
    rw [Real.log_div hx.ne' (by positivity), Real.log_mul (by norm_num) hP.ne',
      Real.log_rpow hL]
    ring
  have h2 := Real.log_le_log hpos hX
  linarith

/-- **The saving.** If `log X ⩾ L/2`, `X ⩽ x`, `L ⩾ 1` and
`θ(J+1) + A ⩽ J + 1`, then `K X (L^θ)^{J+1}/(log X)^{J+1} ⩽ 2^{J+1} K x/L^A`. -/
theorem saving_le (K X x L θ A : ℝ) (J : ℕ) (hK : 0 ≤ K) (hX0 : 0 ≤ X) (hXx : X ≤ x)
    (hL1 : 1 ≤ L) (hlX : L / 2 ≤ Real.log X)
    (hexp : θ * ((J : ℝ) + 1) + A ≤ (J : ℝ) + 1) :
    K * X * (L ^ θ) ^ (J + 1) / Real.log X ^ (J + 1) ≤ K * 2 ^ (J + 1) * x / L ^ A := by
  have hL0 : 0 < L := by linarith
  have hLθ : 0 ≤ L ^ θ := Real.rpow_nonneg hL0.le θ
  have hhalf : 0 < L / 2 := by linarith
  have hden : (L / 2) ^ (J + 1) ≤ Real.log X ^ (J + 1) := pow_le_pow_left₀ hhalf.le hlX _
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hkey : (L ^ θ) ^ (J + 1) * L ^ A ≤ L ^ (J + 1) := by
    rw [← Real.rpow_natCast (L ^ θ), ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0,
      ← Real.rpow_natCast L]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast
    linarith
  have hnum : 0 ≤ K * X * (L ^ θ) ^ (J + 1) := by positivity
  calc K * X * (L ^ θ) ^ (J + 1) / Real.log X ^ (J + 1)
      ≤ K * X * (L ^ θ) ^ (J + 1) / (L / 2) ^ (J + 1) :=
        div_le_div_of_nonneg_left hnum (by positivity) hden
    _ ≤ K * x * (L ^ θ) ^ (J + 1) / (L / 2) ^ (J + 1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXx hK) (by positivity)
    _ = K * 2 ^ (J + 1) * x * ((L ^ θ) ^ (J + 1) / L ^ (J + 1)) := by
        rw [div_pow]
        field_simp
    _ ≤ K * 2 ^ (J + 1) * x * (1 / L ^ A) := by
        apply mul_le_mul_of_nonneg_left _ (by
          have : (0 : ℝ) ≤ x := hX0.trans hXx
          positivity)
        rw [div_le_div_iff₀ (by positivity) hLA, one_mul]
        exact hkey
    _ = K * 2 ^ (J + 1) * x / L ^ A := by ring

end Eventual

section MoebiusSide

/-! ## WS2 The Möbius side: Corollary 13.4 from Theorem 13.2 and the prime input -/

/-- The reduced class sum, as a complex class sum of `1_{(r,n₀)=1} μ(r)`. -/
theorem moebiusAP_cast (X q a n₀ : ℕ) :
    ((moebiusAP X q a n₀ : ℝ) : ℂ) =
      ∑ r ∈ (Finset.Icc 1 X).filter (fun r => r ≡ a [MOD q]),
        (if Nat.Coprime r n₀ then (ArithmeticFunction.moebius r : ℂ) else 0) := by
  unfold moebiusAP
  rw [← Finset.filter_filter, Finset.sum_filter (fun r => Nat.Coprime r n₀), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

/-- Exponent arithmetic: `(1 − ε/4)(1 + ε/8) ⩽ 1 − ε/8`. -/
theorem exponent_range (ε : ℝ) : (1 - ε / 4) * (1 + ε / 8) ≤ 1 - ε / 8 := by
  nlinarith [sq_nonneg ε]

/-- Exponent arithmetic: `1 − ε/2 ⩽ (1 − ε/4)²`. -/
theorem exponent_omega (ε : ℝ) : 1 - ε / 2 ≤ (1 - ε / 4) * (1 - ε / 4) := by
  nlinarith [sq_nonneg ε]

/-- Exponent arithmetic: `C ⩽ (1 − ε/4)·2C` for `C ⩾ 0`, `ε ⩽ 2`. -/
theorem exponent_modulus (C ε : ℝ) (hC : 0 ≤ C) (hε : ε ≤ 2) :
    C ≤ (1 - ε / 4) * (2 * C) := by
  nlinarith

/-- Exponent arithmetic: `(1 − ε/4)(J + 1) + A ⩽ J + 1` when `J ⩾ 4A/ε`. -/
theorem exponent_saving (A ε : ℝ) (J : ℕ) (hε : 0 < ε) (hJA : 4 * A / ε ≤ J) :
    (1 - ε / 4) * ((J : ℝ) + 1) + A ≤ (J : ℝ) + 1 := by
  have h1 : A ≤ ε / 4 * J := by
    have := mul_le_mul_of_nonneg_left hJA (by linarith : (0 : ℝ) ≤ ε / 4)
    rwa [show ε / 4 * (4 * A / ε) = A by field_simp] at this
  nlinarith

/-- **The range of Theorem 13.2** — with `log Q = L^{1−ε/4}`,
`e^{(log Q)^{1+ε/8}} ⩽ X` once `log X ⩾ L/2` and `L ⩾ 2^{8/ε}`. -/
theorem range_ok (L ε X : ℝ) (hε : 0 < ε) (hL1 : 1 ≤ L) (hL8 : (2 : ℝ) ^ (1 / (ε / 8)) ≤ L)
    (hX0 : 0 < X) (hlogX : L / 2 ≤ Real.log X) :
    Real.exp ((L ^ (1 - ε / 4)) ^ (1 + ε / 8)) ≤ X := by
  have hL0 : 0 < L := by linarith
  rw [← Real.rpow_mul hL0.le]
  have h1 : L ^ ((1 - ε / 4) * (1 + ε / 8)) ≤ L ^ (1 - ε / 8) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (exponent_range ε)
  have hsp : L ^ (1 - ε / 8) * L ^ (ε / 8) = L := by
    rw [← Real.rpow_add hL0]
    simp
  have h8 := two_le_rpow_of_le L (ε / 8) (by linarith) hL8
  have hpos : 0 ≤ L ^ (1 - ε / 8) := Real.rpow_nonneg hL0.le _
  have h3 := mul_le_mul_of_nonneg_left h8 hpos
  have h2 : L ^ (1 - ε / 8) ≤ L / 2 := by linarith
  calc Real.exp (L ^ ((1 - ε / 4) * (1 + ε / 8)))
      ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (h1.trans (h2.trans hlogX))
    _ = X := Real.exp_log hX0

/-- **The modulus condition at every `w ⩾ Q`** — `q₁ ⩽ (log w)^{2C}`. -/
theorem modulus_ok (L C ε w : ℝ) (q₁ q : ℕ) (hL1 : 1 ≤ L) (hC : 0 ≤ C) (hε2 : ε ≤ 1 / 2)
    (hq₁q : q₁ ≤ q) (hqC : (q : ℝ) ≤ L ^ C) (hlw : L ^ (1 - ε / 4) ≤ Real.log w) :
    (q₁ : ℝ) ≤ Real.log w ^ (2 * C) := by
  have hL0 : 0 < L := by linarith
  have h1 : (q : ℝ) ≤ L ^ ((1 - ε / 4) * (2 * C)) :=
    hqC.trans (Real.rpow_le_rpow_of_exponent_le hL1 (exponent_modulus C ε hC (by linarith)))
  rw [Real.rpow_mul hL0.le] at h1
  have h2 : (L ^ (1 - ε / 4)) ^ (2 * C) ≤ Real.log w ^ (2 * C) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) hlw (by linarith)
  have h3 : (q₁ : ℝ) ≤ q := Nat.cast_le.mpr hq₁q
  linarith

/-- **The `ω` condition at every `w ⩾ Q`** — `ω(dm) ⩽ exp{(log w)^{1−ε/4}}`,
from `ω(d) ⩽ 2L` and `ω(m) ⩽ exp{L^{1−ε}}`. -/
theorem omega_ok (L ε w : ℝ) (d m : ℕ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hL512 : 512 ≤ L)
    (hL2 : (2 : ℝ) ^ (1 / (ε / 2)) ≤ L) (hd : d ≠ 0) (hm : m ≠ 0)
    (hωd : (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤ 2 * L)
    (hωm : (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤ Real.exp (L ^ (1 - ε)))
    (hlw : L ^ (1 - ε / 4) ≤ Real.log w) :
    (ArithmeticFunction.cardDistinctFactors (d * m) : ℝ) ≤
      Real.exp (Real.log w ^ (1 - ε / 4)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hωdm : (ArithmeticFunction.cardDistinctFactors (d * m) : ℝ) ≤
      (ArithmeticFunction.cardDistinctFactors d : ℝ) +
        ArithmeticFunction.cardDistinctFactors m := by
    exact_mod_cast cardDistinctFactors_mul_le d m hd hm
  have hsum := two_mul_add_exp_le L ε hε hε2 hL512 hL2
  have hexp1 : L ^ (1 - ε / 2) ≤ (L ^ (1 - ε / 4)) ^ (1 - ε / 4) := by
    rw [← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (exponent_omega ε)
  have hexp2 : (L ^ (1 - ε / 4)) ^ (1 - ε / 4) ≤ Real.log w ^ (1 - ε / 4) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) hlw (by linarith)
  have hfin : Real.exp (L ^ (1 - ε / 2)) ≤ Real.exp (Real.log w ^ (1 - ε / 4)) :=
    Real.exp_le_exp.mpr (hexp1.trans hexp2)
  linarith

/-- **The sizes at scale `x`.** With `L = log x ⩾ max(512, (8C)²)` and
`d ⩽ q ⩽ L^C`: `d ⩽ x`, `⌊x/d⌋ > 0` and `log⌊x/d⌋ ⩾ L/2`. -/
theorem sizes_ok (x d q : ℕ) (C : ℝ) (hC : 1 ≤ C) (hx0 : (0 : ℝ) < x)
    (hL512 : 512 ≤ Real.log x) (hL8C : (8 * C) ^ 2 ≤ Real.log x) (hd1 : 1 ≤ d) (hdq : d ≤ q)
    (hqC : (q : ℝ) ≤ Real.log x ^ C) :
    d ≤ x ∧ (0 : ℝ) < ((x / d : ℕ) : ℝ) ∧ Real.log x / 2 ≤ Real.log ((x / d : ℕ) : ℝ) := by
  have hL0 : 0 < Real.log x := by linarith
  have hE2 := log_two_add_mul_log_le C (Real.log x) (by linarith) hL8C (by linarith)
  have hPpos : 0 < Real.log x ^ C := Real.rpow_pos_of_pos hL0 C
  have hP : 2 * Real.log x ^ C ≤ (x : ℝ) := by
    have h1 : Real.log (2 * Real.log x ^ C) ≤ Real.log x := by
      rw [Real.log_mul (by norm_num) hPpos.ne', Real.log_rpow hL0]
      linarith
    exact (Real.log_le_log_iff (by positivity) hx0).mp h1
  have hdx : (d : ℝ) ≤ x := (Nat.cast_le.mpr hdq).trans (by linarith)
  have hXlow := div_ge_of_le x d q _ hd1 hdq hqC hP
  have hlogX := half_log_le_log_div x C _ hx0 hL0 hXlow hE2
  have hX0 : (0 : ℝ) < ((x / d : ℕ) : ℝ) := by
    by_contra hneg
    have h0 : ((x / d : ℕ) : ℝ) = 0 := le_antisymm (not_lt.mp hneg) (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hlogX
    linarith
  exact ⟨by exact_mod_cast hdx, hX0, hlogX⟩

/-- **One reduced modulus.** For `d = (a, q)`, every character mod `q/d`
gives a twisted sum of `1_{(r,dm)=1} μ` up to `⌊x/d⌋` of size at most
`K⌊x/d⌋(L^{1−ε/4})^{J+1}/(log⌊x/d⌋)^{J+1}`, and so does the reduced class
sum. -/
theorem reduced_le (K : ℝ) (Cf : ℝ → ℝ) (J : ℕ) (C ε L : ℝ) (x d q a m : ℕ)
    (hK : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ) (Q : ℝ), 2 ≤ Q →
      (∀ A : ℝ, 0 < A → ∀ w : ℝ, Q ≤ w →
        ‖primeSumDev q χ n₀ w‖ ≤ Cf A * w / Real.log w ^ A) →
      ∀ X : ℕ, Real.exp (Real.log Q ^ (1 + ε / 8)) ≤ X → 1 ≤ Real.log X →
        ‖∑ n ∈ Finset.Icc 1 X, twistedMoebius q χ n₀ n‖ ≤
          K * X * Real.log Q ^ (J + 1) / Real.log X ^ (J + 1))
    (hCf : ∀ A : ℝ, 0 < A → ∀ w : ℝ, 2 ≤ w →
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ),
        1 ≤ q → 1 ≤ n₀ → (q : ℝ) ≤ Real.log w ^ (2 * C) →
        (ArithmeticFunction.cardDistinctFactors n₀ : ℝ) ≤
          Real.exp (Real.log w ^ (1 - ε / 4)) →
        ‖primeSumDev q χ n₀ w‖ ≤ Cf A * w / Real.log w ^ A)
    (hC : 1 ≤ C) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hL512 : 512 ≤ L)
    (hL8 : (2 : ℝ) ^ (1 / (ε / 8)) ≤ L) (hL2 : (2 : ℝ) ^ (1 / (ε / 2)) ≤ L)
    (hd1 : 1 ≤ d) (hdq : d ≤ q) (hm : 1 ≤ m) (hcop : Nat.Coprime a (q / d)) [NeZero (q / d)]
    (hqC : (q : ℝ) ≤ L ^ C) (hωd : (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤ 2 * L)
    (hω : (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤ Real.exp (L ^ (1 - ε)))
    (hX0 : (0 : ℝ) < ((x / d : ℕ) : ℝ)) (hlogX : L / 2 ≤ Real.log ((x / d : ℕ) : ℝ)) :
    |moebiusAP (x / d) (q / d) a (d * m)| ≤
      K * ((x / d : ℕ) : ℝ) * (L ^ (1 - ε / 4)) ^ (J + 1) /
        Real.log ((x / d : ℕ) : ℝ) ^ (J + 1) := by
  have hL1 : 1 ≤ L := by linarith
  have hθ0 : 0 < 1 - ε / 4 := by linarith
  have hLθ : 1 ≤ L ^ (1 - ε / 4) := Real.one_le_rpow hL1 hθ0.le
  have hQ2 : (2 : ℝ) ≤ Real.exp (L ^ (1 - ε / 4)) := by
    have := Real.add_one_le_exp (L ^ (1 - ε / 4))
    linarith
  have hlogQ : Real.log (Real.exp (L ^ (1 - ε / 4))) = L ^ (1 - ε / 4) := Real.log_exp _
  have hq₁ : 1 ≤ q / d := Nat.div_pos hdq hd1
  have hdm1 : 1 ≤ d * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hdev : ∀ χ : DirichletCharacter ℂ (q / d), ∀ A' : ℝ, 0 < A' → ∀ w : ℝ,
      Real.exp (L ^ (1 - ε / 4)) ≤ w →
      ‖primeSumDev (q / d) χ (d * m) w‖ ≤ Cf A' * w / Real.log w ^ A' := by
    intro χ A' hA' w hw
    have hlw : L ^ (1 - ε / 4) ≤ Real.log w := by
      rw [← hlogQ]
      exact Real.log_le_log (Real.exp_pos _) hw
    exact hCf A' hA' w (hQ2.trans hw) (q / d) χ (d * m) hq₁ hdm1
      (modulus_ok L C ε w (q / d) q hL1 (by linarith) hε2 (Nat.div_le_self _ _) hqC hlw)
      (omega_ok L ε w d m hε hε2 hL512 hL2 (by omega) (by omega) hωd hω hlw)
  have hXQ : Real.exp (Real.log (Real.exp (L ^ (1 - ε / 4))) ^ (1 + ε / 8)) ≤
      ((x / d : ℕ) : ℝ) := by
    rw [hlogQ]
    exact range_ok L ε _ hε hL1 hL8 hX0 hlogX
  have hlX1 : 1 ≤ Real.log ((x / d : ℕ) : ℝ) := by linarith
  have hB : ∀ χ : DirichletCharacter ℂ (q / d),
      ‖∑ r ∈ Finset.Icc 1 (x / d),
          (if Nat.Coprime r (d * m) then (ArithmeticFunction.moebius r : ℂ) else 0) * χ r‖ ≤
        K * ((x / d : ℕ) : ℝ) * (L ^ (1 - ε / 4)) ^ (J + 1) /
          Real.log ((x / d : ℕ) : ℝ) ^ (J + 1) := by
    intro χ
    rw [← sum_twistedMoebius, ← hlogQ]
    exact hK (q / d) χ (d * m) _ hQ2 (hdev χ) (x / d) hXQ hlX1
  have hcls := norm_sum_class_le (q / d) a hcop (Finset.Icc 1 (x / d)) _ _ hB
  rw [← moebiusAP_cast, Complex.norm_real, Real.norm_eq_abs] at hcls
  exact hcls

/-- **Corollary 13.4 from Theorem 13.2 and the prime input** (the intermediate
endpoint). The frozen `corollary13_4_obligation` (Brief 66), proved as stated
from `theorem13_2_obligation` and `primeInputForThm13_2`.

**Conditional**, on both hypotheses. `primeInputForThm13_2` is proved from
Siegel–Walfisz in `primeInputForThm13_2_of_siegelWalfisz`; the final endpoint
is `corollary13_4_of_theorem13_2`. This intermediate form is not the final one.

**Route: the book's proof** (book page 135).
- Reduce through `d = (a, q)` (`abs_moebiusAP_le`).
- Expand the class `r ≡ a/d (mod q/d)` in characters (`norm_sum_class_le`).
- Apply Theorem 13.2 to `f = 1_{(n,dm)=1} μ χ` (`twistedMoebius_sum_le`),
  with `κ = −1_{χ=χ₀}` and `k = 1`.
- Feed (13.1) from the prime input at every `w ⩾ Q` (`primeInput_all_scales`).

**Parameters**, for the target `A, C ⩾ 1`, `0 < ε ⩽ 1/2`:
- `log Q = (log x)^θ` with `θ = 1 − ε/4`;
- the prime input at `M = 2C`, `δ = ε/4`;
- Theorem 13.2 at `ε′ = ε/8` and `J = ⌈4A/ε⌉`.

These differ from the book's (it takes `log Q` from `q` and `ω(m)` directly);
the formal choice makes every range check a monotone inequality in `log x`.
The book's check is at `x`, while Theorem 13.2 is applied at `x/d`; here
`log⌊x/d⌋ ⩾ (log x)/2` is proved (`half_log_le_log_div`). Constant:
`2^{J+1} K + 1`, with `K` from Theorem 13.2. Threshold:
`log x ⩾ max(512, (8C)², 2^{8/ε}, 2^{4/ε})`.

Not the Sophie Germain conjecture and not evidence for it. -/
theorem corollary13_4_of_theorem13_2_and_primeInput
    (h₁ : theorem13_2_obligation) (h₂ : primeInputForThm13_2) :
    SmallConductor.corollary13_4_obligation := by
  intro A C ε hA hC hε hε2
  obtain ⟨Cf, hCf⟩ := primeInput_all_scales h₂ (2 * C) (ε / 4) (by linarith) (by linarith)
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌈4 * A / ε⌉₊ := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by
    rw [hJdef]
    exact Nat.ceil_pos.mpr (by positivity)
  have hJA : 4 * A / ε ≤ J := by
    rw [hJdef]
    exact Nat.le_ceil _
  obtain ⟨K, hK0, hK⟩ := twistedMoebius_sum_le h₁ (ε / 8) J Cf (by linarith) hJ1
  obtain ⟨Ls, hLsdef⟩ : ∃ Ls : ℝ, Ls = max (max 512 ((8 * C) ^ 2))
      (max ((2 : ℝ) ^ (1 / (ε / 8))) ((2 : ℝ) ^ (1 / (ε / 2)))) := ⟨_, rfl⟩
  refine ⟨K * 2 ^ (J + 1) + 1, by positivity, ⌈Real.exp Ls⌉₊, ?_⟩
  intro x hx q a m hq hqC hm hω
  have hxe : Real.exp Ls ≤ (x : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hx)
  have hx0 : (0 : ℝ) < x := (Real.exp_pos _).trans_le hxe
  have hLs : Ls ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  rw [hLsdef] at hLs
  have hL512 : 512 ≤ Real.log x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLs
  have hL8C : (8 * C) ^ 2 ≤ Real.log x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLs
  have hL8 : (2 : ℝ) ^ (1 / (ε / 8)) ≤ Real.log x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLs
  have hL2 : (2 : ℝ) ^ (1 / (ε / 2)) ≤ Real.log x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLs
  change |moebiusAP x q a m| ≤ _
  refine (abs_moebiusAP_le x q a m hq).trans ?_
  have hd1 : 1 ≤ Nat.gcd a q := Nat.gcd_pos_of_pos_right _ hq
  have hdq : Nat.gcd a q ≤ q := Nat.gcd_le_right _ hq
  have hcop : Nat.Coprime (a / Nat.gcd a q) (q / Nat.gcd a q) :=
    Nat.coprime_div_gcd_div_gcd hd1
  have : NeZero (q / Nat.gcd a q) := ⟨by have := Nat.div_pos hdq hd1; omega⟩
  obtain ⟨hdx, hX0, hlogX⟩ := sizes_ok x (Nat.gcd a q) q C hC hx0 hL512 hL8C hd1 hdq hqC
  have hωd : (ArithmeticFunction.cardDistinctFactors (Nat.gcd a q) : ℝ) ≤ 2 * Real.log x :=
    SmallConductor.cardDistinctFactors_le_two_log _ x hd1 hdx
  refine (reduced_le K Cf J C ε (Real.log x) x (Nat.gcd a q) q (a / Nat.gcd a q) m hK hCf
    hC hε hε2 hL512 hL8 hL2 hd1 hdq hm hcop hqC hωd hω hX0 hlogX).trans ?_
  refine (saving_le K _ x (Real.log x) (1 - ε / 4) A J hK0 hX0.le
    (Nat.cast_le.mpr (Nat.div_le_self _ _)) (by linarith) hlogX
    (exponent_saving A ε J hε hJA)).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos (by linarith) A).le
  exact mul_le_mul_of_nonneg_right (by linarith) hx0.le

end MoebiusSide

section PartialSummation

/-! ## WS3 From `π(N; q, b)` to `θ(N; q, b)` by partial summation

Discrete partial summation, so that no integral of a step function is needed:
`θ(N) = π(N) log N − Σ_{2⩽n<N} π(n) Δ_n` with `Δ_n = log(n+1) − log n`.
The logarithmic integral enters only through `li(n+1) − li(n)`, which lies
between `1/log(n+1)` and `1/log n`. -/

/-- `θ(N; q, b) = Σ_{p⩽N, p≡b (q)} log p`. -/
def thetaAP (N q b : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log p

/-- `Δ_n = log(n+1) − log n`. -/
def logStep (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1) - Real.log n

theorem primeCountAP_succ (N q b : ℕ) :
    (primeCountAP (N + 1) q b : ℝ) = primeCountAP N q b +
      (if (N + 1).Prime ∧ N + 1 ≡ b [MOD q] then 1 else 0) := by
  unfold primeCountAP
  rw [Finset.range_add_one (n := N + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
    push_cast
    ring
  · simp

theorem thetaAP_succ (N q b : ℕ) :
    thetaAP (N + 1) q b = thetaAP N q b +
      (if (N + 1).Prime ∧ N + 1 ≡ b [MOD q] then Real.log ((N : ℝ) + 1) else 0) := by
  unfold thetaAP
  rw [Finset.range_add_one (n := N + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]
    push_cast
    ring
  · simp

theorem primeCountAP_one (q b : ℕ) : primeCountAP 1 q b = 0 := by
  unfold primeCountAP
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have : p < 2 := Finset.mem_range.mp hp
  exact fun h => absurd h.1.two_le (by omega)

theorem thetaAP_one (q b : ℕ) : thetaAP 1 q b = 0 := by
  unfold thetaAP
  apply Finset.sum_eq_zero
  intro p hp
  have h := Finset.mem_filter.mp hp
  have : p < 2 := Finset.mem_range.mp h.1
  exact absurd h.2.1.two_le (by omega)

/-- **Partial summation**, exact:
`θ(N) = π(N) log N − Σ_{1⩽n<N} π(n) Δ_n` for `N ⩾ 1`. -/
theorem thetaAP_eq_abel_Ico_one (q b N : ℕ) (hN : 1 ≤ N) :
    thetaAP N q b = (primeCountAP N q b : ℝ) * Real.log N -
      ∑ n ∈ Finset.Ico 1 N, (primeCountAP n q b : ℝ) * logStep n := by
  induction N, hN using Nat.le_induction with
  | base => simp [thetaAP_one]
  | succ n hn ih =>
    rw [thetaAP_succ, ih, Finset.sum_Ico_succ_top hn, primeCountAP_succ]
    unfold logStep
    push_cast
    split_ifs <;> ring

/-- **Partial summation** with the vanishing `n = 1` term dropped:
`θ(N) = π(N) log N − Σ_{2⩽n<N} π(n) Δ_n`. -/
theorem thetaAP_eq_abel (q b N : ℕ) (hN : 1 ≤ N) :
    thetaAP N q b = (primeCountAP N q b : ℝ) * Real.log N -
      ∑ n ∈ Finset.Ico 2 N, (primeCountAP n q b : ℝ) * logStep n := by
  rw [thetaAP_eq_abel_Ico_one q b N hN]
  rcases Nat.lt_or_ge 1 N with h | h
  · rw [Finset.sum_eq_sum_Ico_succ_bot h, primeCountAP_one]
    simp
  · have : N = 1 := by omega
    subst this
    simp

/-- `0 ⩽ Δ_n ⩽ 1/n` for `n ⩾ 1`. -/
theorem logStep_bounds (n : ℕ) (hn : 1 ≤ n) : 0 ≤ logStep n ∧ logStep n ≤ 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold logStep
  constructor
  · linarith [Real.log_le_log hn0 (by linarith : (n : ℝ) ≤ n + 1)]
  · rw [← Real.log_div (by linarith) hn0.ne']
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / n)
    have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith

/-- `(log t)⁻¹` is continuous on `[a, b]` for `1 < a`. -/
theorem continuousOn_inv_log (a b : ℝ) (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.uIcc a b ∩ Set.Ici a) := by
  apply ContinuousOn.inv₀
  · exact Real.continuousOn_log.mono (fun t ht => by
      have := ht.2
      simp only [Set.mem_Ici] at this
      exact (by linarith : (0 : ℝ) < t).ne')
  · intro t ht
    have := ht.2
    simp only [Set.mem_Ici] at this
    exact (Real.log_pos (by linarith)).ne'

/-- `(log t)⁻¹` is interval-integrable on `[a, b]` for `1 < a ⩽ b`. -/
theorem intervalIntegrable_inv_log (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  have h := continuousOn_inv_log a b ha
  have hsub : Set.uIcc a b ⊆ Set.uIcc a b ∩ Set.Ici a := by
    intro t ht
    refine ⟨ht, ?_⟩
    rw [Set.uIcc_of_le hab] at ht
    exact ht.1
  exact h.mono hsub

/-- `li(n+1) − li(n) = ∫_n^{n+1} dt/log t` for `n ⩾ 2`. -/
theorem logIntegral_succ_sub (n : ℕ) (hn : 2 ≤ n) :
    logIntegral ((n : ℝ) + 1) - logIntegral n =
      ∫ t in (n : ℝ)..((n : ℝ) + 1), (Real.log t)⁻¹ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold logIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log 2 n (by norm_num) hn2)
    (intervalIntegrable_inv_log n (n + 1) (by linarith) (by linarith))]
  ring

/-- `1/log(n+1) ⩽ li(n+1) − li(n) ⩽ 1/log n` for `n ⩾ 2`. -/
theorem logIntegral_succ_sub_bounds (n : ℕ) (hn : 2 ≤ n) :
    (Real.log ((n : ℝ) + 1))⁻¹ ≤ logIntegral ((n : ℝ) + 1) - logIntegral n ∧
      logIntegral ((n : ℝ) + 1) - logIntegral n ≤ (Real.log n)⁻¹ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [logIntegral_succ_sub n hn]
  have hint := intervalIntegrable_inv_log n (n + 1) (by linarith) (by linarith)
  have hle : (n : ℝ) ≤ n + 1 := by linarith
  constructor
  · have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
      (fun t ht => by
        have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        exact inv_anti₀ hlogt (Real.log_le_log (by linarith [ht.1]) ht.2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  · have h := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
      (fun t ht => by
        have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
        exact inv_anti₀ hlogn (Real.log_le_log (by linarith) ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

/-- `0 ⩽ li(n) ⩽ 2n` for `n ⩾ 2`. -/
theorem logIntegral_bounds (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ logIntegral n ∧ logIntegral n ≤ 2 * n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold logIntegral
  have hint := intervalIntegrable_inv_log 2 n (by norm_num) hn2
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  constructor
  · exact intervalIntegral.integral_nonneg hn2 (fun t ht =>
      (inv_pos.mpr (Real.log_pos (by linarith [ht.1]))).le)
  · have h := intervalIntegral.integral_mono_on hn2 hint intervalIntegrable_const
      (fun t ht => inv_anti₀ (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have h2 : (Real.log 2)⁻¹ < 2 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    nlinarith

/-- The main term of partial summation applied to `li`. -/
def liAbel (N : ℕ) : ℝ :=
  logIntegral N * Real.log N - ∑ n ∈ Finset.Ico 2 N, logIntegral n * logStep n

/-- `liAbel N = Σ_{2⩽n<N} (li(n+1) − li(n)) log(n+1)`. -/
theorem liAbel_eq (N : ℕ) (hN : 2 ≤ N) :
    liAbel N = ∑ n ∈ Finset.Ico 2 N,
      (logIntegral ((n : ℝ) + 1) - logIntegral n) * Real.log ((n : ℝ) + 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    unfold liAbel logIntegral
    simp
  | succ n hn ih =>
    unfold liAbel at ih ⊢
    rw [Finset.sum_Ico_succ_top hn, Finset.sum_Ico_succ_top hn, ← ih]
    unfold logStep
    push_cast
    ring

/-- **The main term** — `|liAbel N − N| ⩽ 2 + 2 log N` for `N ⩾ 2`. -/
theorem abs_liAbel_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |liAbel N - N| ≤ 2 + 2 * Real.log N := by
  rw [liAbel_eq N hN]
  have hterm : ∀ n ∈ Finset.Ico 2 N,
      1 ≤ (logIntegral ((n : ℝ) + 1) - logIntegral n) * Real.log ((n : ℝ) + 1) ∧
      (logIntegral ((n : ℝ) + 1) - logIntegral n) * Real.log ((n : ℝ) + 1) ≤
        1 + 2 * (1 / (n : ℝ)) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    obtain ⟨hlo, hhi⟩ := logIntegral_succ_sub_bounds n hn2
    have hl1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hln : 0 < Real.log n := Real.log_pos (by linarith)
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlnge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2'
    obtain ⟨_, hstep⟩ := logStep_bounds n (by omega)
    unfold logStep at hstep
    constructor
    · have := mul_le_mul_of_nonneg_right hlo hl1.le
      rwa [inv_mul_cancel₀ hl1.ne'] at this
    · have h1 := mul_le_mul_of_nonneg_right hhi hl1.le
      have h2 : (Real.log n)⁻¹ * Real.log ((n : ℝ) + 1) =
          1 + (Real.log ((n : ℝ) + 1) - Real.log n) / Real.log n := by
        field_simp
        ring
      have h3 : (Real.log ((n : ℝ) + 1) - Real.log n) / Real.log n ≤ 2 * (1 / (n : ℝ)) := by
        rw [div_le_iff₀ hln]
        have h4 : 0 ≤ 1 / (n : ℝ) := by positivity
        nlinarith
      linarith
  have hcard : ((Finset.Ico 2 N).card : ℝ) = N - 2 := by
    rw [Nat.card_Ico]
    push_cast [hN]
    ring
  have hlow : (N : ℝ) - 2 ≤ ∑ n ∈ Finset.Ico 2 N,
      (logIntegral ((n : ℝ) + 1) - logIntegral n) * Real.log ((n : ℝ) + 1) := by
    rw [← hcard, ← nsmul_one, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun n hn => (hterm n hn).1)
  have hharm : ∑ n ∈ Finset.Ico 2 N, (1 / (n : ℝ)) ≤ 1 + Real.log N := by
    refine le_trans ?_ (SmallConductor.sum_Icc_inv_le_one_add_log N N le_rfl)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have := Finset.mem_Ico.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n _ _
      positivity
  have hhigh : ∑ n ∈ Finset.Ico 2 N,
      (logIntegral ((n : ℝ) + 1) - logIntegral n) * Real.log ((n : ℝ) + 1) ≤
        (N : ℝ) - 2 + 2 * (1 + Real.log N) := by
    calc _ ≤ ∑ n ∈ Finset.Ico 2 N, (1 + 2 * (1 / (n : ℝ))) :=
          Finset.sum_le_sum (fun n hn => (hterm n hn).2)
      _ = ((Finset.Ico 2 N).card : ℝ) + 2 * ∑ n ∈ Finset.Ico 2 N, (1 / (n : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          simp
      _ ≤ (N : ℝ) - 2 + 2 * (1 + Real.log N) := by
          rw [hcard]
          linarith
  rw [abs_le]
  constructor <;> linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)]

/-- The Siegel–Walfisz error `E(n) = π(n; q, b) − li(n)/φ(q)`. -/
def swError (n q b : ℕ) : ℝ := (primeCountAP n q b : ℝ) - logIntegral n / (Nat.totient q : ℝ)

/-- **Partial summation, split.** `θ(N) = liAbel(N)/φ(q) + R(N)` with
`R(N) = E(N) log N − Σ_{2⩽n<N} E(n) Δ_n`. -/
theorem thetaAP_eq_main_add (q b N : ℕ) (hN : 1 ≤ N) :
    thetaAP N q b = liAbel N / (Nat.totient q : ℝ) +
      (swError N q b * Real.log N -
        ∑ n ∈ Finset.Ico 2 N, swError n q b * logStep n) := by
  rw [thetaAP_eq_abel q b N hN]
  unfold liAbel swError
  rw [sub_div, Finset.sum_div]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [show ∑ n ∈ Finset.Ico 2 N, logIntegral n / (Nat.totient q : ℝ) * logStep n =
      ∑ n ∈ Finset.Ico 2 N, logIntegral n * logStep n / (Nat.totient q : ℝ) from
    Finset.sum_congr rfl (fun n _ => by ring)]
  ring

/-- `|E(n)| ⩽ 4n` for `n ⩾ 2`. -/
theorem abs_swError_le (n q b : ℕ) (hn : 2 ≤ n) : |swError n q b| ≤ 4 * n := by
  unfold swError
  have hπ : (primeCountAP n q b : ℝ) ≤ n + 1 := by
    have : primeCountAP n q b ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  obtain ⟨hli0, hli⟩ := logIntegral_bounds n hn
  have hφ : (1 : ℝ) ≤ Nat.totient q ∨ Nat.totient q = 0 := by
    rcases Nat.eq_zero_or_pos (Nat.totient q) with h | h
    · exact Or.inr h
    · left
      exact_mod_cast h
  have hdiv : 0 ≤ logIntegral n / (Nat.totient q : ℝ) ∧
      logIntegral n / (Nat.totient q : ℝ) ≤ 2 * n := by
    rcases hφ with h | h
    · exact ⟨div_nonneg hli0 (by linarith), (div_le_self hli0 h).trans hli⟩
    · rw [h]
      simp only [Nat.cast_zero, div_zero, le_refl, true_and]
      positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (primeCountAP n q b)]

end PartialSummation

section SWError

/-! ## WS3 The Siegel–Walfisz error after partial summation -/

/-- **The error sum, abstractly.** If `|E(n)| ⩽ 4n` always and
`|E(n)| ⩽ D n η` for `T ⩽ n ⩽ N`, then
`|E(N) log N − Σ_{2⩽n<N} E(n)Δ_n| ⩽ D N η log N + 4T + D N η`. -/
theorem abs_remainder_le (E : ℕ → ℝ) (N T : ℕ) (D η : ℝ) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hN : 1 ≤ N) (hTN : T ≤ N)
    (hsmall : ∀ n, 2 ≤ n → |E n| ≤ 4 * n)
    (hlarge : ∀ n, T ≤ n → n ≤ N → |E n| ≤ D * n * η) :
    |E N * Real.log N - ∑ n ∈ Finset.Ico 2 N, E n * logStep n| ≤
      D * N * η * Real.log N + 4 * T + D * N * η := by
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : |E N * Real.log N| ≤ D * N * η * Real.log N := by
    rw [abs_mul, abs_of_nonneg hlogN]
    exact mul_le_mul_of_nonneg_right (hlarge N hTN le_rfl) hlogN
  have hterm : ∀ n ∈ Finset.Ico 2 N, |E n * logStep n| ≤
      (if n < T then 4 else D * η) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Ico.mp hn).2.le
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨hs0, hs1⟩ := logStep_bounds n (by omega)
    rw [abs_mul, abs_of_nonneg hs0]
    have hEs : |E n| * logStep n ≤ |E n| * (1 / n) := mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
    split_ifs with hT
    · refine hEs.trans ?_
      rw [mul_one_div, div_le_iff₀ hn0]
      exact hsmall n hn2
    · refine hEs.trans ?_
      rw [mul_one_div, div_le_iff₀ hn0]
      have := hlarge n (not_lt.mp hT) hnN
      linarith
  have h2 : |∑ n ∈ Finset.Ico 2 N, E n * logStep n| ≤ 4 * T + D * N * η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc1 : (((Finset.Ico 2 N).filter (fun n => n < T)).card : ℝ) ≤ T := by
      have : ((Finset.Ico 2 N).filter (fun n => n < T)).card ≤ T := by
        calc _ ≤ (Finset.range T).card := Finset.card_le_card (fun n hn =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
          _ = T := Finset.card_range T
      exact_mod_cast this
    have hc2 : (((Finset.Ico 2 N).filter (fun n => ¬ n < T)).card : ℝ) ≤ N := by
      have : ((Finset.Ico 2 N).filter (fun n => ¬ n < T)).card ≤ N :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have hDη : 0 ≤ D * η := mul_nonneg hD hη
    nlinarith
  calc _ ≤ |E N * Real.log N| + |∑ n ∈ Finset.Ico 2 N, E n * logStep n| := abs_sub _ _
    _ ≤ _ := by linarith

/-- `log n ⩾ (log N)/2` gives `√(log n) ⩾ √(log N)/2`. -/
theorem half_sqrt_le_sqrt (L l : ℝ) (hL : 0 ≤ L) (hl : L / 2 ≤ l) :
    Real.sqrt L / 2 ≤ Real.sqrt l := by
  have h : (Real.sqrt L / 2) ^ 2 ≤ l := by
    rw [div_pow, Real.sq_sqrt hL]
    linarith
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (by positivity)] at this

/-- **Eventual inequality** (threshold `L ⩾ (4B)²`) — `L^B ⩽ e^{L/2}`. -/
theorem rpow_le_exp_half (L B : ℝ) (hB : 0 ≤ B) (hL : (4 * B) ^ 2 ≤ L) (hL0 : 0 < L) :
    L ^ B ≤ Real.exp (L / 2) := by
  have h := BVAssembly.rpow_le_exp_sqrt_half (B / 2) (L ^ 2) (by positivity) (by positivity)
    (by
      rw [Real.sqrt_sq hL0.le]
      have := Real.sqrt_le_sqrt hL
      rw [Real.sqrt_sq (by positivity)] at this
      linarith)
  rw [Real.sqrt_sq hL0.le, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le] at h
  convert h using 2
  push_cast
  ring

/-- **Eventual inequality** (threshold `c²L ⩾ (8n)⁴`) —
`(c²)^n L^n ⩽ e^{(c/2)√L}`. -/
theorem rpow_le_exp_mul_sqrt (L n c : ℝ) (hn : 0 ≤ n) (hc : 0 < c) (hL0 : 0 < L)
    (hL : (8 * n) ^ 4 ≤ c ^ 2 * L) :
    (c ^ 2) ^ n * L ^ n ≤ Real.exp (c / 2 * Real.sqrt L) := by
  have ht : 0 < c ^ 2 * L := by positivity
  have h := BVAssembly.rpow_le_exp_sqrt_half n (c ^ 2 * L) hn ht
    (BVAssembly.le_sqrt_sqrt_of_pow_four_le n _ hn hL)
  rw [Real.mul_rpow (by positivity) hL0.le] at h
  have hs : Real.sqrt (c ^ 2 * L) = c * Real.sqrt L := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  rw [hs] at h
  convert h using 2
  ring

/-- **The error at `n ∈ [√N, N]`.** If Siegel–Walfisz holds at exponent
`M + 1` beyond `x₀`, `√N ⩾ x₀`, `L = log N ⩾ 2^{M+1}` and `q ⩽ L^M`, then
`|E(n)| ⩽ C n e^{−(c/2)√L}` for `√N ⩽ n ⩽ N`. -/
theorem swError_large (Csw c M L : ℝ) (x₀ N q b n : ℕ) (hCsw : 0 < Csw) (hM : 0 < M)
    (hsw : ∀ x : ℕ, x₀ ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (M + 1) →
      Nat.Coprime a q →
        |(primeCountAP x q a : ℝ) - logIntegral x / (Nat.totient q : ℝ)| ≤
          Csw * x * Real.exp (-c * Real.sqrt (Real.log x)))
    (hc : 0 < c) (hq : 1 ≤ q) (hbq : Nat.Coprime b q) (hN0 : (0 : ℝ) < N)
    (_hLdef : L = Real.log N) (hLM : (2 : ℝ) ^ (M + 1) ≤ L) (hqM : (q : ℝ) ≤ L ^ M)
    (hsqN : Real.sqrt N = Real.exp (L / 2)) (hsqx : (x₀ : ℝ) ≤ Real.sqrt N)
    (hsq1 : 1 ≤ Real.sqrt N) (hnsq : Real.sqrt N ≤ n) :
    |swError n q b| ≤ Csw * n * Real.exp (-(c / 2 * Real.sqrt L)) := by
  have h2M : (2 : ℝ) ^ M ≤ 2 ^ (M + 1) / 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) M]
  have h2M0 : (0 : ℝ) < 2 ^ M := Real.rpow_pos_of_pos (by norm_num) M
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by linarith) hnsq
  have hx₀n : x₀ ≤ n := by
    have : (x₀ : ℝ) ≤ n := hsqx.trans hnsq
    exact_mod_cast this
  have hlogn : L / 2 ≤ Real.log n := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hN0) hnsq
    rw [hsqN, Real.log_exp] at h1
    exact h1
  have hlogn0 : 0 < Real.log n := by linarith
  have hqn : (q : ℝ) ≤ Real.log n ^ (M + 1) := by
    have h1 : L ^ M ≤ (2 * Real.log n) ^ M := Real.rpow_le_rpow hL0.le (by linarith) hM.le
    have h2 : (2 * Real.log n) ^ M = 2 ^ M * Real.log n ^ M :=
      Real.mul_rpow (by norm_num) hlogn0.le
    have h3 : (2 : ℝ) ^ M ≤ Real.log n := by linarith
    have h4 : Real.log n ^ (M + 1) = Real.log n * Real.log n ^ M := by
      rw [Real.rpow_add hlogn0, Real.rpow_one, mul_comm]
    have h5 : 2 ^ M * Real.log n ^ M ≤ Real.log n * Real.log n ^ M :=
      mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hlogn0.le _)
    rw [h4]
    linarith
  have hsw' := hsw n hx₀n q b hq hqn hbq
  have hsq : Real.sqrt L / 2 ≤ Real.sqrt (Real.log n) := half_sqrt_le_sqrt L _ hL0.le hlogn
  have hexp : Real.exp (-c * Real.sqrt (Real.log n)) ≤ Real.exp (-(c / 2 * Real.sqrt L)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsq hc.le
    linarith
  unfold swError
  exact hsw'.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- **The remainder, numerically.** With `P = L^B ⩽ s = √N`, `s ⩾ 4`,
`T ⩽ s + 1`, `L ⩾ 1` and `L P η ⩽ κ`:
`C N η L + 4T + C N η ⩽ (2Cκ + 5) N/P`. -/
theorem remainder_total_le (Csw N L P T η κ s : ℝ) (hCsw : 0 ≤ Csw) (hP : 0 < P)
    (hL1 : 1 ≤ L) (hη : 0 ≤ η) (hPs : P ≤ s) (hs : s * s = N) (hs4 : 4 ≤ s)
    (hT : T ≤ s + 1) (hκ : L * P * η ≤ κ) :
    Csw * N * η * L + 4 * T + Csw * N * η ≤ (2 * Csw * κ + 5) * N / P := by
  have hs0 : 0 ≤ s := by linarith
  have hN0 : 0 ≤ N := by rw [← hs]; positivity
  rw [le_div_iff₀ hP]
  have h1 : Csw * N * η * L * P ≤ Csw * N * κ := by
    have := mul_le_mul_of_nonneg_left hκ (mul_nonneg hCsw hN0)
    calc Csw * N * η * L * P = Csw * N * (L * P * η) := by ring
      _ ≤ Csw * N * κ := this
  have h2 : Csw * N * η * P ≤ Csw * N * η * L * P := by
    have h0 : 0 ≤ Csw * N * η * P := by positivity
    have := mul_le_mul_of_nonneg_left hL1 h0
    calc Csw * N * η * P = Csw * N * η * P * 1 := by ring
      _ ≤ Csw * N * η * P * L := this
      _ = Csw * N * η * L * P := by ring
  have h3 : 4 * T * P ≤ 4 * (s + 1) * s := by
    have hT0 : 4 * T * P ≤ 4 * (s + 1) * P :=
      mul_le_mul_of_nonneg_right (by linarith) hP.le
    have : 4 * (s + 1) * P ≤ 4 * (s + 1) * s := mul_le_mul_of_nonneg_left hPs (by linarith)
    linarith
  have h4 : 4 * s ≤ s * s := mul_le_mul_of_nonneg_right hs4 hs0
  have h5 : 4 * (s + 1) * s = 4 * (s * s) + 4 * s := by ring
  calc (Csw * N * η * L + 4 * T + Csw * N * η) * P
      = Csw * N * η * L * P + 4 * T * P + Csw * N * η * P := by ring
    _ ≤ Csw * N * κ + (4 * (s * s) + 4 * s) + Csw * N * κ := by linarith
    _ ≤ (2 * Csw * κ + 5) * N := by rw [← hs]; nlinarith

/-- `L^{B+1} e^{−(c/2)√L} ⩽ 1/(c²)^{B+1}` once `c²L ⩾ (8(B+1))⁴`. -/
theorem rpow_mul_exp_le (L B c : ℝ) (hB : 0 ≤ B) (hc : 0 < c) (hL0 : 0 < L)
    (hL : (8 * (B + 1)) ^ 4 ≤ c ^ 2 * L) :
    L * L ^ B * Real.exp (-(c / 2 * Real.sqrt L)) ≤ 1 / (c ^ 2) ^ (B + 1) := by
  have hEV := rpow_le_exp_mul_sqrt L (B + 1) c (by linarith) hc hL0 hL
  have hc2pos : 0 < (c ^ 2) ^ (B + 1) := Real.rpow_pos_of_pos (by positivity) _
  have hLB1 : L ^ (B + 1) = L * L ^ B := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
  have e1 : Real.exp (c / 2 * Real.sqrt L) * Real.exp (-(c / 2 * Real.sqrt L)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hηnn := (Real.exp_pos (-(c / 2 * Real.sqrt L))).le
  have h1 : (c ^ 2) ^ (B + 1) * L ^ (B + 1) * Real.exp (-(c / 2 * Real.sqrt L)) ≤ 1 := by
    calc _ ≤ Real.exp (c / 2 * Real.sqrt L) * Real.exp (-(c / 2 * Real.sqrt L)) :=
          mul_le_mul_of_nonneg_right hEV hηnn
      _ = 1 := e1
  rw [le_div_iff₀ hc2pos, ← hLB1]
  linarith [mul_comm ((c ^ 2) ^ (B + 1)) (L ^ (B + 1))]

/-- **The θ error from Siegel–Walfisz.** For every `M, B > 0` there are `K`
and `N₁` with `|θ(N; q, b) − liAbel(N)/φ(q)| ⩽ K N/(log N)^B` for `N ⩾ N₁`,
`1 ⩽ q ⩽ (log N)^M` and `(b, q) = 1`. Siegel–Walfisz is applied at exponent
`M + 1` to every `n ∈ [√N, N]`, where `q ⩽ (log n)^{M+1}`; below `√N` the
trivial bound `|E(n)| ⩽ 4n` is used. -/
theorem theta_bound (h : siegelWalfisz_obligation) (M B : ℝ) (hM : 0 < M) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ q b : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log N ^ M → Nat.Coprime b q →
        |thetaAP N q b - liAbel N / (Nat.totient q : ℝ)| ≤ K * N / Real.log N ^ B := by
  obtain ⟨Csw, c, hCsw, hc, x₀, hsw⟩ := h (M + 1) (by linarith)
  obtain ⟨Lth, hLth⟩ : ∃ Lth : ℝ, Lth = max (max ((2 : ℝ) ^ (M + 1)) ((4 * B) ^ 2))
      (max ((8 * (B + 1)) ^ 4 / c ^ 2) (2 * Real.log (max (x₀ : ℝ) 4))) := ⟨_, rfl⟩
  refine ⟨2 * Csw * (1 / (c ^ 2) ^ (B + 1)) + 5, ⌈Real.exp Lth⌉₊, ?_⟩
  intro N hN q b hq hqM hbq
  have hNe : Real.exp Lth ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := (Real.exp_pos _).trans_le hNe
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log N := ⟨_, rfl⟩
  have hLL : Lth ≤ L := by rw [hLdef]; exact (Real.le_log_iff_exp_le hN0).mpr hNe
  rw [hLth] at hLL
  have hLM : (2 : ℝ) ^ (M + 1) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL
  have hLB : (4 * B) ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL
  have hLc : (8 * (B + 1)) ^ 4 / c ^ 2 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL
  have hLx : 2 * Real.log (max (x₀ : ℝ) 4) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLL
  have h2M : (2 : ℝ) ≤ 2 ^ (M + 1) := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ (M + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hL0 : 0 < L := by linarith
  rw [← hLdef] at hqM ⊢
  have hsqN : Real.sqrt N = Real.exp (L / 2) := by
    rw [show (N : ℝ) = Real.exp L by rw [hLdef, Real.exp_log hN0]]
    exact BVAssembly.sqrt_exp_eq L
  have hsqx : max (x₀ : ℝ) 4 ≤ Real.sqrt N := by
    rw [hsqN]
    have hpos : 0 < max (x₀ : ℝ) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    calc max (x₀ : ℝ) 4 = Real.exp (Real.log (max (x₀ : ℝ) 4)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by linarith)
  have hsq4 : 4 ≤ Real.sqrt N := (le_max_right _ _).trans hsqx
  have hNsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hTle : (⌈Real.sqrt N⌉₊ : ℝ) ≤ Real.sqrt N + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hTN : ⌈Real.sqrt N⌉₊ ≤ N := by
    apply Nat.ceil_le.mpr
    nlinarith
  have hlarge : ∀ n, ⌈Real.sqrt N⌉₊ ≤ n → n ≤ N →
      |swError n q b| ≤ Csw * n * Real.exp (-(c / 2 * Real.sqrt L)) := by
    intro n hTn _
    exact swError_large Csw c M L x₀ N q b n hCsw hM hsw hc hq hbq hN0 hLdef hLM hqM hsqN
      ((le_max_left _ _).trans hsqx) (by linarith)
      ((Nat.le_ceil _).trans (by exact_mod_cast hTn))
  have hrem := abs_remainder_le (fun n => swError n q b) N ⌈Real.sqrt N⌉₊ Csw _ hCsw.le
    (Real.exp_pos _).le hN1 hTN (fun n hn => abs_swError_le n q b hn) hlarge
  rw [thetaAP_eq_main_add q b N hN1, add_sub_cancel_left]
  refine hrem.trans ?_
  rw [← hLdef]
  have hc2 : (8 * (B + 1)) ^ 4 ≤ c ^ 2 * L := by
    rw [div_le_iff₀ (by positivity)] at hLc
    linarith
  exact remainder_total_le Csw N L (L ^ B) _ _ _ (Real.sqrt N) hCsw.le
    (Real.rpow_pos_of_pos hL0 B) (by linarith) (Real.exp_pos _).le
    (hsqN ▸ rpow_le_exp_half L B hB.le hLB hL0) hNsq hsq4 hTle
    (rpow_mul_exp_le L B c hB.le hc hL0 hc2)

end SWError

section CharacterPrimeSum

/-! ## WS3 Characters: `Σ_{p⩽N} χ(p) log p = 1_{χ=χ₀} N + O(N/(log N)^A)` -/

/-- `Σ_{p⩽N} χ(p) log p`. -/
def primeCharSum (q : ℕ) (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, χ p * (Real.log p : ℂ)

/-- Splitting by the class of `p` mod `q`:
`Σ_{p⩽N} χ(p) log p = Σ_{b<q} χ(b) θ(N; q, b)`. -/
theorem primeCharSum_eq_sum_classes (q : ℕ) (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q)
    (N : ℕ) :
    primeCharSum q χ N = ∑ b ∈ Finset.range q, χ b * (thetaAP N q b : ℂ) := by
  unfold primeCharSum thetaAP
  have hfib : ∀ b ∈ Finset.range q,
      (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p ≡ b [MOD q]) =
        ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => p % q = b) := by
    intro b hb
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p _
    have hbq : b % q = b := Nat.mod_eq_of_lt (Finset.mem_range.mp hb)
    unfold Nat.ModEq
    rw [hbq]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p % q) (t := Finset.range q)
    (fun p _ => Finset.mem_range.mpr (Nat.mod_lt p (by omega)))]
  apply Finset.sum_congr rfl
  intro b hb
  rw [hfib b hb]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpb : p % q = b := (Finset.mem_filter.mp hp).2
  have hcast : ((p : ℕ) : ZMod q) = ((b : ℕ) : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [← hpb, Nat.mod_mod]
  rw [hcast]

/-- `Σ_{b<q} χ(b) = 1_{χ=χ₀} φ(q)`. -/
theorem sum_range_char (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ b ∈ Finset.range q, χ b = if χ = 1 then (q.totient : ℂ) else 0 := by
  split_ifs with hχ
  · subst hχ
    have h1 : ∀ b ∈ Finset.range q, (1 : DirichletCharacter ℂ q) b =
        if Nat.Coprime b q then 1 else 0 := by
      intro b _
      split_ifs with hb
      · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime b q).mpr hb)
      · exact MulChar.map_nonunit _ (fun hu => hb ((ZMod.isUnit_iff_coprime b q).mp hu))
    rw [Finset.sum_congr rfl h1, Finset.sum_boole, Nat.totient_eq_card_coprime]
    congr 2
    apply Finset.filter_congr
    intro b _
    exact Nat.coprime_comm
  · have hsum : ∑ b ∈ Finset.range q, χ b = ∑ a : ZMod q, χ a := by
      apply Finset.sum_nbij' (fun b : ℕ => (b : ZMod q)) (fun a : ZMod q => a.val)
      · intro b _
        exact Finset.mem_univ _
      · intro a _
        exact Finset.mem_range.mpr (ZMod.val_lt a)
      · intro b hb
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
      · intro a _
        simp
      · intro b _
        rfl
    rw [hsum]
    exact MulChar.sum_eq_zero_of_ne_one hχ

/-- **Eventual inequality** (threshold `L ⩾ max(3, (4(A+1))²)`) —
`(2 + 2L) L^A ⩽ e^L`. -/
theorem two_add_two_mul_le (L A : ℝ) (hA : 0 ≤ A) (hL3 : 3 ≤ L)
    (hLA : (4 * (A + 1)) ^ 2 ≤ L) : (2 + 2 * L) * L ^ A ≤ Real.exp L := by
  have hL0 : 0 < L := by linarith
  have h1 := rpow_le_exp_half L (A + 1) (by linarith) hLA hL0
  have hLA1 : L ^ (A + 1) = L * L ^ A := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
  have hpos : 0 ≤ L ^ A := Real.rpow_nonneg hL0.le A
  have h2 : (2 + 2 * L) * L ^ A ≤ 4 * (L * L ^ A) := by nlinarith
  have h16 : (16 : ℝ) ≤ L := by nlinarith
  have h4 : (4 : ℝ) ≤ Real.exp (L / 2) := by
    have := Real.add_one_le_exp (L / 2)
    linarith
  have h5 : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by
    rw [← Real.exp_add, add_halves]
  have h6 : 0 ≤ Real.exp (L / 2) := (Real.exp_pos _).le
  rw [h5]
  rw [hLA1] at h1
  nlinarith

/-- **The character sum in `N`, from θ.** For every `M, A > 0` there are `K`
and `N₁` with `‖Σ_{p⩽N} χ(p) log p − 1_{χ=χ₀} N‖ ⩽ K N/(log N)^A` for
`N ⩾ N₁`, `1 ⩽ q ⩽ (log N)^M` and every `χ` mod `q`. -/
theorem primeCharSum_bound (h : siegelWalfisz_obligation) (M A : ℝ) (hM : 0 < M)
    (hA : 0 < A) :
    ∃ K : ℝ, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q →
      (q : ℝ) ≤ Real.log N ^ M →
        ‖primeCharSum q χ N - (if χ = 1 then (N : ℂ) else 0)‖ ≤ K * N / Real.log N ^ A := by
  obtain ⟨Kθ, Nθ, hθ⟩ := theta_bound h M (A + M) hM (by linarith)
  obtain ⟨Lth, hLth⟩ : ∃ Lth : ℝ, Lth = max 3 ((4 * (A + 1)) ^ 2) := ⟨_, rfl⟩
  refine ⟨max Kθ 0 + 1, max Nθ ⌈Real.exp Lth⌉₊, ?_⟩
  intro N hN q χ hq hqM
  have : NeZero q := ⟨by omega⟩
  have hNe : Real.exp Lth ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hN0 : (0 : ℝ) < N := (Real.exp_pos _).trans_le hNe
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log N := ⟨_, rfl⟩
  have hLL : Lth ≤ L := by rw [hLdef]; exact (Real.le_log_iff_exp_le hN0).mpr hNe
  rw [hLth] at hLL
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hLL
  have hLA : (4 * (A + 1)) ^ 2 ≤ L := (le_max_right _ _).trans hLL
  have hL0 : 0 < L := by linarith
  have hN2 : 2 ≤ N := by
    have h1 : (2 : ℝ) ≤ N := by
      have := Real.add_one_le_exp Lth
      linarith [(le_max_left _ _ : (3 : ℝ) ≤ max 3 ((4 * (A + 1)) ^ 2)), hLth ▸ hLL]
    exact_mod_cast h1
  rw [← hLdef] at hqM ⊢
  have hφ0 : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLMpos : 0 < L ^ M := Real.rpow_pos_of_pos hL0 M
  -- the classes
  have hsplit : primeCharSum q χ N - (if χ = 1 then (liAbel N : ℂ) else 0) =
      ∑ b ∈ Finset.range q, χ b * ((thetaAP N q b - liAbel N / (q.totient : ℝ) : ℝ) : ℂ) := by
    rw [primeCharSum_eq_sum_classes q hq χ N]
    have h1 : (if χ = 1 then (liAbel N : ℂ) else 0) =
        (liAbel N / (q.totient : ℝ) : ℂ) * ∑ b ∈ Finset.range q, χ b := by
      rw [sum_range_char q χ]
      split_ifs
      · have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0
        push_cast
        rw [div_mul_cancel₀ _ hφc]
      · simp
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    push_cast
    ring
  have hclass : ∀ b ∈ Finset.range q,
      ‖χ b * ((thetaAP N q b - liAbel N / (q.totient : ℝ) : ℝ) : ℂ)‖ ≤
        Kθ * N / L ^ (A + M) := by
    intro b _
    by_cases hb : Nat.Coprime b q
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hθ N ((le_max_left _ _).trans hN) q b hq (by rw [← hLdef]; exact hqM) hb
      rw [← hLdef] at h1
      exact (mul_le_of_le_one_left (abs_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans h1
    · have h0 : χ b = 0 := MulChar.map_nonunit _
        (fun hu => hb ((ZMod.isUnit_iff_coprime b q).mp hu))
      rw [h0, zero_mul, norm_zero]
      have := hθ N ((le_max_left _ _).trans hN) 1 0 le_rfl (by
        rw [← hLdef, Nat.cast_one]
        exact Real.one_le_rpow (by linarith) hM.le) (Nat.coprime_one_right 0)
      exact (abs_nonneg _).trans (hLdef ▸ this)
  have hsum : ‖∑ b ∈ Finset.range q,
      χ b * ((thetaAP N q b - liAbel N / (q.totient : ℝ) : ℝ) : ℂ)‖ ≤ Kθ * N / L ^ A := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hclass).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, Real.rpow_add hL0]
    have hKN : 0 ≤ Kθ * N / (L ^ A * L ^ M) := by
      have := hclass 0 (Finset.mem_range.mpr (by omega))
      exact (norm_nonneg _).trans (by rwa [Real.rpow_add hL0] at this)
    calc (q : ℝ) * (Kθ * N / (L ^ A * L ^ M)) ≤ L ^ M * (Kθ * N / (L ^ A * L ^ M)) :=
          mul_le_mul_of_nonneg_right hqM hKN
      _ = Kθ * N / L ^ A := by
          field_simp
  have hmain : ‖(if χ = 1 then (liAbel N : ℂ) else 0) - (if χ = 1 then (N : ℂ) else 0)‖ ≤
      2 + 2 * L := by
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hLdef]
      exact abs_liAbel_sub_le N hN2
    · simp
      linarith
  have hsmall : 2 + 2 * L ≤ N / L ^ A := by
    rw [le_div_iff₀ hLApos]
    have := two_add_two_mul_le L A hA.le hL3 hLA
    rw [hLdef, Real.exp_log hN0] at this
    rw [hLdef]
    exact this
  have htot : ‖primeCharSum q χ N - (if χ = 1 then (N : ℂ) else 0)‖ ≤
      Kθ * N / L ^ A + N / L ^ A := by
    have : primeCharSum q χ N - (if χ = 1 then (N : ℂ) else 0) =
        (primeCharSum q χ N - (if χ = 1 then (liAbel N : ℂ) else 0)) +
          ((if χ = 1 then (liAbel N : ℂ) else 0) - (if χ = 1 then (N : ℂ) else 0)) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [hsplit]
    linarith
  refine le_trans (le_of_eq (by congr 3)) (htot.trans ?_)
  have hNL : 0 ≤ (N : ℝ) / L ^ A := by positivity
  have hK : Kθ * N / L ^ A ≤ max Kθ 0 * N / L ^ A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le) hLApos.le
  calc Kθ * N / L ^ A + N / L ^ A ≤ max Kθ 0 * N / L ^ A + N / L ^ A := by linarith
    _ = (max Kθ 0 + 1) * N / L ^ A := by ring

end CharacterPrimeSum

section PrimeInputProof

/-! ## WS3 `primeInputForThm13_2` from Siegel–Walfisz -/

/-- Removing the primes dividing `n₀`: the sum over primes `p ⩽ N` coprime to
`n₀` is `Σ_{p⩽N} χ(p) log p` minus the sum over primes `p ⩽ N` dividing it. -/
theorem sum_coprime_primes_eq (q : ℕ) (χ : DirichletCharacter ℂ q) (N n₀ : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ Nat.Coprime p n₀),
        χ p * (Real.log p : ℂ) =
      primeCharSum q χ N - ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p => ¬ Nat.Coprime p n₀), χ p * (Real.log p : ℂ) := by
  unfold primeCharSum
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (N + 1)).filter Nat.Prime)
    (fun p => Nat.Coprime p n₀), add_sub_cancel_right]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hp, hc⟩
    exact ⟨⟨by omega, hp⟩, hc⟩
  · rintro ⟨⟨h1, hp⟩, hc⟩
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp, hc⟩

/-- The removed primes contribute at most `ω(n₀) log N`. -/
theorem norm_removed_le (q : ℕ) (χ : DirichletCharacter ℂ q) (N n₀ : ℕ) (hn₀ : 1 ≤ n₀) :
    ‖∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => ¬ Nat.Coprime p n₀),
        χ p * (Real.log p : ℂ)‖ ≤
      (ArithmeticFunction.cardDistinctFactors n₀ : ℝ) * Real.log N := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  have hsub : ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => ¬ Nat.Coprime p n₀) ⊆
      n₀.primeFactors := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨hp.1.2, (Nat.Prime.dvd_iff_not_coprime hp.1.2).mpr hp.2, by omega⟩
  have hterm : ∀ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p => ¬ Nat.Coprime p n₀), ‖χ p * (Real.log p : ℂ)‖ ≤ Real.log N := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.2.one_lt.le
    have hpN : (p : ℝ) ≤ N := by exact_mod_cast (by omega : p ≤ N)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp1)]
    calc ‖χ p‖ * Real.log p ≤ 1 * Real.log p :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (Real.log_nonneg hp1)
      _ ≤ Real.log N := by rw [one_mul]; exact Real.log_le_log (by linarith) hpN
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  have hN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hN

/-- **Eventual inequality** (threshold `L ⩾ max((4(A+1))², 2^{1/δ})`) —
`e^{L^{1−δ}} L ⩽ e^L / L^A`. -/
theorem omega_term_le (L A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hL0 : 0 < L)
    (hLA : (4 * (A + 1)) ^ 2 ≤ L) (hLδ : (2 : ℝ) ^ (1 / δ) ≤ L) :
    Real.exp (L ^ (1 - δ)) * L ≤ Real.exp L / L ^ A := by
  have h2 := two_le_rpow_of_le L δ hδ hLδ
  have hδpos : 0 < L ^ δ := Real.rpow_pos_of_pos hL0 δ
  have hsplit : L ^ (1 - δ) = L / L ^ δ := by
    rw [Real.rpow_sub hL0, Real.rpow_one]
  have hhalf : L ^ (1 - δ) ≤ L / 2 := by
    rw [hsplit]
    exact div_le_div_of_nonneg_left hL0.le (by norm_num) h2
  have hpow := rpow_le_exp_half L (A + 1) (by linarith) hLA hL0
  have hLA1 : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  rw [le_div_iff₀ hLApos]
  have e1 : Real.exp (L ^ (1 - δ)) ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr hhalf
  have e2 : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [e2]
  calc Real.exp (L ^ (1 - δ)) * L * L ^ A = Real.exp (L ^ (1 - δ)) * L ^ (A + 1) := by
        rw [hLA1]; ring
    _ ≤ Real.exp (L / 2) * Real.exp (L / 2) :=
        mul_le_mul e1 hpow (Real.rpow_nonneg hL0.le _) (Real.exp_pos _).le

/-- `N/(log N)^A ⩽ 2^A w/(log w)^A` when `N ⩽ w` and `log N ⩾ (log w)/2 > 0`. -/
theorem floor_ratio_le (N w L A : ℝ) (hA : 0 ≤ A) (hN0 : 0 ≤ N) (hNw : N ≤ w) (hL0 : 0 < L)
    (hlogN : L / 2 ≤ Real.log N) :
    N / Real.log N ^ A ≤ 2 ^ A * w / L ^ A := by
  have hhalf : 0 < L / 2 := by linarith
  have h1 : (L / 2) ^ A ≤ Real.log N ^ A := Real.rpow_le_rpow hhalf.le hlogN hA
  have h2 : (L / 2) ^ A = L ^ A / 2 ^ A := Real.div_rpow hL0.le (by norm_num) A
  have hpos : 0 < (L / 2) ^ A := Real.rpow_pos_of_pos hhalf A
  have h2A : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
  calc N / Real.log N ^ A ≤ N / (L / 2) ^ A := div_le_div_of_nonneg_left hN0 hpos h1
    _ ≤ w / (L / 2) ^ A := div_le_div_of_nonneg_right hNw hpos.le
    _ = 2 ^ A * w / L ^ A := by
        rw [h2]
        field_simp

/-- **From `w` to `N = ⌊w⌋₊`.** If `w = e^L` with `L ⩾ 2`, then `4 ⩽ w`,
`N ⩽ w < N + 1` and `log N ⩾ L/2`. -/
theorem floor_facts (w L : ℝ) (hwL : w = Real.exp L) (hL2 : 2 ≤ L) :
    4 ≤ w ∧ (⌊w⌋₊ : ℝ) ≤ w ∧ w < ⌊w⌋₊ + 1 ∧ L / 2 ≤ Real.log ⌊w⌋₊ := by
  have hw0 : 0 < w := by rw [hwL]; exact Real.exp_pos L
  have hw4 : 4 ≤ w := by
    rw [hwL]
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h7 : (7 : ℝ) ≤ Real.exp 2 := by nlinarith [Real.exp_one_gt_d9]
    linarith [Real.exp_le_exp.mpr hL2]
  have hNw : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le hw0.le
  have hwN : w < ⌊w⌋₊ + 1 := Nat.lt_floor_add_one w
  refine ⟨hw4, hNw, hwN, ?_⟩
  have h1 : w / 2 ≤ ⌊w⌋₊ := by linarith
  have h2 : Real.log (w / 2) ≤ Real.log ⌊w⌋₊ := Real.log_le_log (by linarith) h1
  have hlw : Real.log w = L := by rw [hwL, Real.log_exp]
  rw [Real.log_div hw0.ne' (by norm_num), hlw] at h2
  have h3 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  linarith

/-- **The modulus at the floor.** If `q ⩽ L^M`, `ℓ ⩾ L/2` and
`L ⩾ 2^{M+1}`, then `q ⩽ ℓ^{M+1}`. -/
theorem modulus_at_floor (q M L l : ℝ) (hM : 0 < M) (hL : L / 2 ≤ l)
    (hLM : (2 : ℝ) ^ (M + 1) ≤ L) (hqM : q ≤ L ^ M) : q ≤ l ^ (M + 1) := by
  have h2M : (2 : ℝ) ^ M ≤ 2 ^ (M + 1) / 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) M]
  have h2M0 : (0 : ℝ) < 2 ^ M := Real.rpow_pos_of_pos (by norm_num) M
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have h1 : L ^ M ≤ (2 * l) ^ M := Real.rpow_le_rpow hL0.le (by linarith) hM.le
  have h2 : (2 * l) ^ M = 2 ^ M * l ^ M := Real.mul_rpow (by norm_num) hl0.le
  have h3 : (2 : ℝ) ^ M ≤ l := by linarith
  have h4 : l ^ (M + 1) = l * l ^ M := by rw [Real.rpow_add hl0, Real.rpow_one, mul_comm]
  have h5 : 2 ^ M * l ^ M ≤ l * l ^ M := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hl0.le _)
  rw [h4]
  linarith

/-- **Assembly of norms.** `‖P − R − F_w‖ ⩽ a + b + 1` from `‖P − F_N‖ ⩽ a`,
`‖R‖ ⩽ b` and `‖F_N − F_w‖ ⩽ 1`. -/
theorem norm_three_le (P R FN Fw : ℂ) (a b : ℝ) (h1 : ‖P - FN‖ ≤ a) (h2 : ‖R‖ ≤ b)
    (h3 : ‖FN - Fw‖ ≤ 1) : ‖P - R - Fw‖ ≤ a + b + 1 := by
  have e : P - R - Fw = (P - FN) - R + (FN - Fw) := by ring
  rw [e]
  calc ‖(P - FN) - R + (FN - Fw)‖ ≤ ‖(P - FN) - R‖ + ‖FN - Fw‖ := norm_add_le _ _
    _ ≤ (‖P - FN‖ + ‖R‖) + ‖FN - Fw‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ a + b + 1 := by linarith

/-- The `1_{χ=χ₀}` terms at `N` and at `w` differ by at most `|N − w|`. -/
theorem norm_ite_sub_le (P : Prop) {i₁ : Decidable P} {i₂ : Decidable P} (N w : ℝ)
    (h : |N - w| ≤ 1) :
    ‖@ite ℂ P i₁ (N : ℂ) 0 - @ite ℂ P i₂ (w : ℂ) 0‖ ≤ 1 := by
  split_ifs
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h
  · simp

/-- The main term at `N` in the units of `w`:
`K N/(log N)^A ⩽ max(K,0) 2^A w/L^A`. -/
theorem main_rhs_le (K N w L A : ℝ) (hA : 0 ≤ A) (hN0 : 0 < N) (hNw : N ≤ w) (hL0 : 0 < L)
    (hlogN : L / 2 ≤ Real.log N) :
    K * N / Real.log N ^ A ≤ max K 0 * 2 ^ A * w / L ^ A := by
  have hlogN0 : 0 < Real.log N := by linarith
  have hr := floor_ratio_le N w L A hA hN0.le hNw hL0 hlogN
  have hr0 : 0 ≤ N / Real.log N ^ A := div_nonneg hN0.le (Real.rpow_nonneg hlogN0.le _)
  calc K * N / Real.log N ^ A = K * (N / Real.log N ^ A) := by ring
    _ ≤ max K 0 * (N / Real.log N ^ A) := mul_le_mul_of_nonneg_right (le_max_left _ _) hr0
    _ ≤ max K 0 * (2 ^ A * w / L ^ A) := mul_le_mul_of_nonneg_left hr (le_max_right _ _)
    _ = max K 0 * 2 ^ A * w / L ^ A := by ring

/-- `1 ⩽ e^L/L^A` once `L ⩾ (4(A+1))²`. -/
theorem one_le_exp_div (L A : ℝ) (hA : 0 ≤ A) (hL0 : 0 < L) (hLA : (4 * (A + 1)) ^ 2 ≤ L) :
    1 ≤ Real.exp L / L ^ A := by
  have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  rw [le_div_iff₀ hLApos, one_mul]
  have h16 : (4 * A) ^ 2 ≤ L := le_trans (by nlinarith) hLA
  exact (rpow_le_exp_half L A hA h16 hL0).trans (Real.exp_le_exp.mpr (by linarith))

/-- **WS3 closing: the prime input from Siegel–Walfisz.**

`siegelWalfisz_obligation → primeInputForThm13_2`: for every `M, δ, A > 0`,
`Σ_{p⩽w, (p,n₀)=1} χ(p) log p = 1_{χ=χ₀} w + O(w/(log w)^A)` uniformly in
`1 ⩽ q ⩽ (log w)^M`, `χ` mod `q` and `n₀ ⩾ 1` with
`ω(n₀) ⩽ exp((log w)^{1−δ})`.

The route is `theta_bound` (partial summation and Siegel–Walfisz at exponent
`M + 1` on `[√N, N]`), `primeCharSum_bound` (the classes `b mod q` and
orthogonality), then three elementary steps: `w → N = ⌊w⌋₊`
(`log N ⩾ (log w)/2`, `|N − w| ⩽ 1`), the modulus `q ⩽ (log N)^{M+1}`, and
removing the at most `ω(n₀)` primes dividing `n₀`, each of weight at most
`log w`; the condition on `ω(n₀)` makes that `O(w/(log w)^A)`.

**Conditional** on `siegelWalfisz_obligation`, which is not proved here. -/
theorem primeInputForThm13_2_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    primeInputForThm13_2 := by
  intro M δ A hM hδ hA
  obtain ⟨K, N₁, hK⟩ := primeCharSum_bound h (M + 1) A (by linarith) hA
  obtain ⟨Lth, hLth⟩ : ∃ Lth : ℝ, Lth = max (max 2 ((2 : ℝ) ^ (M + 1)))
      (max (Real.log ((N₁ : ℝ) + 1)) (max ((4 * (A + 1)) ^ 2) ((2 : ℝ) ^ (1 / δ)))) :=
    ⟨_, rfl⟩
  refine ⟨max K 0 * 2 ^ A + 2, Real.exp Lth, ?_⟩
  intro w hw q χ n₀ hq hn₀ hqM hω
  have hw0 : 0 < w := (Real.exp_pos _).trans_le hw
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log w := ⟨_, rfl⟩
  have hLL : Lth ≤ L := by rw [hLdef]; exact (Real.le_log_iff_exp_le hw0).mpr hw
  rw [hLth] at hLL
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL
  have hLM : (2 : ℝ) ^ (M + 1) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL
  have hLN : Real.log ((N₁ : ℝ) + 1) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL
  have hLA : (4 * (A + 1)) ^ 2 ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hLL
  have hLδ : (2 : ℝ) ^ (1 / δ) ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hLL
  have hL0 : 0 < L := by linarith
  rw [← hLdef] at hqM hω ⊢
  have hwL : w = Real.exp L := by rw [hLdef, Real.exp_log hw0]
  obtain ⟨hw4, hNw, hwN, hlogN⟩ := floor_facts w L hwL hL2
  have hN0 : (0 : ℝ) < ⌊w⌋₊ := by linarith
  have hlogN0 : 0 < Real.log ⌊w⌋₊ := by linarith
  have hN₁ : N₁ ≤ ⌊w⌋₊ := by
    have h1 : (N₁ : ℝ) + 1 ≤ w := by
      rw [hwL]
      calc (N₁ : ℝ) + 1 = Real.exp (Real.log ((N₁ : ℝ) + 1)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr hLN
    apply Nat.le_floor
    linarith
  have hqN : (q : ℝ) ≤ Real.log ⌊w⌋₊ ^ (M + 1) := modulus_at_floor q M L _ hM hlogN hLM hqM
  have hmain := (hK ⌊w⌋₊ hN₁ q χ hq hqN).trans
    (main_rhs_le K ⌊w⌋₊ w L A hA.le hN0 hNw hL0 hlogN)
  have hremoved := (norm_removed_le q χ ⌊w⌋₊ n₀ hn₀).trans
    ((mul_le_mul hω (by rw [hLdef]; exact Real.log_le_log hN0 hNw) hlogN0.le
      (Real.exp_pos _).le).trans (omega_term_le L A δ hA.le hδ hL0 hLA hLδ))
  rw [sum_coprime_primes_eq q χ ⌊w⌋₊ n₀]
  refine (norm_three_le _ _ _ _ _ _ hmain hremoved
    (norm_ite_sub_le _ _ _ (by rw [abs_le]; constructor <;> linarith))).trans ?_
  have hone := one_le_exp_div L A hA.le hL0 hLA
  rw [← hwL] at hremoved hone ⊢
  have htot : max K 0 * 2 ^ A * w / L ^ A + w / L ^ A + w / L ^ A =
      (max K 0 * 2 ^ A + 2) * w / L ^ A := by ring
  linarith

/-- **Final endpoint (Corollary 13.4).** Koukoulopoulos' Corollary 13.4
(GSM 203, book p. 135), the frozen Brief 66 statement
`corollary13_4_obligation`, proved from Theorem 13.2 (in the registered case
κ ∈ {0, −1}) and Siegel–Walfisz, following the book's proof.

**Conditional** on two named inputs, neither proved here:
`theorem13_2_obligation` (a mean-value theorem for multiplicative functions,
whose proof in the book uses Perron's formula and the analytic behaviour of
`ζ(s)` near `Re s = 1`) and `siegelWalfisz_obligation` (which rests on
Siegel's theorem, so no constant here is effective). Among the hypotheses,
Siegel–Walfisz is the only statement about the distribution of primes; this
is a statement about the hypotheses, not a claim that Theorem 13.2 is
elementary. `corollary13_4_obligation` is reduced, not discharged: it stays
registered and frozen. This is not the Sophie Germain conjecture and not
evidence for it; formalising a proof printed in a textbook is not new
mathematics. -/
theorem corollary13_4_of_theorem13_2 (h₁ : theorem13_2_obligation)
    (h₂ : siegelWalfisz_obligation) : SmallConductor.corollary13_4_obligation :=
  corollary13_4_of_theorem13_2_and_primeInput h₁ (primeInputForThm13_2_of_siegelWalfisz h₂)

open TypeI Vaughan in
/-- **Final endpoint (Bombieri–Vinogradov for Λ).** For every `A ⩾ 1` there
are `B`, `K > 0` and `x₀` with
`Σ_{q⩽Q} max_{y⩽x} max_{(a,q)=1} |Δ_Λ(y; q, a)| ⩽ K x/(log x)^A` for
`x ⩾ x₀` and `Q ⩽ √x/(log x)^B` — the composition of
`corollary13_4_of_theorem13_2` with Brief 66's
`bombieriVinogradov_of_corollary13_4` (so `B = A + 3`, as there).

**Conditional** on `theorem13_2_obligation` and `siegelWalfisz_obligation`,
neither proved here. Siegel–Walfisz rests on Siegel's theorem, so no
constant is effective. Siegel–Walfisz is the only hypothesis about the
distribution of primes; Theorem 13.2 is a mean-value theorem for
multiplicative functions whose proof in the book is analytic, and nothing
here claims otherwise. `corollary13_4_obligation` and
`smallConductorInput_obligation` are reduced, not discharged, and stay
frozen. This does not discharge `wellFactorableBV_obligation`,
`typeI_obligation` or any Chen-chain input; it is not the Sophie Germain
conjecture and not evidence for it; formalising a textbook proof is not new
mathematics. -/
theorem bombieriVinogradov_of_theorem13_2_and_siegelWalfisz
    (h₁ : theorem13_2_obligation) (h₂ : siegelWalfisz_obligation) :
    ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
          K * x / (Real.log x) ^ A :=
  SmallConductor.bombieriVinogradov_of_corollary13_4 (corollary13_4_of_theorem13_2 h₁ h₂)

end PrimeInputProof








end MoebiusProgressions

end

end PsiQ2
