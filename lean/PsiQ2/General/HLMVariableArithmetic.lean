import PsiQ2.General.HLMTheoremAArithmetic
import PsiQ2.General.NextPrime
import PsiQ2.General.StrongBertrand

/-!
# Variable-`q` certificates for Theorem A part (2)

The certificate layer of gt-brief-05: genuinely variable-`q` arithmetic,
machine-checked before any group theory consumes it.  The pieces:

* `hlmF_seven` — the numeral `f(7) = 337/2101`;
* `hlmF_succ_le_rat`, `hlmF_le_of_le` — the `f`-monotonicity, deferred since
  gt-brief-02 because nothing mission-critical consumed it: the discrete-step
  difference factors exactly as `x³(x+1)(x+2)(x³+3x²−x+1)`, positive-term
  certifiable, telescoped by `Nat.le_induction`;
* `hlmGQ_succ_le_rat`, `hlmGQ_le_of_le` — the `g_q`-monotonicity in the second
  argument, step difference `q(q−1)(x²+x−1)`;
* `hlmGQ_two_mul_add_one_lt_hlmF` — Proposition 2.2(2)'s polynomial core
  `g_q(2q+1) < f(2q−3)` at `q ≥ 5`: the cross-multiplied difference factors
  exactly as `8(q−1)(22q⁵−102q⁴+158q³−97q²+48q−36)` with the quintic
  all-positive in `q − 5`;
* `nextPrime_le_two_mul_sub_three` — the parity step `p ≤ 2q − 3` off the
  strong Bertrand bound;
* `prop22_chain` — the assembled pivot `g_q(p₂) < f(p)` consumed by the
  normal-Sylow branch of Proposition D at `q > 3`.
-/

namespace PsiQ2

/-- `f(7) = 337/2101` — the Corollary-B numeral at `q > 3`. -/
theorem hlmF_seven : hlmF 7 = 337 / 2101 := by
  unfold hlmF
  norm_num

/-- The discrete-step monotonicity of `f` at real `x ≥ 2`:
`f(x+1) ≤ f(x)`.  The cross-multiplied difference factors exactly as
`x³(x+1)(x+2)(x³+3x²−x+1)`, positive at `x ≥ 2`. -/
theorem hlmF_succ_le_rat {x : ℚ} (hx : 2 ≤ x) : hlmF (x + 1) ≤ hlmF x := by
  unfold hlmF
  have hxpos : (0 : ℚ) < x := by linarith
  have hD : (0 : ℚ) < x ^ 5 + 1 := by positivity
  have hD1 : (0 : ℚ) < (x + 1) ^ 5 + 1 := by positivity
  rw [div_le_div_iff₀ hD1 hD]
  have hfact : x ^ 3 * (x + 1) * (x + 2) * (x ^ 3 + 3 * x ^ 2 - x + 1)
      = (x ^ 4 + x ^ 3 - x ^ 2 + 1) * ((x + 1) ^ 5 + 1) -
        ((x + 1) ^ 4 + (x + 1) ^ 3 - (x + 1) ^ 2 + 1) * (x ^ 5 + 1) := by
    ring
  have hcub : (0 : ℚ) < x ^ 3 + 3 * x ^ 2 - x + 1 := by nlinarith
  have hpos : (0 : ℚ) ≤ x ^ 3 * (x + 1) * (x + 2) * (x ^ 3 + 3 * x ^ 2 - x + 1) := by
    have h1 : (0 : ℚ) < x + 1 := by linarith
    have h2 : (0 : ℚ) < x + 2 := by linarith
    positivity
  linarith [hfact, hpos]

/-- The telescoping monotonicity of `f` at naturals `2 ≤ a ≤ b`:
`f(b) ≤ f(a)`.  This is Lemma 2.1 of [5] in the finite-arithmetic form the
development consumes; no calculus is used or needed. -/
theorem hlmF_le_of_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    hlmF (b : ℚ) ≤ hlmF (a : ℚ) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    have hk2 : (2 : ℚ) ≤ k := by exact_mod_cast le_trans ha hak
    have hstep : hlmF ((k : ℚ) + 1) ≤ hlmF (k : ℚ) := hlmF_succ_le_rat hk2
    have hcast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by simp
    rw [hcast]
    exact hstep.trans ih

/-- The discrete-step monotonicity of `g_q` in its second argument at natural
`q ≥ 2` and real `x ≥ 1`: `g_q(x+1) ≤ g_q(x)`.  The cross-multiplied
difference factors exactly as `q(q−1)(x²+x−1)`. -/
theorem hlmGQ_succ_le_rat {q : ℕ} (hq : 2 ≤ q) {x : ℚ} (hx : 1 ≤ x) :
    hlmGQ (q : ℚ) (x + 1) ≤ hlmGQ (q : ℚ) x := by
  unfold hlmGQ
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℚ) < q := by linarith
  have hxpos : (0 : ℚ) < x := by linarith
  have hB : (0 : ℚ) < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1)]
  have hB1 : (0 : ℚ) < (x + 1) ^ 2 - (x + 1) + 1 := by nlinarith [sq_nonneg (x - 1)]
  have hC : (0 : ℚ) < (q : ℚ) ^ 2 - q + 1 := by nlinarith [sq_nonneg ((q : ℚ) - 1)]
  have hden : (0 : ℚ) < (x ^ 2 - x + 1) * ((q : ℚ) ^ 2 - q + 1) := mul_pos hB hC
  have hden1 : (0 : ℚ) < ((x + 1) ^ 2 - (x + 1) + 1) * ((q : ℚ) ^ 2 - q + 1) := mul_pos hB1 hC
  rw [div_le_div_iff₀ hden1 hden]
  have hfact : (q : ℚ) * ((q : ℚ) - 1) * (x ^ 2 + x - 1) *
        ((q : ℚ) ^ 2 - q + 1)
      = (x ^ 2 - x + 1 + x * ((q : ℚ) ^ 2 - q)) *
          (((x + 1) ^ 2 - (x + 1) + 1) * ((q : ℚ) ^ 2 - q + 1)) -
        ((x + 1) ^ 2 - (x + 1) + 1 + (x + 1) * ((q : ℚ) ^ 2 - q)) *
          ((x ^ 2 - x + 1) * ((q : ℚ) ^ 2 - q + 1)) := by
    ring
  have hkey : (0 : ℚ) ≤ (q : ℚ) * ((q : ℚ) - 1) * (x ^ 2 + x - 1) := by
    have h1 : (0 : ℚ) ≤ (q : ℚ) - 1 := by linarith
    have h2 : (0 : ℚ) < x ^ 2 + x - 1 := by nlinarith
    positivity
  have hpos : (0 : ℚ) ≤ (q : ℚ) * ((q : ℚ) - 1) * (x ^ 2 + x - 1) * ((q : ℚ) ^ 2 - q + 1) := by
    positivity
  linarith [hfact, hpos]

/-- The telescoping monotonicity of `g_q` in its second argument at naturals
`q ≥ 2` and `1 ≤ a ≤ b`: `g_q(b) ≤ g_q(a)`. -/
theorem hlmGQ_le_of_le {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    hlmGQ (q : ℚ) (b : ℚ) ≤ hlmGQ (q : ℚ) (a : ℚ) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    have hstep : hlmGQ (q : ℚ) ((k : ℚ) + 1) ≤ hlmGQ (q : ℚ) (k : ℚ) :=
      hlmGQ_succ_le_rat hq (by exact_mod_cast (le_trans ha hak))
    have hcast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by simp
    rw [hcast]
    exact hstep.trans ih

/-- **Proposition 2.2(2)'s arithmetic core** — the polynomial comparison
`g_q(2q+1) < f(2q−3)` at `q ≥ 5`.  Cross-multiplied over the positive
denominators, the difference factors exactly as
`8(q−1)·(22q⁵ − 102q⁴ + 158q³ − 97q² + 48q − 36)`, and the quintic factor
expanded at `q − 5` has all-positive coefficients. -/
theorem hlmGQ_two_mul_add_one_lt_hlmF {q : ℕ} (hq : 5 ≤ q) :
    hlmGQ (q : ℚ) ((2 * q + 1 : ℕ) : ℚ) < hlmF ((2 * q - 3 : ℕ) : ℚ) := by
  have hq5 : (5 : ℚ) ≤ q := by exact_mod_cast hq
  have e1 : ((2 * q + 1 : ℕ) : ℚ) = 2 * (q : ℚ) + 1 := by simp
  have e2 : ((2 * q - 3 : ℕ) : ℚ) = 2 * (q : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * q)]
    simp
  rw [e1, e2]
  unfold hlmGQ hlmF
  -- canonicalize all casts through a single rational variable
  set Q : ℚ := (q : ℚ) with hQ
  have hq5' : (5 : ℚ) ≤ Q := hq5
  -- positivity of the denominator factors
  have hp2 : (0:ℚ) < (2 * Q + 1) ^ 2 - (2 * Q + 1) + 1 := by
    nlinarith [sq_nonneg ((2 * Q + 1 : ℚ) - 1/2)]
  have hq2 : (0:ℚ) < Q ^ 2 - Q + 1 := by
    nlinarith [sq_nonneg ((Q : ℚ) - 1/2)]
  have hxpos : (0:ℚ) < 2 * Q - 3 := by linarith
  have hx5 : (0:ℚ) < (2 * Q - 3) ^ 5 + 1 := by positivity
  have hdenpos : (0:ℚ) < ((2 * Q + 1) ^ 2 - (2 * Q + 1) + 1) * (Q ^ 2 - Q + 1) :=
    mul_pos hp2 hq2
  rw [div_lt_div_iff₀ hdenpos hx5]
  -- cross-multiplied difference factors exactly as `8(Q−1)·h(Q)`
  have hfactor : ((2 * Q - 3) ^ 4 + (2 * Q - 3) ^ 3 - (2 * Q - 3) ^ 2 + 1) *
        (((2 * Q + 1) ^ 2 - (2 * Q + 1) + 1) * (Q ^ 2 - Q + 1)) -
      ((2 * Q + 1) ^ 2 - (2 * Q + 1) + 1 + (2 * Q + 1) * (Q ^ 2 - Q)) * ((2 * Q - 3) ^ 5 + 1) =
      8 * (Q - 1) * (22 * Q ^ 5 - 102 * Q ^ 4 + 158 * Q ^ 3 - 97 * Q ^ 2 + 48 * Q - 36) := by
    ring
  have hquintic : (0:ℚ) < 22 * Q ^ 5 - 102 * Q ^ 4 + 158 * Q ^ 3 - 97 * Q ^ 2 + 48 * Q - 36 := by
    have ht : (0:ℚ) ≤ Q - 5 := by linarith
    have hexpand : 22 * Q ^ 5 - 102 * Q ^ 4 + 158 * Q ^ 3 - 97 * Q ^ 2 + 48 * Q - 36 =
        22 * (Q - 5) ^ 5 + 448 * (Q - 5) ^ 4 + 3618 * (Q - 5) ^ 3 +
        14473 * (Q - 5) ^ 2 + 28678 * (Q - 5) + 22529 := by ring
    rw [hexpand]
    positivity
  have hq1 : (0:ℚ) < Q - 1 := by linarith
  have hdpos : (0:ℚ) < 8 * (Q - 1) * (22 * Q ^ 5 - 102 * Q ^ 4 + 158 * Q ^ 3 - 97 * Q ^ 2 +
      48 * Q - 36) := by positivity
  rw [← hfactor] at hdpos
  linarith

/-- The parity step: the smallest prime above `q` satisfies `p ≤ 2q − 3`,
combining the strong Bertrand bound `p + 2 ≤ 2q` with the exclusion of the
even value `2q − 2`. -/
theorem nextPrime_le_two_mul_sub_three {q : ℕ} (hq : 5 ≤ q) (hqodd : q % 2 = 1) :
    (q.nextPrime : ℕ) + 3 ≤ 2 * q := by
  have hbert := Nat.nextPrime_add_two_le q (by omega)
  have hpprime := Nat.nextPrime_prime q
  have hpgt := Nat.lt_nextPrime q
  -- p odd since prime > q ≥ 5 > 2
  have hpodd : (q.nextPrime) % 2 = 1 := by
    rcases hpprime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  omega

/-- **Proposition 2.2(2), the assembled chain** — at `q ≥ 5` odd, `p` the
smallest prime above `q`, and `p₂ ≥ 2q + 1`:
`g_q(p₂) ≤ g_q(2q+1) < f(2q−3) ≤ f(p)`.  This is the Bertrand-fed arithmetic
pivot that closes the normal-Sylow branch of Proposition D at `q > 3`. -/
theorem prop22_chain {q p₂ : ℕ} (hq : 5 ≤ q) (hqodd : q % 2 = 1)
    (hp₂ : 2 * q + 1 ≤ p₂) :
    hlmGQ (q : ℚ) (p₂ : ℚ) < hlmF ((q.nextPrime : ℕ) : ℚ) := by
  have h1 : hlmGQ (q : ℚ) (p₂ : ℚ) ≤ hlmGQ (q : ℚ) ((2 * q + 1 : ℕ) : ℚ) := by
    apply hlmGQ_le_of_le (by omega : 2 ≤ q) (by omega : 1 ≤ 2 * q + 1)
    exact hp₂
  have h2 : hlmGQ (q : ℚ) ((2 * q + 1 : ℕ) : ℚ) < hlmF ((2 * q - 3 : ℕ) : ℚ) :=
    hlmGQ_two_mul_add_one_lt_hlmF hq
  have hp3 : (q.nextPrime : ℕ) + 3 ≤ 2 * q := nextPrime_le_two_mul_sub_three hq hqodd
  have h3 : hlmF ((2 * q - 3 : ℕ) : ℚ) ≤ hlmF ((q.nextPrime : ℕ) : ℚ) := by
    have hle : (q.nextPrime : ℕ) ≤ 2 * q - 3 := by omega
    have h2le : 2 ≤ (q.nextPrime : ℕ) := by
      have hpgt := Nat.lt_nextPrime q
      omega
    exact hlmF_le_of_le h2le hle
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

end PsiQ2
