import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum.Prime
import PsiQ2.General.NextPrime

/-!
# The strong form of Bertrand's postulate

Bertrand's original conjecture was the tight form: for `n > 3` there is a
prime strictly between `n` and `2n − 1`, i.e. in the open interval
`(n, 2n − 2]` — equivalently `p + 2 ≤ 2n`.  mathlib carries the weaker form
`p ≤ 2n`, and the tightness is genuinely load-bearing for the group's
Proposition 2.2: parity excludes `2n` and `2n − 2` but not `2n − 1`, so the
weak form leaves a one-value gap.

The proof replicates mathlib's central-binomial analysis exactly, with a
single surgical change: the prime factorization of `(2n).choose n` acquires
at most one extra prime factor — `2n − 1` itself, appearing at most once —
and the margin of the main inequality at `x = 512` (about `2.33·log 2` in
exponent terms) is exactly what absorbs it.  No new analysis is needed: the
concavity propagation is mathlib's own argument with one extra `log (2x)`
summand, and the verification at `x = 512` is exact arithmetic in `log 2`.
-/

open Real
open scoped Finset

namespace Bertrand

/-- The strengthened real main inequality: `x·(2x)·(2x)^√(2x)·4^(2x/3) ≤ 4^x`
for `512 ≤ x` — the original has no `(2x)` factor; the extra factor is what the
single extra prime `2n − 1` contributes.  The margin at `x = 512` is positive
but small (about `2.33·log 2` in exponent terms), so the verification is exact
arithmetic. -/
theorem strong_real_main_inequality {x : ℝ} (x_large : (512 : ℝ) ≤ x) :
    x * (2 * x) * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let g : ℝ → ℝ := fun x => log x + log (2 * x) + √(2 * x) * log (2 * x) - log 4 / 3 * x
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  have hx2 : 0 < 2 * x := mul_pos two_pos h5
  -- the key identity: g is the log of the ratio
  have hgpos : ∀ y, 0 < y → 0 < y * (2 * y) * (2 * y) ^ √(2 * y) / 4 ^ (y / 3) :=
    fun y hy => div_pos (mul_pos (mul_pos hy (mul_pos two_pos hy))
      (rpow_pos_of_pos (mul_pos two_pos hy) _)) (rpow_pos_of_pos four_pos _)
  have hg : ∀ y, 0 < y → g y = log (y * (2 * y) * (2 * y) ^ √(2 * y) / 4 ^ (y / 3)) := by
    intro y hy
    have hy2 : 0 < 2 * y := mul_pos two_pos hy
    have h7 := rpow_pos_of_pos hy2 (√(2 * y))
    have h8 := rpow_pos_of_pos four_pos (y / 3)
    rw [log_div (mul_pos (mul_pos hy hy2) h7).ne' h8.ne', log_mul (mul_pos hy hy2).ne' h7.ne',
        log_mul hy.ne' hy2.ne', log_rpow hy2, log_rpow four_pos]
    ring
  -- transfer: it suffices to bound the ratio by 1
  have htransfer : x * (2 * x) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3) ≤ 1 →
      x * (2 * x) * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
    intro hXle
    have h4x : (4 : ℝ) ^ x = 4 ^ (x / 3) * 4 ^ (2 * x / 3) := by
      rw [← rpow_add four_pos]
      congr 1
      ring
    have hcancel : x * (2 * x) * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) =
        (x * (2 * x) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3)) * 4 ^ x := by
      rw [h4x]
      have hcne : (4:ℝ) ^ (x / 3) ≠ 0 := (rpow_pos_of_pos four_pos _).ne'
      field_simp
    rw [hcancel]
    calc (x * (2 * x) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3)) * 4 ^ x
        ≤ 1 * 4 ^ x :=
          mul_le_mul_of_nonneg_right hXle (rpow_pos_of_pos four_pos _).le
      _ = 4 ^ x := one_mul _
  apply htransfer
  rw [← log_nonpos_iff (hgpos x h5).le, ← hg x h5]
  -- the concavity argument
  have hpart : ConcaveOn ℝ (Set.Ioi 0.5)
      (fun x => log x + √(2 * x) * log (2 * x) - log 4 / 3 * x) := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · exact strictConcaveOn_log_Ioi.concaveOn.subset
          (Set.Ioi_subset_Ioi (by norm_num1)) (convex_Ioi 0.5)
      convert!
        ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap ((2 : ℝ) • LinearMap.id)))
        using 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul]
      rw [← mul_lt_mul_iff_right₀ (two_pos)]
      norm_num1
      rfl
    apply ConvexOn.smul
    · refine div_nonneg (log_nonneg (by norm_num1)) three_pos.le
    · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  have hlog2x : ConcaveOn ℝ (Set.Ioi 0.5) (fun x => log (2 * x)) := by
    have hbase : ConcaveOn ℝ (Set.Ioi 0.5) (fun x => log x) :=
      strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num1)) (convex_Ioi 0.5)
    have hshift : ConcaveOn ℝ (Set.Ioi 0.5) (fun x => log x + log 2) :=
      hbase.add_const (log 2)
    refine hshift.congr (fun y hy => ?_)
    simp only [Set.mem_Ioi] at hy
    have hypos : 0 < y := lt_trans (by norm_num1) hy
    rw [log_mul two_pos.ne' hypos.ne']
    ring
  have hconc : ConcaveOn ℝ (Set.Ioi 0.5) g := by
    have hadd := hpart.add hlog2x
    refine hadd.congr (fun y hy => ?_)
    simp only [Pi.add_apply]
    ring
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ g x1 ∧ g x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (hconc.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 512, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · -- g(18) ≥ 0: exact arithmetic
    have hsq : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hg _ (by norm_num1), log_nonneg_iff (by positivity), hsq, one_le_div (by norm_num1)]
    norm_num1
  · -- g(512) ≤ 0: the margin is positive but small; exact exponent comparison
    have hsq : √(2 * 512 : ℝ) = 32 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hg _ (by norm_num1), log_nonpos_iff (hgpos _ (by norm_num1)).le, hsq,
        div_le_one (by positivity)]
    -- exact exponent arithmetic in log 2: the margin is `7/3 · log 2` — positive but small
    have hpos1 : (0:ℝ) < 512 * (2 * 512) * (2 * 512) ^ (32:ℝ) := by positivity
    have hpos2 : (0:ℝ) < (4:ℝ) ^ ((512:ℝ)/3) := by positivity
    rw [← log_le_log_iff hpos1 hpos2]
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_rpow (by positivity : (0:ℝ) < 2 * 512), log_rpow four_pos]
    rw [show (2:ℝ)*512 = 2^10 by norm_num1, show (512:ℝ) = 2^9 by norm_num1,
        show (4:ℝ) = 2^2 by norm_num1]
    rw [log_pow, log_pow, log_pow]
    norm_num1
    have hl2 : (0:ℝ) < log 2 := log_pos (by norm_num1)
    linarith

/-- The strengthened main inequality, nat form. -/
theorem strong_bertrand_main_inequality {n : ℕ} (n_large : 512 ≤ n) :
    n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine _root_.trans ?_ (Bertrand.strong_real_main_inequality (mod_cast n_large))
  gcongr
  · have n2_pos : 0 < 2 * n := by positivity
    exact mod_cast n2_pos
  · exact mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact Nat.cast_div_le.trans (by norm_cast)

end Bertrand

namespace Nat

/-- The strong factorization analysis: if no prime lies in `(n, 2n − 2]`, the
prime factorization of the central binomial coefficient has only the possible
single extra prime `2n − 1` beyond the primes at most `2n / 3`. -/
theorem centralBinom_factorization_strong_small (n : ℕ) (n_large : 2 < n)
    (no_prime : ∀ p : ℕ, p.Prime → n < p → 2 * n - 2 ≤ p) :
    centralBinom n = (2 * n - 1) ^ (centralBinom n).factorization (2 * n - 1) *
      ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p := by
  -- every prime power outside `range (2n/3+1) ∪ {2n−1}` vanishes
  have hvanish : ∀ x ∈ Finset.range (2 * n + 1),
      x ∉ Finset.range (2 * n / 3 + 1) ∪ {2 * n - 1} →
      x ^ (centralBinom n).factorization x = 1 := by
    intro x hx hxout
    rw [Finset.mem_range, Nat.lt_succ_iff] at hx
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hxout
    obtain ⟨hxbig, hxne⟩ := not_or.mp hxout
    by_cases hxp : x.Prime
    · rcases lt_or_ge x (n + 1) with hlt | hge
      · -- x ≤ n with x > 2n/3: the exponent vanishes by the 2n/3 lemma
        have hbig : 2 * n < 3 * x := by
          have hdiv := Nat.div_add_mod (2 * n) 3
          have hmod : (2 * n) % 3 < 3 := Nat.mod_lt _ (by norm_num1)
          omega
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large
          (by omega : x ≤ n) hbig, Nat.pow_zero]
      · exfalso
        -- n < x ≤ 2n, prime, ≠ 2n−1: no_prime forces x ∈ {2n−2, 2n}, both even — impossible
        have h2n2 := no_prime x hxp (by omega)
        have h2dvd : 2 ∣ x := by
          rcases (show x = 2 * n - 2 ∨ x = 2 * n - 1 ∨ x = 2 * n by omega) with h | h | h
          · exact ⟨n - 1, by omega⟩
          · exact absurd h hxne
          · exact ⟨n, by omega⟩
        rcases hxp.eq_two_or_odd with h2 | hodd
        · omega
        · rcases h2dvd with ⟨k, hk⟩
          omega
    · rw [factorization_eq_zero_of_not_prime n.centralBinom hxp, Nat.pow_zero]
  -- the range splits as the small primes plus the extra prime
  have hsub : Finset.range (2 * n / 3 + 1) ∪ {2 * n - 1} ⊆ Finset.range (2 * n + 1) := by
    intro y hy
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hy
    rw [Finset.mem_range]
    rcases hy with h | h
    · have hd := Nat.div_le_self (2 * n) 3
      omega
    · omega
  have hdisj : Disjoint (Finset.range (2 * n / 3 + 1)) ({2 * n - 1} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_range, not_lt]
    have hdiv := Nat.div_add_mod (2 * n) 3
    have hmod : (2 * n) % 3 < 3 := Nat.mod_lt _ (by norm_num1)
    omega
  calc centralBinom n
      = ∏ x ∈ Finset.range (2 * n + 1), x ^ (centralBinom n).factorization x :=
        n.prod_pow_factorization_centralBinom.symm
    _ = ∏ x ∈ Finset.range (2 * n / 3 + 1) ∪ {2 * n - 1},
          x ^ (centralBinom n).factorization x :=
        (Finset.prod_subset hsub hvanish).symm
    _ = (∏ x ∈ Finset.range (2 * n / 3 + 1), x ^ (centralBinom n).factorization x) *
          ∏ x ∈ {2 * n - 1}, x ^ (centralBinom n).factorization x :=
        Finset.prod_union hdisj
    _ = (2 * n - 1) ^ (centralBinom n).factorization (2 * n - 1) *
          ∏ x ∈ Finset.range (2 * n / 3 + 1), x ^ (centralBinom n).factorization x := by
        rw [Finset.prod_singleton]
        ring


/-- The strong upper bound on the central binomial coefficient when no prime
lies in `(n, 2n − 2]`. -/
theorem centralBinom_le_of_no_strong_bertrand_prime (n : ℕ) (n_large : 2 < n)
    (no_prime : ∀ p : ℕ, p.Prime → n < p → 2 * n - 2 ≤ p) :
    centralBinom n ≤ 2 * n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  rw [centralBinom_factorization_strong_small n n_large no_prime]
  -- the extra prime factor contributes at most `2n − 1`, hence at most `2n`
  have hf1 : (centralBinom n).factorization (2 * n - 1) ≤ 1 := by
    apply factorization_choose_le_one (k := n) (p := 2 * n - 1) (n := 2 * n)
    have h1 : 5 ≤ 2 * n - 1 := by omega
    have h2 : (2 * n - 1) * 5 ≤ (2 * n - 1) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ h1
    omega
  have hextra : (2 * n - 1) ^ (centralBinom n).factorization (2 * n - 1) ≤ 2 * n := by
    calc (2 * n - 1) ^ (centralBinom n).factorization (2 * n - 1)
        ≤ (2 * n - 1) ^ 1 := pow_right_mono₀ (by omega) hf1
      _ = 2 * n - 1 := pow_one _
      _ ≤ 2 * n := by omega
  -- the small-prime product, mirroring the original analysis
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have hSf : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  have hsmall : ∏ x ∈ Finset.range (2 * n / 3 + 1), f x ≤
      (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← hSf, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : #(Finset.Icc 1 (sqrt (2 * n))) = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  have hfdef : ∀ x, f x = x ^ (centralBinom n).factorization x := fun x => rfl
  calc (2 * n - 1) ^ (centralBinom n).factorization (2 * n - 1) *
        ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p
      = (2 * n - 1) ^ (centralBinom n).factorization (2 * n - 1) *
        ∏ p ∈ Finset.range (2 * n / 3 + 1), f p := rfl
    _ ≤ 2 * n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)) :=
        mul_le_mul' hextra hsmall

/-- **The strong Bertrand postulate for large `n`**: for `512 ≤ n` there is a
prime strictly between `n` and `2n − 1`. -/
theorem exists_prime_strong_bertrand_eventually (n : ℕ) (n_large : 512 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p + 2 ≤ 2 * n := by
  have no_prime : 4 ^ n < n * n.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom n (le_trans (by norm_num1) n_large)
  contrapose! no_prime
  have hcb : n.centralBinom ≤ 2 * n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)) := by
    apply centralBinom_le_of_no_strong_bertrand_prime n (lt_of_lt_of_le (by norm_num1) n_large)
    intro p hp hnp
    have hcontra := no_prime p hp hnp
    omega
  have hle : n * n.centralBinom ≤ 4 ^ n := by
    calc n * n.centralBinom
        ≤ n * (2 * n) * (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
          rw [show n * (2 * n) * (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) =
              n * (2 * n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3))) from by ring]
          exact Nat.mul_le_mul_left n hcb
      _ ≤ 4 ^ n := Bertrand.strong_bertrand_main_inequality n_large
  exact hle

/-- The strong Bertrand postulate for small `n`, by the explicit ladder
`5, 7, 11, 19, 31, 59, 113, 223, 443, 883`: each prime covers the range up to
the next. -/
theorem exists_prime_strong_bertrand_small {n : ℕ} (hn3 : 3 < n) (hn : n < 512) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p + 2 ≤ 2 * n := by
  rcases lt_or_ge n 5 with h | h
  · exact ⟨5, by norm_num1, by omega, by omega⟩
  rcases lt_or_ge n 7 with h | h
  · exact ⟨7, by norm_num1, by omega, by omega⟩
  rcases lt_or_ge n 11 with h | h
  · exact ⟨11, by norm_num1, by omega, by omega⟩
  rcases lt_or_ge n 19 with h | h
  · exact ⟨19, by norm_num1, by omega, by omega⟩
  rcases lt_or_ge n 31 with h | h
  · exact ⟨31, by norm_num1, by omega, by omega⟩
  rcases lt_or_ge n 59 with h | h
  · exact ⟨59, by norm_num1, by omega, by omega⟩
  rcases lt_or_ge n 113 with h | h
  · exact ⟨113, by norm_num1, by omega, by omega⟩
  rcases lt_or_ge n 223 with h | h
  · exact ⟨223, by norm_num1, by omega, by omega⟩
  rcases lt_or_ge n 443 with h | h
  · exact ⟨443, by norm_num1, by omega, by omega⟩
  · exact ⟨883, by norm_num1, by omega, by omega⟩

/-- **The strong Bertrand postulate**: for `3 < n`, a prime strictly between
`n` and `2n − 1` — the original form of Bertrand's conjecture. -/
theorem exists_prime_strong_bertrand (n : ℕ) (hn : 3 < n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p + 2 ≤ 2 * n := by
  rcases lt_or_ge n 512 with h | h
  · exact exists_prime_strong_bertrand_small hn h
  · exact exists_prime_strong_bertrand_eventually n h

/-- The smallest prime above `q` satisfies the tight bound needed for
Proposition 2.2: `nextPrime q + 2 ≤ 2q` for `3 < q`. -/
theorem nextPrime_add_two_le (q : ℕ) (hq : 3 < q) :
    nextPrime q + 2 ≤ 2 * q := by
  obtain ⟨p, hp, hlt, htight⟩ := exists_prime_strong_bertrand q hq
  have hle : nextPrime q ≤ p := nextPrime_le_of_prime_lt hp hlt
  omega

end Nat
