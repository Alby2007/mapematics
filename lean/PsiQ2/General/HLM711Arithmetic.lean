import PsiQ2.General.EqualityTools

/-!
# HLM 7/11 arithmetic — the certificate layer of the `7/11` paper

The arithmetic and certificate layer for Herzog–Longobardi–Maj,
arXiv:1610.03669v1, implementing the gap list of `docs/gt_711_extraction.md`
§5.6 first row.  Contents:

* `hlmF_two` — the numeral `f(2) = 7/11`, the assembly linchpin.
* `psiC_four`, `psi_klein` — the numerals `ψ(C₄) = 11` and `ψ(C₂×C₂) = 7`;
  the latter is **not** a `psiC` value (the Klein group is non-cyclic) and is
  computed by exponent-2 enumeration.
* `psiC_gt_card_mul_totient` — `ψ(C_n) > n·φ(n)` strictly.
* `minFac_pred_mul_prod_le_maxPrimeFac_mul_prod_pred` and
  `totient_ge_minFac_sub_one_div_maxPrimeFac_mul` — Lemma 2.1 of the paper,
  `φ(n)/n ≥ (minFac n − 1)/maxPrimeFac n`, by max-peeling induction over the
  prime factors.
* The polynomial-comparison certificates `pow_ratio_le_inv_add_one`,
  `pow_ratio_lt_inv_mul_pred`, `inv_mul_pred_antitone` — the `1/(r+1)` and
  `1/(q(q−1))` bounds of the endgame, exact-expansion positive-term
  dominations.
* `cert_p2`, `cert_p3_index2`, `cert_p3_index3` — the `p = 2`/`p = 3`
  rational certificates, nonstrict (the contradiction architecture of
  Theorem 1 only needs `≤`, which dissolves the `n = 4` equality boundary).
-/

open PsiQ2

namespace PsiQ2

lemma hlmF_two : hlmF 2 = 7 / 11 := by
  norm_num [hlmF]

/-- The cyclic numeral: `ψ(C₄) = 11`. -/
lemma psiC_four : psiC 4 = 11 := by decide

/-- The cyclic psi dominates `n * φ(n)` strictly: the divisor-sum form
contains the term `n * φ(n)` at `d = n` and the positive term `1` at
`d = 1`, distinct when `1 < n`. -/
theorem psiC_gt_card_mul_totient {n : ℕ} (hn : 1 < n) :
    (n : ℚ) * (Nat.totient n : ℚ) < psiC n := by
  have hn0 : n ≠ 0 := by omega
  have hnmem : n ∈ n.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨Nat.dvd_refl n, hn0⟩
  have h1mem : 1 ∈ n.divisors.erase n := by
    rw [Finset.mem_erase]
    refine ⟨by omega, ?_⟩
    rw [Nat.mem_divisors]
    exact ⟨by norm_num, hn0⟩
  -- in ℕ: psiC n ≥ n·φ(n) + 1
  have hnat : n * Nat.totient n + 1 ≤ psiC n := by
    have hsplit1 := Finset.add_sum_erase n.divisors (fun d => d * Nat.totient d) hnmem
    have hsplit2 := Finset.add_sum_erase (n.divisors.erase n) (fun d => d * Nat.totient d) h1mem
    have hone : (1 : ℕ) * Nat.totient 1 = 1 := by simp
    have hsum_nonneg : 0 ≤ ∑ d ∈ (n.divisors.erase n).erase 1, d * Nat.totient d :=
      Finset.sum_nonneg fun d _ => Nat.zero_le _
    calc n * Nat.totient n + 1
        = n * Nat.totient n + 1 * Nat.totient 1 := by simp
      _ ≤ n * Nat.totient n + (1 * Nat.totient 1 +
            ∑ d ∈ (n.divisors.erase n).erase 1, d * Nat.totient d) := by
            omega
      _ = n * Nat.totient n + ∑ d ∈ n.divisors.erase n, d * Nat.totient d := by
            rw [hsplit2]
      _ = ∑ d ∈ n.divisors, d * Nat.totient d := hsplit1
      _ = psiC n := by rw [← psiC_apply n]
  calc (n : ℚ) * (Nat.totient n : ℚ)
      < (n : ℚ) * (Nat.totient n : ℚ) + 1 := by
          have : (0 : ℚ) < 1 := by norm_num
          exact lt_add_of_pos_right _ this
    _ = ((n * Nat.totient n + 1 : ℕ) : ℚ) := by norm_num
    _ ≤ psiC n := by exact_mod_cast hnat

/-- The finite-set heart of Lemma 2.1, in cross-multiplied natural form:
for a nonempty finset `s` of primes,
`(min' s − 1)·∏ p ∈ s, p ≤ max' s·∏ p ∈ s, (p − 1)`.
Proof by max-peeling induction; the cancellation reduces to `max' s ≤ a − 1`,
integrality of distinct primes — the paper's mechanism. -/
lemma minFac_pred_mul_prod_le_maxPrimeFac_mul_prod_pred :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∀ hne : s.Nonempty,
      (s.min' hne - 1) * ∏ p ∈ s, p ≤ s.max' hne * ∏ p ∈ s, (p - 1) := by
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
      intro hs hne
      exact absurd hne Finset.not_nonempty_empty
  | insert a s hlt ih =>
      intro hs hne
      have haprime : a.Prime := hs a (Finset.mem_insert_self a s)
      have hsprime : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      by_cases hsemp : s = ∅
      · subst hsemp
        simp
        exact le_of_eq (mul_comm _ _)
      · have hnes : s.Nonempty := (Finset.nonempty_iff_ne_empty).mpr hsemp
        have ihv := ih hsprime hnes
        -- max' of the insert is a, min' is unchanged
        have hMlt : s.max' hnes < a := hlt _ (Finset.max'_mem s hnes)
        have hminlt : s.min' hnes < a := hlt _ (Finset.min'_mem s hnes)
        have hmax : (insert a s).max' hne = a := by
          apply le_antisymm
          · apply Finset.max'_le
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact le_rfl
            · exact (hlt x hxs).le
          · exact Finset.le_max' _ a (Finset.mem_insert_self a s)
        have hmin : (insert a s).min' hne = s.min' hnes := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem s hnes))
          · rw [Finset.le_min'_iff]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact hminlt.le
            · exact Finset.min'_le _ _ hxs
        rw [hmax, hmin]
        -- products split off the factor at a; a ∉ s since it dominates all of s
        have hans : a ∉ s := by
          intro hmem
          exact absurd (hlt a hmem) (lt_irrefl a)
        rw [Finset.prod_insert hans, Finset.prod_insert hans]
        -- the cancellation: suffices (min'−1)·∏p ≤ (a−1)·∏(p−1), chained through IH
        have hkey : (s.min' hnes - 1) * ∏ p ∈ s, p ≤ (a - 1) * ∏ p ∈ s, (p - 1) := by
          calc (s.min' hnes - 1) * ∏ p ∈ s, p
              ≤ s.max' hnes * ∏ p ∈ s, (p - 1) := ihv
            _ ≤ (a - 1) * ∏ p ∈ s, (p - 1) := by
                apply Nat.mul_le_mul_right
                omega
        calc (s.min' hnes - 1) * (a * ∏ p ∈ s, p)
            = a * ((s.min' hnes - 1) * ∏ p ∈ s, p) := by ring
          _ ≤ a * ((a - 1) * ∏ p ∈ s, (p - 1)) := by
                exact Nat.mul_le_mul_left a hkey


/-- Lemma 2.1 of the `7/11` paper: for `n > 1`,
`((minFac n − 1)/maxPrimeFac n)·n ≤ φ n` in the rationals. -/
lemma totient_ge_minFac_sub_one_div_maxPrimeFac_mul (n : ℕ) (hn : 1 < n) :
    (((n.minFac : ℚ) - 1) / n.maxPrimeFac) * n ≤ (n.totient : ℚ) := by
  let hne := Nat.nonempty_primeFactors.mpr hn
  -- the finset heart, instantiated at the prime factors of n
  have hnat := minFac_pred_mul_prod_le_maxPrimeFac_mul_prod_pred
    n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hne
  rw [primeFactors_min'_eq_minFac hn, primeFactors_max'_eq_maxPrimeFac hn] at hnat
  -- positivity facts
  have hminprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmaxpos : (0 : ℚ) < n.maxPrimeFac := by
    exact_mod_cast (Nat.prime_maxPrimeFac_of_one_lt hn).pos
  have hPpos : 0 < ∏ p ∈ n.primeFactors, (p : ℚ) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast Nat.pos_of_mem_primeFactors hp
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  -- the cross-multiplied heart in ℚ
  have hcross : ((n.minFac : ℚ) - 1) * ∏ p ∈ n.primeFactors, (p : ℚ) ≤
      (n.maxPrimeFac : ℚ) * ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := by
    have hcross0 : (((n.minFac - 1) * ∏ x ∈ n.primeFactors, x : ℕ) : ℚ) ≤
        ((n.maxPrimeFac * ∏ x ∈ n.primeFactors, (x - 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hmcast : ((n.minFac - 1 : ℕ) : ℚ) = (n.minFac : ℚ) - 1 :=
      Nat.cast_pred hminprime.pos
    push_cast at hcross0
    rw [hmcast] at hcross0
    have hcong : ∏ x ∈ n.primeFactors, ((x : ℚ) - 1) =
        ∏ x ∈ n.primeFactors, ((x - 1 : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      exact (Nat.cast_pred (Nat.pos_of_mem_primeFactors hp)).symm
    rw [hcong]
    exact hcross0
  -- the ratio form
  have hratio : ((n.minFac : ℚ) - 1) / n.maxPrimeFac ≤
      (∏ p ∈ n.primeFactors, ((p : ℚ) - 1)) / (∏ p ∈ n.primeFactors, (p : ℚ)) := by
    apply (div_le_div_iff₀ hmaxpos hPpos).mpr
    calc ((n.minFac : ℚ) - 1) * ∏ p ∈ n.primeFactors, (p : ℚ)
        ≤ (n.maxPrimeFac : ℚ) * ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := hcross
      _ = (∏ p ∈ n.primeFactors, ((p : ℚ) - 1)) * n.maxPrimeFac := by ring
  -- the totient product formula, repackaged as a ratio of products
  rw [Nat.totient_eq_mul_prod_factors]
  have hfac : ∀ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) = ((p : ℚ) - 1) / p := by
    intro p hp
    have hpp : (p : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne.symm
    rw [sub_div, div_self hpp, one_div]
  have hprodform : ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) =
      (∏ p ∈ n.primeFactors, ((p : ℚ) - 1)) / (∏ p ∈ n.primeFactors, (p : ℚ)) :=
    calc ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹)
        = ∏ p ∈ n.primeFactors, (((p : ℚ) - 1) / p) := Finset.prod_congr rfl hfac
      _ = (∏ p ∈ n.primeFactors, ((p : ℚ) - 1)) / (∏ p ∈ n.primeFactors, (p : ℚ)) :=
          Finset.prod_div_distrib _ _
  rw [hprodform]
  calc ((n.minFac : ℚ) - 1) / n.maxPrimeFac * n
      ≤ (∏ p ∈ n.primeFactors, ((p : ℚ) - 1)) / (∏ p ∈ n.primeFactors, (p : ℚ)) * n :=
        mul_le_mul_of_nonneg_right hratio hnpos.le
    _ = n * ((∏ p ∈ n.primeFactors, ((p : ℚ) - 1)) / (∏ p ∈ n.primeFactors, (p : ℚ))) :=
        mul_comm _ _

lemma quad_ge_one {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℚ) ≤ (r : ℚ) ^ 2 - r - 1 := by
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℚ) < r := by linarith
  have hsq : 2 * (r : ℚ) ≤ (r : ℚ) ^ 2 := by
    calc 2 * (r : ℚ) ≤ r * r := mul_le_mul_of_nonneg_right hr2 hrpos.le
      _ = (r : ℚ) ^ 2 := (sq _).symm
  linarith

lemma le_pow_two_add_one {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    (r : ℚ) ≤ (r : ℚ) ^ (2 * t + 1) := by
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  calc (r : ℚ) = (r : ℚ) ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ (r : ℚ) ^ (2 * t + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)

lemma pow_ratio_cross_le {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    ((r : ℚ) + 1) * ((r : ℚ) ^ (2 * t + 1) + 1) ≤ (r : ℚ) ^ (2 * t + 3) + 1 := by
  have hpowpos : (0 : ℚ) ≤ (r : ℚ) ^ (2 * t + 1) := by positivity
  have hkey : (r : ℚ) ≤ (r : ℚ) ^ (2 * t + 1) * ((r : ℚ) ^ 2 - r - 1) := by
    calc (r : ℚ) ≤ (r : ℚ) ^ (2 * t + 1) := le_pow_two_add_one hr t
      _ = (r : ℚ) ^ (2 * t + 1) * 1 := (mul_one _).symm
      _ ≤ (r : ℚ) ^ (2 * t + 1) * ((r : ℚ) ^ 2 - r - 1) :=
          mul_le_mul_of_nonneg_left (quad_ge_one hr) hpowpos
  have hexp : (r : ℚ) ^ (2 * t + 3) = (r : ℚ) ^ 2 * (r : ℚ) ^ (2 * t + 1) := by
    rw [show 2 * t + 3 = 2 + (2 * t + 1) from by ring, pow_add]
  have ringid : (r : ℚ) ^ 2 * (r : ℚ) ^ (2 * t + 1) + 1 -
      ((r : ℚ) + 1) * ((r : ℚ) ^ (2 * t + 1) + 1)
      = (r : ℚ) ^ (2 * t + 1) * ((r : ℚ) ^ 2 - r - 1) - r := by ring
  rw [hexp]
  linarith [hkey, ringid]

lemma pow_ratio_le_inv_add_one {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    ((r : ℚ) ^ (2 * t + 1) + 1) / ((r : ℚ) ^ (2 * t + 3) + 1) ≤ 1 / ((r : ℚ) + 1) := by
  have hr0 : 0 < r := by omega
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr0
  have hden1 : (0 : ℚ) < (r : ℚ) ^ (2 * t + 3) + 1 := by positivity
  have hden2 : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  calc ((r : ℚ) ^ (2 * t + 1) + 1) * ((r : ℚ) + 1)
      = ((r : ℚ) + 1) * ((r : ℚ) ^ (2 * t + 1) + 1) := by ring
    _ ≤ (r : ℚ) ^ (2 * t + 3) + 1 := pow_ratio_cross_le hr t
    _ = 1 * ((r : ℚ) ^ (2 * t + 3) + 1) := by ring

lemma pow_ratio_cross_lt {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) ^ (2 * t + 1) + 1) < (r : ℚ) ^ (2 * t + 3) + 1 := by
  have hr0 : 0 < r := by omega
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr0
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hsq_lt : (r : ℚ) ^ 2 - r < (r : ℚ) ^ (2 * t + 2) + 1 := by
    have hsqle : (r : ℚ) ^ 2 ≤ (r : ℚ) ^ (2 * t + 2) :=
      pow_le_pow_right₀ hr1 (by omega)
    have hsub : (r : ℚ) ^ 2 - r < (r : ℚ) ^ 2 := by linarith [hrpos]
    have hstep : (r : ℚ) ^ (2 * t + 2) < (r : ℚ) ^ (2 * t + 2) + 1 := by linarith
    linarith
  have hexp : (r : ℚ) ^ (2 * t + 3) = (r : ℚ) ^ 2 * (r : ℚ) ^ (2 * t + 1) := by
    rw [show 2 * t + 3 = 2 + (2 * t + 1) from by ring, pow_add]
  have hexp2 : (r : ℚ) ^ (2 * t + 2) = (r : ℚ) * (r : ℚ) ^ (2 * t + 1) := by
    rw [show 2 * t + 2 = 1 + (2 * t + 1) from by ring, pow_add, pow_one]
  have ringid : (r : ℚ) ^ 2 * (r : ℚ) ^ (2 * t + 1) + 1 -
      (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) ^ (2 * t + 1) + 1)
      = (r : ℚ) ^ (2 * t + 1) * r + 1 - ((r : ℚ) ^ 2 - r) := by ring
  rw [hexp]
  rw [hexp2] at hsq_lt
  linarith [hsq_lt, ringid]

/-- The strict ratio form: `(r^{2t+1}+1)/(r^{2t+3}+1) < 1/(r(r−1))` for `r ≥ 2`. -/
lemma pow_ratio_lt_inv_mul_pred {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    ((r : ℚ) ^ (2 * t + 1) + 1) / ((r : ℚ) ^ (2 * t + 3) + 1) < 1 / ((r : ℚ) * ((r : ℚ) - 1)) := by
  have hr0 : 0 < r := by omega
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr0
  have hden1 : (0 : ℚ) < (r : ℚ) ^ (2 * t + 3) + 1 := by positivity
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hrm1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
  have hden2 : (0 : ℚ) < (r : ℚ) * ((r : ℚ) - 1) := mul_pos hrpos hrm1
  rw [div_lt_div_iff₀ hden1 hden2]
  calc ((r : ℚ) ^ (2 * t + 1) + 1) * ((r : ℚ) * ((r : ℚ) - 1))
      = (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) ^ (2 * t + 1) + 1) := by ring
    _ < (r : ℚ) ^ (2 * t + 3) + 1 := pow_ratio_cross_lt hr t
    _ = 1 * ((r : ℚ) ^ (2 * t + 3) + 1) := by ring

/-- Monotonicity of `x ↦ 1/(x(x−1))` in the integer argument: for `2 ≤ q ≤ r`,
`1/(r(r−1)) ≤ 1/(q(q−1))`. -/
lemma inv_mul_pred_antitone {q r : ℕ} (hq : 2 ≤ q) (hqr : q ≤ r) :
    1 / ((r : ℚ) * ((r : ℚ) - 1)) ≤ 1 / ((q : ℚ) * ((q : ℚ) - 1)) := by
  have hqq : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hrr : (2 : ℚ) ≤ r := by exact_mod_cast (hq.trans hqr)
  have hqrq : (q : ℚ) ≤ r := by exact_mod_cast hqr
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
  have hqpos : (0 : ℚ) < q := by linarith
  have hrpos : (0 : ℚ) < r := by linarith
  have hprodle : (q : ℚ) * ((q : ℚ) - 1) ≤ (r : ℚ) * ((r : ℚ) - 1) := by
    exact mul_le_mul hqrq (by linarith) hq1.le hrpos.le
  have hprodpos : (0 : ℚ) < (q : ℚ) * ((q : ℚ) - 1) := mul_pos hqpos hq1
  have hprodposr : (0 : ℚ) < (r : ℚ) * ((r : ℚ) - 1) := mul_pos hrpos hr1
  exact one_div_le_one_div_of_le hprodpos hprodle

/-- The `p = 2` certificate, nonstrict form: for `4 ≤ n` in the rationals,
`(2(n/2)²+1)/3 + n²/4 ≤ (7/11)·(2n²+1)/3`.  Linear in `n²`; the difference
is `(4/33) − n²/132 ≤ 0` exactly when `n² ≥ 16`, equality at `n = 4`. -/
lemma cert_p2 {n : ℚ} (hn : 4 ≤ n) :
    (2 * (n / 2) ^ 2 + 1) / 3 + n ^ 2 / 4 ≤ (7 / 11) * ((2 * n ^ 2 + 1) / 3) := by
  have hn2 : (16 : ℚ) ≤ n ^ 2 := by
    calc (16 : ℚ) = 4 ^ 2 := by norm_num
      _ ≤ n ^ 2 := by
          apply pow_le_pow_left₀ (by norm_num) hn 2
  linarith [hn2]

/-- The `p = 3`, index-2 certificate, nonstrict form: for `4 ≤ X`, `9 ≤ Y`,
`(X/2+1)(3Y+1)/12 + XY/6 ≤ (7/11)·((2X+1)/3)·((3Y+1)/4)`.
The absorption `(7/264)XY ≥ (7/66)Y` at `X ≥ 4` dominates the negative
`Y` coefficient; strictness is not needed. -/
lemma cert_p3_index2 {X Y : ℚ} (hX : 4 ≤ X) (hY : 9 ≤ Y) :
    (X / 2 + 1) * (3 * Y + 1) / 12 + X * Y / 6 ≤
      (7 / 11) * ((2 * X + 1) / 3) * ((3 * Y + 1) / 4) := by
  have hY0 : (0 : ℚ) ≤ Y := by linarith
  have habsorb : 4 * Y ≤ X * Y := mul_le_mul_of_nonneg_right hX hY0
  linarith [habsorb, hX, hY]

/-- The `p = 3`, index-3 certificate, nonstrict form: for `4 ≤ X`, `9 ≤ Y`,
`((2X+1)/3)((Y/3+1)/4) + 2XY/9 ≤ (7/11)·((2X+1)/3)·((3Y+1)/4)`.
The absorption `(4/99)XY ≥ (36/99)X` at `Y ≥ 9` dominates the negative
`X` coefficient. -/
lemma cert_p3_index3 {X Y : ℚ} (hX : 4 ≤ X) (hY : 9 ≤ Y) :
    ((2 * X + 1) / 3) * ((Y / 3 + 1) / 4) + 2 * (X * Y) / 9 ≤
      (7 / 11) * ((2 * X + 1) / 3) * ((3 * Y + 1) / 4) := by
  have hX0 : (0 : ℚ) ≤ X := by linarith
  have habsorb : 9 * X ≤ X * Y := by
    calc 9 * X ≤ Y * X := mul_le_mul_of_nonneg_right hY hX0
      _ = X * Y := by ring
  linarith [habsorb, hX, hY]

/-- Every element of `cyclicZMod 2` squares to one — the group is the
multiplicative wrapper of `ZMod 2`, where `x + x = 0` by finite enumeration. -/
lemma sq_eq_one_cyclicZMod_two (x : cyclicZMod 2) : x ^ 2 = 1 := by
  rw [sq]
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := by simp
  conv_lhs => rw [hx]
  rw [← ofAdd_add]
  have hgen : ∀ y : ZMod 2, y + y = 0 := by
    intro y
    fin_cases y <;> rfl
  have h : Multiplicative.toAdd x + Multiplicative.toAdd x = (0 : ZMod 2) := hgen _
  rw [h]
  rfl

/-- Every element of the Klein group `cyclicZMod 2 × cyclicZMod 2` squares to one. -/
lemma sq_eq_one_klein (x : cyclicZMod 2 × cyclicZMod 2) : x ^ 2 = 1 := by
  rw [sq]
  apply Prod.ext
  · have : (x * x).1 = x.1 * x.1 := rfl
    rw [this]
    have h := sq_eq_one_cyclicZMod_two x.1
    rw [sq] at h
    exact h
  · have : (x * x).2 = x.2 * x.2 := rfl
    rw [this]
    have h := sq_eq_one_cyclicZMod_two x.2
    rw [sq] at h
    exact h

/-- The order of every non-identity element of the Klein group is exactly 2. -/
lemma orderOf_eq_two_of_ne_one_klein {x : cyclicZMod 2 × cyclicZMod 2} (hx : x ≠ 1) :
    orderOf x = 2 := by
  have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (sq_eq_one_klein x)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) hx
  · exact h2

/-- The Klein numeral: `ψ(C₂ × C₂) = 7`.  Not a `psiC` value — the group is
non-cyclic — computed by exponent-2 enumeration: one identity plus three
elements of order 2. -/
lemma psi_klein : psi (cyclicZMod 2 × cyclicZMod 2) = 7 := by
  classical
  have hcard : Fintype.card (cyclicZMod 2 × cyclicZMod 2) = 4 := by
    rw [Fintype.card_prod]
    have h2 : Fintype.card (cyclicZMod 2) = 2 := by
      change Fintype.card (Multiplicative (ZMod 2)) = 2
      rw [Fintype.card_multiplicative]
      exact ZMod.card 2
    rw [h2]
  have hone_mem : (1 : cyclicZMod 2 × cyclicZMod 2) ∈
      (Finset.univ : Finset (cyclicZMod 2 × cyclicZMod 2)) := Finset.mem_univ 1
  have hsplit := Finset.add_sum_erase _ (fun g => orderOf g) hone_mem
  have honerase : ∑ g ∈ Finset.univ.erase (1 : cyclicZMod 2 × cyclicZMod 2), orderOf g = 6 := by
    have hall : ∀ g ∈ Finset.univ.erase (1 : cyclicZMod 2 × cyclicZMod 2), orderOf g = 2 := by
      intro g hg
      have hgne : g ≠ 1 := by
        have := Finset.mem_erase.mp hg
        exact this.1
      exact orderOf_eq_two_of_ne_one_klein hgne
    calc ∑ g ∈ Finset.univ.erase (1 : cyclicZMod 2 × cyclicZMod 2), orderOf g
        = ∑ g ∈ Finset.univ.erase (1 : cyclicZMod 2 × cyclicZMod 2), 2 :=
          Finset.sum_congr rfl hall
      _ = 6 := by
          rw [Finset.sum_const]
          have hc : (Finset.univ.erase (1 : cyclicZMod 2 × cyclicZMod 2)).card = 3 := by
            rw [Finset.card_erase_of_mem hone_mem, Finset.card_univ, hcard]
          rw [hc]
          rfl
  have h1 : orderOf (1 : cyclicZMod 2 × cyclicZMod 2) = 1 := orderOf_one
  rw [h1, honerase] at hsplit
  show ∑ g ∈ (Finset.univ : Finset (cyclicZMod 2 × cyclicZMod 2)), orderOf g = 7
  rw [← hsplit]

end PsiQ2
