# -*- coding: utf-8 -*-
# Generator for the refined convolution-induction levels (scratch tooling,
# not part of the proof).  Emits Lean text assembled into
# PsiQ2/SophieGermain/SharpenedErrorRefined.lean.
from fractions import Fraction


def coeffs_for(level):
    c = [Fraction(1)]
    for k in range(2, level + 1):
        prev = c
        new = []
        for j in range(0, len(prev) + 1):
            v = Fraction(0)
            if 0 <= j - 1 < len(prev):
                v += prev[j - 1] / j
            if j < len(prev):
                v += prev[j]
            new.append(v)
        c = new
    return c


def cstr(f):
    if f.denominator == 1:
        return f"({f.numerator} : ℝ)"
    return f"(({f.numerator} : ℝ)/{f.denominator})"


def poly_tex(coeffs, var):
    terms = []
    for i in range(len(coeffs) - 1, -1, -1):
        terms.append(f"{cstr(coeffs[i])} * ({var})^{i}")
    return " + ".join(terms)


NAMES = {2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six'}


def gen_transport(level):
    coeffs = coeffs_for(level)
    nm = NAMES[level]
    P0 = poly_tex(coeffs, "(Real.log u₀)")
    P1 = poly_tex(coeffs, "(Real.log u₁)")

    def expanded(varu, varl):
        terms = []
        for i in range(len(coeffs) - 1, -1, -1):
            terms.append(f"{cstr(coeffs[i])} * ({varu} * ({varl})^{i})")
        return " + ".join(terms)

    out = f"""/-- Monotonicity of `u * Q{level}(log u)` on `[1, ∞)`, termwise. -/
theorem transport_{nm} {{u₀ u₁ : ℝ}} (h1 : 1 ≤ u₀) (h : u₀ ≤ u₁) :
    u₀ * ({P0}) ≤ u₁ * ({P1}) := by
"""
    for i in range(len(coeffs) - 1, -1, -1):
        out += (f"  have m{i} := scaled_mul_pow_log_mono {cstr(coeffs[i])} "
                f"(by norm_num) {i} h1 h\n")
    out += f"""  have e0 : u₀ * ({P0}) = {expanded('u₀', '(Real.log u₀)')} := by ring
  have e1 : u₁ * ({P1}) = {expanded('u₁', '(Real.log u₁)')} := by ring
  rw [e0, e1]
  linarith [{', '.join('m' + str(i) for i in range(len(coeffs) - 1, -1, -1))}]

"""
    return out


def gen_level(level):
    coeffs_prev = coeffs_for(level - 1)
    coeffs = coeffs_for(level)
    nm = NAMES[level]
    nmp = NAMES.get(level - 1, 'one')
    Pt = poly_tex(coeffs, "(Real.log y)")
    Pm = poly_tex(coeffs_prev, "(Real.log ((y:ℝ)/m))")
    out = f"""/-- Refined cardinality bound for length-{level} tuples. -/
theorem card_{nm}_refined (y : ℕ) (hy : 1 ≤ y) :
    ((positiveMulTupleLE {level} y).card : ℝ) ≤ (y : ℝ) * ({Pt}) := by
  have hrec := card_positiveMulTupleLE_succ_le_sum {level - 1} y
  have hcast : ((positiveMulTupleLE {level} y).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE {level - 1} (y / m)).card : ℝ) := by
    have h1 : ((positiveMulTupleLE {level} y).card : ℝ) ≤
        ((∑ m ∈ Finset.Icc 1 y, (positiveMulTupleLE {level - 1} (y / m)).card : ℕ) : ℝ) := by
      exact_mod_cast hrec
    rw [Nat.cast_sum] at h1
    exact h1
"""
    if level == 2:
        out += """  have hterm : ∀ m ∈ Finset.Icc 1 y,
      ((positiveMulTupleLE 1 (y / m)).card : ℝ) ≤ (y : ℝ) / m := by
    intro m hm
    have hcard1 := card_positiveMulTupleLE_one_le (y / m)
    have hcast1 : ((positiveMulTupleLE 1 (y / m)).card : ℝ) ≤ ((y / m : ℕ) : ℝ) := by
      exact_mod_cast hcard1
    exact hcast1.trans Nat.cast_div_le
"""
    else:
        prev_at_floor = poly_tex(coeffs_prev, "(Real.log ((y / m : ℕ) : ℝ))")
        out += f"""  have hterm : ∀ m ∈ Finset.Icc 1 y,
      ((positiveMulTupleLE {level - 1} (y / m)).card : ℝ) ≤ (y : ℝ) / m * ({Pm}) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmy : m ≤ y := (Finset.mem_Icc.mp hm).2
    have hd1 : 1 ≤ y / m := (Nat.one_le_div_iff (by omega : 0 < m)).mpr hmy
    have hu1 : (1 : ℝ) ≤ ((y / m : ℕ) : ℝ) := by exact_mod_cast hd1
    have hule : ((y / m : ℕ) : ℝ) ≤ (y : ℝ) / m := Nat.cast_div_le
    have hk := card_{nmp}_refined (y / m) hd1
    calc ((positiveMulTupleLE {level - 1} (y / m)).card : ℝ)
        ≤ ((y / m : ℕ) : ℝ) * ({prev_at_floor}) := hk
      _ ≤ (y : ℝ) / m * ({Pm}) := transport_{nmp} hu1 hule
"""
    out += "  have hsum := Finset.sum_le_sum hterm\n"
    s = "Finset.Icc (1:ℕ) y"

    def wsum(i):
        return f"∑ m ∈ {s}, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^{i}"

    if level == 2:
        summand = "((y:ℝ)/m)"
        combo_terms = ["(1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)"]
    else:
        summand = f"((y:ℝ)/m * ({Pm}))"
        combo_terms = []
        for i in range(len(coeffs_prev) - 1, -1, -1):
            combo_terms.append(
                f"{cstr(coeffs_prev[i])} * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^{i})")
    def nest(ts):
        if len(ts) == 1:
            return ts[0]
        return ts[0] + " + (" + nest(ts[1:]) + ")"
    combo = nest(combo_terms)
    wcombo_terms = []
    for i in range(len(coeffs_prev) - 1, -1, -1):
        wcombo_terms.append(f"{cstr(coeffs_prev[i])} * ({wsum(i)})")
    wcombo = nest(wcombo_terms)
    nterms = len(coeffs_prev)
    out += f"""  have hexpand : ∑ m ∈ Finset.Icc 1 y, {summand} =
      (y : ℝ) * ({wcombo}) := by
    have pw : ∀ m ∈ Finset.Icc (1:ℕ) y, {summand} =
        (y : ℝ) * ({combo}) := by
      intro m hm
      ring
    rw [Finset.sum_congr rfl pw, ← Finset.mul_sum]
    congr 1
"""
    # calc chain for the inner combination
    def tterm(i):
        return f"{cstr(coeffs_prev[i])} * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^{i})"
    def sterm(i):
        return f"∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^{i}"
    idxs = list(range(len(coeffs_prev) - 1, -1, -1))

    def nested_terms(terms):
        if len(terms) == 1:
            return terms[0]
        return terms[0] + " + (" + nested_terms(terms[1:]) + ")"

    combo_nested = nested_terms([tterm(i) for i in idxs])
    target_nested = nested_terms([f"{cstr(coeffs_prev[i])} * ({sterm(i)})" for i in idxs])
    lines = []
    lines.append(f"    calc ∑ m ∈ Finset.Icc (1:ℕ) y, ({combo_nested})")
    if len(idxs) == 1:
        i0 = idxs[0]
        lines.append(f"      _ = {cstr(coeffs_prev[i0])} * ({sterm(i0)}) := by rw [← mul_sum]")
    else:
        i0 = idxs[0]
        rest_nested = nested_terms([tterm(i) for i in idxs[1:]])
        lines.append(f"      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, {tterm(i0)} +")
        lines.append(f"        ∑ m ∈ Finset.Icc (1:ℕ) y, ({rest_nested}) :=")
        lines.append("        Finset.sum_add_distrib")
        for pos in range(1, len(idxs) - 1):
            sub = idxs[pos]
            rest2 = nested_terms([tterm(i) for i in idxs[pos + 1:]])
            # right-nested: S_{i0} + (S_{i1} + (... + (S_{i(pos-1)} + (S_sub + S_rest))))
            innermost = (f"∑ m ∈ Finset.Icc (1:ℕ) y, {tterm(sub)} + "
                         f"∑ m ∈ Finset.Icc (1:ℕ) y, ({rest2})")
            parts_list = [f"∑ m ∈ Finset.Icc (1:ℕ) y, {tterm(i)}" for i in idxs[:pos]]
            parts_list.append(innermost)
            lines.append(f"      _ = {nested_terms(parts_list)} := by rw [Finset.sum_add_distrib]")
        factor_rewrites = ", ".join(["← mul_sum"] * len(idxs))
        lines.append(f"      _ = {target_nested} := by rw [{factor_rewrites}]")
    out += chr(10).join(lines) + chr(10)
    for i in range(len(coeffs_prev) - 1, -1, -1):
        out += f"  have hW{i} := weightedHarmonic_le {i} y hy\n"
    upper_terms = []
    for i in range(len(coeffs_prev) - 1, -1, -1):
        upper_terms.append(
            f"{cstr(coeffs_prev[i])} * ((Real.log y)^({i}+1)/({i}+1) + (Real.log y)^{i})")
    upper = " + ".join(upper_terms)
    out += f"""  have hynonneg : (0 : ℝ) ≤ y := by positivity
  have hcombined : (y : ℝ) * ({wcombo}) ≤ (y : ℝ) * ({upper}) := by
    apply mul_le_mul_of_nonneg_left _ hynonneg
"""
    for i in range(len(coeffs_prev) - 1, -1, -1):
        out += (f"    have s{i} := mul_le_mul_of_nonneg_left hW{i} "
                f"(by norm_num : (0 : ℝ) ≤ {cstr(coeffs_prev[i])})\n")
    out += (f"    linarith [{', '.join('s' + str(i) for i in range(len(coeffs_prev) - 1, -1, -1))}]\n")
    out += f"""  have hfinal : (y : ℝ) * ({upper}) = (y : ℝ) * ({Pt}) := by ring
  calc ((positiveMulTupleLE {level} y).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE {level - 1} (y / m)).card : ℝ) := hcast
    _ ≤ ∑ m ∈ Finset.Icc 1 y, {summand} := hsum
    _ = (y : ℝ) * ({wcombo}) := hexpand
    _ ≤ (y : ℝ) * ({upper}) := hcombined
    _ = (y : ℝ) * ({Pt}) := hfinal

"""
    return out


HEADER_PART = """
/-- The full weighted harmonic bound including the `d = 1` term:
`W_j(y) = Σ_{1 ≤ d ≤ y} (1/d)(log(y/d))^j ≤ (log y)^{j+1}/(j+1) + (log y)^j`. -/
theorem weightedHarmonic_le (j : ℕ) (y : ℕ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 y, (1 / (d : ℝ)) * (Real.log ((y : ℝ) / d)) ^ j ≤
      (Real.log y) ^ (j + 1) / (j + 1) + (Real.log y) ^ j := by
  have hsplit : Finset.Icc 1 y = insert 1 (Finset.Icc 2 y) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : 1 ∉ Finset.Icc 2 y := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  have hd1 : (1 / ((1 : ℕ) : ℝ)) * (Real.log ((y : ℝ) / ((1 : ℕ) : ℝ))) ^ j = (Real.log y) ^ j := by
    simp
  have htail := weighted_log_telescope j y hy
  linarith [hd1, htail]

/-- Monotonicity of `u * (log u)^i` on `[1, ∞)`. -/
theorem mul_pow_log_mono (i : ℕ) {u₀ u₁ : ℝ} (h1 : 1 ≤ u₀) (h : u₀ ≤ u₁) :
    u₀ * (Real.log u₀) ^ i ≤ u₁ * (Real.log u₁) ^ i := by
  have hl0 : 0 ≤ Real.log u₀ := Real.log_nonneg h1
  have h10 : (0 : ℝ) < u₀ := by linarith
  have hl1 : Real.log u₀ ≤ Real.log u₁ := Real.log_le_log h10 h
  have hp : (Real.log u₀) ^ i ≤ (Real.log u₁) ^ i := pow_le_pow_left₀ hl0 hl1 i
  exact mul_le_mul h hp (pow_nonneg hl0 i) (by linarith)

/-- Monotonicity of `c * u * (log u)^i` for nonnegative `c`. -/
theorem scaled_mul_pow_log_mono (c : ℝ) (hc : 0 ≤ c) (i : ℕ) {u₀ u₁ : ℝ}
    (h1 : 1 ≤ u₀) (h : u₀ ≤ u₁) :
    c * (u₀ * (Real.log u₀) ^ i) ≤ c * (u₁ * (Real.log u₁) ^ i) :=
  mul_le_mul_of_nonneg_left (mul_pow_log_mono i h1 h) hc

"""




def gen_endpoints():
    c6 = coeffs_for(6)
    Pt = poly_tex(c6, "(Real.log y)")
    out = f"""/-- Summatory ordered-factorization estimate at six factors, with the
refined polynomial leading coefficient 1/120. -/
theorem sum_tauSix_le_refined (y : ℕ) (hy : 1 ≤ y) :
    (∑ n ∈ Finset.Icc 1 y, (tauSix n : ℝ)) ≤ (y : ℝ) * ({Pt}) := by
  have hsumnat := sum_orderedFactorizationCount_eq_card_positiveMulTupleLE 6 y
  have hsumtau :
      (∑ n ∈ Finset.Icc 1 y, tauSix n) = (positiveMulTupleLE 6 y).card := by
    calc
      (∑ n ∈ Finset.Icc 1 y, tauSix n) =
          ∑ n ∈ Finset.Icc 1 y, orderedFactorizationCount 6 n := by
            refine Finset.sum_congr rfl fun n hn => ?_
            exact tauSix_eq_orderedFactorizationCount_six n
      _ = (positiveMulTupleLE 6 y).card := hsumnat
  have hsumreal : (∑ n ∈ Finset.Icc 1 y, (tauSix n : ℝ)) =
      ((positiveMulTupleLE 6 y).card : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hsumtau
    simpa using hcast
  rw [hsumreal]
  exact card_six_refined y hy

/-- The refined polylogarithmic bound for the weighted squarefree divisor sum
with local factor six-to-the-omega, leading coefficient 1/120 restored. -/
theorem sum_squarefree_six_pow_primeFactors_card_le_refined
    (y : ℕ) (hy : 1 ≤ y) :
    (∑ d ∈ (Finset.Icc 1 y).filter Squarefree,
        (6 : ℝ) ^ d.primeFactors.card) ≤ (y : ℝ) * ({Pt}) := by
  classical
  let SF : Finset ℕ := (Finset.Icc 1 y).filter Squarefree
  have hrewrite :
      (∑ d ∈ SF, (6 : ℝ) ^ d.primeFactors.card) =
        ∑ d ∈ SF, (tauSix d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
    have hnat := tauSix_eq_six_pow_primeFactors_card_of_squarefree hsq
    exact_mod_cast hnat.symm
  rw [hrewrite]
  have hsub : SF ⊆ Finset.Icc 1 y := by
    intro d hd
    exact (Finset.mem_filter.mp hd).1
  have hnonneg : ∀ d ∈ Finset.Icc 1 y, d ∉ SF → (0 : ℝ) ≤ tauSix d := by
    intro d hd1 hd2
    positivity
  have hextend :
      (∑ d ∈ SF, (tauSix d : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 y, (tauSix d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  exact hextend.trans (sum_tauSix_le_refined y hy)

"""
    return out


def main():
    parts = [HEADER_PART]
    for level in [2, 3, 4, 5]:
        parts.append(gen_transport(level))
    for level in [2, 3, 4, 5, 6]:
        parts.append(gen_level(level))
    parts.append(gen_endpoints())
    content = "".join(parts)
    with open('scripts/generated_levels.lean', 'w', encoding='utf-8') as f:
        f.write(content)
    print("generated bytes:", len(content))


if __name__ == '__main__':
    main()
