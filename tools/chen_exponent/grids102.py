# Brief 102 generator (notes §57): evidence and Lean tables for (13/96, 29/100) and (1/8, 147/500).
# `python3 tools/chen_exponent/grids102.py` prints the grid and exact margins (evidence);
# `... emit` writes the margin files and the column lemmas to tmp/b102/ (gitignored), from
# which ChenMargin1396/8b.lean and the column sections of SwitchedGrid1396/8b.lean were built.
# Every number written to Lean is an exact rational computed here from the same definitions
# as the Lean ones; Lean re-checks each with norm_num.
from fractions import Fraction as F
import math, sys

def expPoly(x):
    s = F(0); t = F(1)
    for m in range(14):
        s += t; t = t * x / (m + 1)
    return s
def logup(y, scale=10**8):
    k = max(0, math.ceil(math.log(float(y)) * scale))
    while y > expPoly(F(k, scale)): k += 1
    while k > 0 and y <= expPoly(F(k - 1, scale)): k -= 1
    return F(k, scale)
def loglow_half(y, scale=10**8):
    # largest x = k/scale with (expPoly x + x^14*15/(14!*14))^2 <= y
    k = int(math.log(float(y)) / 2 * scale)
    tail = F(15, 87178291200 * 14)
    while (expPoly(F(k, scale)) + F(k, scale)**14 * tail)**2 > y: k -= 1
    while (expPoly(F(k + 1, scale)) + F(k + 1, scale)**14 * tail)**2 <= y: k += 1
    return F(k, scale)
def ceilq(x, scale=10**9): return F(math.ceil(x * scale), scale)
def q(x):
    x = F(x)
    return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
def qn(x):
    x = F(x)
    return f"{x.numerator} / {x.denominator}" if x.denominator != 1 else f"{x.numerator}"

TH = F(499, 1000)

INST = {
 '1396': dict(al=F(13,96), be=F(29,100), tc=F(2001,2000), alS="13 / 96", beS="29 / 100",
   P="grid1396", ns="SwitchedGrid1396", dens="switchedDensity1396", c2=F(1,100),
   n1=62, n2=18,
   a=lambda i: max(F(13,96), F(54+i,400)),
   b=lambda i,k,a: min(F(116+k,400), (F(2001,2000)-a(i))/2),
   K=lambda i: (116-i)//2,
   a2=lambda i: min(F(116+i,400), F(2001,6000)),
   b2=lambda i,k,a2: min(F(116+i+k,400), (F(2001,2000)-a2(i))/2),
   K2=lambda i: (54-3*i)//2),
 '8b': dict(al=F(1,8), be=F(147,500), tc=F(201,200), alS="1 / 8", beS="147 / 500",
   P="gridB8", ns="SwitchedGrid8b", dens="switchedDensity8b", c2=F(3,200),
   n1=68, n2=17,
   a=lambda i: min(F(50+i,400), F(147,500)),
   b=lambda i,k,a: min(max(F(147,500), F(117+k,400)), (F(201,200)-a(i))/2),
   K=lambda i: (119-i)//2,
   a2=lambda i: max(F(147,500), F(117+i,400)),
   b2=lambda i,k,a2: min(max(a2(i), F(117+i+k,400)), (F(201,200)-a2(i))/2),
   K2=lambda i: (52-3*i)//2),
}

def colsum(a, b, i, K):
    return sum((a(i+1)/a(i)-1)*(b(i,k+1,a)/b(i,k,a)-1)/(1-a(i+1)-b(i,k+1,a)) for k in range(K(i)))

def numerics(tag):
    d = INST[tag]
    c1 = [ceilq(colsum(d['a'], d['b'], i, d['K'])) for i in range(d['n1'])]
    c2 = [ceilq(colsum(d['a2'], d['b2'], i, d['K2'])) for i in range(d['n2'])]
    D0 = F(math.ceil(sum(c1) * 10**7), 10**7); D1 = F(math.ceil(sum(c2) * 10**7), 10**7)
    # bracket pieces
    al, be = d['al'], d['be']
    S = TH / al
    xS1 = loglow_half(S - 1)
    Q = be * (TH - al) / (al * (TH - be))
    rS2 = logup(Q)
    coefF = 6 * al / F(2994, 1000)
    gridM = 2 * (2 * xS1 / S) - rS2 / S - 2 * coefF * (D0 / 2 + D1)
    return dict(c1=c1, c2=c2, D0=D0, D1=D1, S=S, xS1=xS1, Q=Q, rS2=rS2, coefF=coefF, gridM=gridM)

def tables(al, be, n1, n2):
    """delta1 table on [al, be] in n1 equal steps, delta2 on [be, 1/3] in n2 steps."""
    out1 = []; C = F(0); pts = [al + (be - al) * F(i, n1) for i in range(n1 + 1)]
    for i in range(1, n1 + 1):
        lo, hi = pts[i-1], pts[i]
        r = logup((1 - lo - be) / be)
        C = ceilq(C + (hi - lo) * (r / (lo * (1 - lo))))
        out1.append((lo, hi, r, C))
    D1 = C
    out2 = []; C = F(0); pts2 = [be + (F(1,3) - be) * F(i, n2) for i in range(n2 + 1)]
    for i in range(1, n2 + 1):
        lo, hi = pts2[i-1], pts2[i]
        r = logup((1 - 2*lo) / lo)
        C = ceilq(C + (hi - lo) * (r / (lo * (1 - lo))))
        out2.append((lo, hi, r, C))
    return out1, D1, out2, C

def exact_margin_lower(tag, n1, n2):
    d = INST[tag]; N = numerics(tag)
    t1, d1, t2, d2 = tables(d['al'], d['be'], n1, n2)
    M = 2 * N['xS1'] / N['S'] - N['rS2'] / N['S'] / 2 - N['coefF'] * (d1 / 2 + d2)
    return M, t1, d1, t2, d2

if __name__ == '__main__':
    for tag in INST:
        N = numerics(tag)
        print(tag, 'D0', float(N['D0']), 'D1', float(N['D1']), 'gridM(doubled)', float(N['gridM']),
              '>= c2', N['gridM'] >= INST[tag]['c2'])
        for n1, n2 in [(20, 6), (30, 8), (40, 10)]:
            M, *_ = exact_margin_lower(tag, n1, n2)
            print('   exact margin lower', n1, n2, float(M))

# ------------------------------------------------------------------ Lean emitters
HEAD_MARGIN = '''import PsiQ2.SophieGermain.LowerBound.ChenNumericsGen

/-!
# Brief 102: Chen's constant comparison at `(α, β) = ({alS}, {beS})`

This file proves `{cS} ⩽ chenMarginGen ({alS}) ({beS}) (1/1000)` (`{mname}`), the exact
margin (with the densities `δ₁`, `δ₂`) at sifting exponent `α = {alS}`, switching exponent
`β = {beS}` and sieve level `x^{{499/1000}}`, as Brief 97's `chenMargin8_ge` does at
`(1/8, 3/10)`. The branches (our analysis, checked here in Lean):
* `θ/α = {Sf}`, in `[2, 4]`, so `f₀(θ/α) = log(θ/α − 1)/(θ/α)` (`{pre}_sieveSmallF0_ge`);
* on `t ∈ [α, β]` the argument `(θ − t)/α` lies in `[{u1}, {u0}] ⊆ [1, 3]`, so `F₀ = 1/u` and
  the `S₂` integral has the closed form of `ChenNumericsGen.chenS2_integral_eq`;
* the switched coefficient is `6α·F₀(2.994) = 6α/2.994`;
* `δ₁` and `δ₂` are bounded by upper step sums, {n1} and {n2} equal steps, with rational upper
  bounds for `log` (`{pre}_delta1_le`, `{pre}_delta2_le`).

The interval value (`tools/chen_exponent/frontier.py`) is `{emf}`. **Unconditional**, an
inequality about explicit real functions; by itself it makes no statement about primes. The
count needs the margin with the grid densities instead (the grid file of this instance).
-/

namespace PsiQ2.{mns}

open Real intervalIntegral MeasureTheory Set PsiQ2.ChenMargin PsiQ2.ChenMarginGeneral
  PsiQ2.ChenNumericsGen
'''

def emit_margin(tag, n1, n2, cS, mname, mns, pre, emf, reuse_f0=None):
    d = INST[tag]; N = numerics(tag)
    al, be = d['al'], d['be']
    M, t1, d1, t2, d2 = exact_margin_lower(tag, n1, n2)
    c = F(cS.replace(' ', '').split('/')[0]) / F(cS.replace(' ', '').split('/')[1])
    assert M >= c, (tag, float(M))
    S = N['S']
    L = [HEAD_MARGIN.format(alS=d['alS'], beS=d['beS'], cS=cS, mname=mname, Sf=f"{float(S):.6f}",
                            pre=pre, u1=f"{float((TH-be)/al):.4f}", u0=f"{float((TH-al)/al):.4f}",
                            n1=n1, n2=n2, emf=emf, mns=mns)]
    w = L.append
    w(f'''/-! ### The main term -/

theorem {pre}_arg : (499 / 1000 : ℝ) / ({d['alS']}) = {qn(S)} := by norm_num

/-- `f₀(θ/α) ⩾ 2·{float(N['xS1']):.8f}/(θ/α)`, on the branch `f₀(s) = log(s − 1)/s`. -/
theorem {pre}_sieveSmallF0_ge :
    2 * {q(N['xS1'])} / ({qn(S)}) ≤ sieveSmallF0 ({qn(S)}) := by
  rw [sieveSmallF0_of_mem (by norm_num) (by norm_num)]
  have hl : 2 * {q(N['xS1'])} ≤ Real.log ({qn(S)} - 1) := by
    rw [show ({qn(S)} : ℝ) - 1 = {qn(S-1)} by norm_num]
    exact two_mul_le_log_of (by norm_num) (by norm_num) (by norm_num [expPoly])
  exact div_le_div_of_nonneg_right hl (by norm_num)

/-! ### The `S₂` integral -/

theorem {pre}_S2_arg :
    ({d['beS']} : ℝ) * (499 / 1000 - {d['alS']}) / ({d['alS']} * (499 / 1000 - {d['beS']})) =
      {qn(N['Q'])} := by norm_num

/-- `log({qn(N['Q'])}) ⩽ {qn(N['rS2'])}`. -/
theorem {pre}_log_S2_le : Real.log ({qn(N['Q'])}) ≤ {q(N['rS2'])} :=
  log_le_of_le_expPoly (by norm_num) (by norm_num) (by norm_num [expPoly])

/-- **The `S₂` integral at `({d['alS']}, {d['beS']})`**, from `chenS2_integral_eq`. -/
theorem {pre}_S2_eq :
    ∫ t in ({d['alS']} : ℝ)..({d['beS']}), sieveF0 ((499 / 1000 - t) / ({d['alS']})) / t =
      Real.log ({qn(N['Q'])}) / ({qn(S)}) := by
  rw [chenS2_integral_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num), {pre}_S2_arg,
    {pre}_arg]

/-! ### `δ₁({d['alS']}, {d['beS']})`, {n1} steps -/

theorem {pre}_d1_tab_0 :
    ∫ a in ({d['alS']} : ℝ)..({d['alS']}), chenD1G ({d['beS']}) a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]
''')
    for i, (lo, hi, r, C) in enumerate(t1, 1):
        hiS = d['beS'] if hi == be else qn(hi)
        w(f'''theorem {pre}_d1_tab_{i} :
    ∫ a in ({d['alS']} : ℝ)..({hiS}), chenD1G ({d['beS']}) a ≤ {q(C)} :=
  (ChenMargin.chain_step (b := {qn(lo)}) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := {d['alS']}) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) {pre}_d1_tab_{i-1}
    (fun a ha => chenD1G_le (lo := {qn(lo)}) (hi := {hiS}) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := {q(r)}) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)
''')
    w(f'''/-- **`δ₁({d['alS']}, {d['beS']})`**, from {n1} steps: at most `{float(d1):.9f}`. -/
theorem {pre}_delta1_le : chenDelta1Gen ({d['alS']}) ({d['beS']}) ≤ {q(d1)} := by
  rw [chenDelta1Gen_eq_D1G (by norm_num) (by norm_num) (by norm_num)]
  exact {pre}_d1_tab_{n1}

/-! ### `δ₂({d['beS']})`, {n2} steps -/

theorem {pre}_d2_tab_0 :
    ∫ a in ({d['beS']} : ℝ)..({d['beS']}), ChenMargin8.chen8D2 a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]
''')
    for i, (lo, hi, r, C) in enumerate(t2, 1):
        hiS = "1 / 3" if hi == F(1,3) else qn(hi)
        w(f'''theorem {pre}_d2_tab_{i} :
    ∫ a in ({d['beS']} : ℝ)..({hiS}), ChenMargin8.chen8D2 a ≤ {q(C)} :=
  (ChenMargin.chain_step (b := {qn(lo)}) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) {pre}_d2_tab_{i-1}
    (fun a ha => chenD2G_le (lo := {qn(lo)}) (hi := {hiS}) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := {q(r)}) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)
''')
    w(f'''/-- **`δ₂({d['beS']})`**, from {n2} steps: at most `{float(d2):.9f}`. -/
theorem {pre}_delta2_le : chenDelta2Gen ({d['beS']}) ≤ {q(d2)} := by
  rw [chenDelta2Gen_eq_D2 (by norm_num) (by norm_num)]
  exact {pre}_d2_tab_{n2}

/-! ### The comparison -/

/-- **Chen's constant comparison at `({d['alS']}, {d['beS']})`**:
`{cS} ⩽ M({d['alS']}, {d['beS']}, 1/1000)`. Unconditional; the interval value is `{emf}`.
A margin, not the endpoint. -/
theorem {mname} : ({cS} : ℝ) ≤ chenMarginGen ({d['alS']}) ({d['beS']}) (1 / 1000) := by
  unfold chenMarginGen
  simp only [show (1 / 2 - 1 / 1000 : ℝ) = 499 / 1000 by norm_num]
  rw [{pre}_S2_eq, {pre}_arg]
  have hF : sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact sieveF0_of_le (by norm_num)
  rw [hF]
  have h1 := {pre}_sieveSmallF0_ge
  have h2 := {pre}_log_S2_le
  have h3 := {pre}_delta1_le
  have h4 := {pre}_delta2_le
  have h2' : Real.log ({qn(N['Q'])}) / ({qn(S)}) ≤ {q(N['rS2'])} / ({qn(S)}) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.{mns}
''')
    return '\n'.join(L)

def emit_cols(name, P, colname, aname, bname, n, K, avals, extra_simp, tag_suffix, valfn):
    out = []
    for i in range(n):
        v = valfn(i)
        out.append(f'''theorem {P}_{colname}_{i} : {P}Col{tag_suffix} {i} ≤ {qn(v)} := by
  have h0 : {aname} {i} = {q(avals(i))} := by norm_num [{aname}, {extra_simp}]
  have h1 : {aname} {i+1} = {q(avals(i+1))} := by norm_num [{aname}, {extra_simp}]
  simp only [{P}Col{tag_suffix}, {bname}, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]
''')
    return out

def emit_grid(tag):
    d = INST[tag]; N = numerics(tag); P = d['P']; ns = d['ns']; D = d['dens']
    assert N['gridM'] >= d['c2']
    return dict(N=N, P=P, ns=ns, D=D,
        cols1=emit_cols('', P, 'col', P+'a', P+'b', d['n1'], d['K'], d['a'], 'max_def, min_def', '', lambda i: N['c1'][i]),
        cols2=emit_cols('', P, 'col2', P+'a2', P+'b2', d['n2'], d['K2'], d['a2'], 'max_def, min_def', '2', lambda i: N['c2'][i]))

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'emit':
    open('tmp/b102/ChenMargin1396.lean', 'w', encoding='utf-8', newline='\n').write(
        emit_margin('1396', 40, 10, '1 / 200', 'chenMargin1396_ge', 'ChenMargin1396', 'cm1396',
                    '≈ 0.00762'))
    open('tmp/b102/ChenMargin8b.lean', 'w', encoding='utf-8', newline='\n').write(
        emit_margin('8b', 40, 10, '1 / 100', 'chenMargin8b_ge', 'ChenMargin8b', 'cm8b', '≈ 0.0122'))
    for tag in INST:
        g = emit_grid(tag)
        open(f'tmp/b102/cols_{tag}.lean', 'w', encoding='utf-8', newline='\n').write(
            '\n'.join(g['cols1']) + '\n#####\n' + '\n'.join(g['cols2']))
        print(tag, 'D0', g['N']['D0'], 'D1', g['N']['D1'], 'xS1', g['N']['xS1'], 'rS2', g['N']['rS2'],
              'Q', g['N']['Q'], 'S', g['N']['S'], 'gridM', float(g['N']['gridM']))
