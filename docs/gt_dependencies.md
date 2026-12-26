# The two unformalised dependencies of Corollary 2 — extraction and consumption map

> **Status note (2026-12-26, gt-brief-07).** The `q = 2` case of [4]'s
> Theorem 9 — the one case this document's extraction deliberately left out
> of scope, because it passes through the exact-upper-bound paper — is
> **discharged**: `thm9Statement_proved : Thm9Statement`, the unscoped
> Theorem-9 inequality for **all** finite groups, is machine-checked in
> `lean/PsiQ2/General/Thm9Assembly.lean`, unconditional, with axiom audit
> exactly `[propext, Classical.choice, Quot.sound]`. The assembly is the
> `minFac` case split this document predicted: the even case rewrites
> through `hlmF 2 = 7/11` and applies `hlm711_theorem1` — Theorem 1 of
> arXiv:1610.03669, machine-checked in gt-brief-07 — and the odd case is the
> frozen `thm9StatementOdd_proved` verbatim. **The track's last known
> honesty gap is closed**: no part of the project's consumption of [4] rests
> on a cited-but-unformalized input any longer. The note is additive; the
> extraction below is unchanged.

> **Status note (2026-12-25, gt-brief-04).** Corollary 2 is **assembled**:
> `HlmCorollary2Statement` — both halves of the project paper's headline
> corollary — is machine-checked as `hlmCorollary2Statement_proved` in
> `lean/PsiQ2/General/HLMCorollary2.lean`, unconditional, with axiom audit
> exactly `[propext, Classical.choice, Quot.sound]`, frozen at tag
> `gt-brief-04`. The assembly consumes exactly the inputs this document
> extracted and the prior briefs discharged: `main_sharp` in the
> `9 ∣ |H|` branch, `thm9StatementOdd_proved` in the `q ≥ 5` branch, and
> `hlmTheoremAQ3Statement_proved` in the exact-division branch. **The
> honesty-gap front is closed**: every external dependency of Corollary 2 is
> machine-checked and the corollary itself is machine-checked. The note is
> additive; the extraction below is unchanged.

> **Status note (2026-12-25, gt-brief-03).** The §4.5 gt-brief-03 gap list is
> **discharged**: `HlmTheoremAQ3Statement` — Theorem A part (1) of [5] at
> `q = 3`, both halves, extracted in §3.4 — is machine-checked as
> `hlmTheoremAQ3Statement_proved` in
> `lean/PsiQ2/General/HLMPropositionE.lean`, unconditional, with axiom audit
> exactly `[propext, Classical.choice, Quot.sound]`. Every input the
> extraction priced is machine-checked: the Burnside decomposition
> (`burnside_smallest_prime_exact`), Lemma 2.5 with equality propagation
> (`hlm_lemma25`), the coprime-action and modular-deduction glue
> (`General/HLMStructuralGlue.lean`), Proposition D
> (`General/HLMPropositionD.lean`) and Proposition E
> (`General/HLMPropositionE.lean`), frozen at tag `gt-brief-03`. Theorem A
> part (1) at `q = 3` is now fully machine-checked; the assembly of
> Corollary 2 itself is the next brief, scoped by §4.2 with every input
> discharged. The note is additive; the extraction below is unchanged.

> **Status note (2026-12-24, gt-brief-02).** The §4.5 gt-brief-02 gap list is
> **discharged**: `Thm9StatementOdd` — the odd-order form of [4]'s
> second-maximal inequality extracted in §2.4 — is machine-checked as
> `thm9StatementOdd_proved` in `lean/PsiQ2/General/HLMOddDescent.lean`,
> unconditional, with axiom audit exactly `[propext, Classical.choice,
> Quot.sound]`. The step-by-step correspondence is recorded in the
> gt-brief-02 report; the module layer is `General/HLMArithmetic.lean` (the
> Step-3/4/9/11 certificates), `General/HLMPrimePower.lean` (the Step-3 coset
> count) and `General/HLMOddDescent.lean` (the descent assembly and final
> theorem), frozen at tag `gt-brief-02`. What remains open for the track is
> exactly the gt-brief-03 gap list of §4.5 — `burnside_smallest_prime_exact`,
> the `hlm_lemma25` package, `sylow_minFac_nonnormal_forces_coprime_action`
> and the modular deduction — none of which gt-brief-02 needed. The note is
> additive; the extraction below is unchanged.

**gt-brief-01, 2026-12-23. First living extraction document of the
group-theory track.** This document extracts, at the completeness standard
of the sieve track's extraction briefs, the two cited-but-unformalised
dependencies of Corollary 2 of the paper *A sharp bound for sums of element
orders in non-nilpotent groups of odd order* (`paper/Sharp bound sums of
element orders odd order.md`):

- **[4]** M. Herzog, P. Longobardi, M. Maj, *The second maximal groups with
  respect to the sum of element orders*, J. Pure Appl. Algebra 225 (2021),
  arXiv:1901.09662v1 (12 pages); and
- **[5]** M. Herzog, P. Longobardi, M. Maj, *Sums of element orders in
  groups of odd order*, Internat. J. Algebra Comput. (2021),
  arXiv:1905.12291v1 (14 pages),

the reference numbers being those of the project paper's bibliography. Both
sources were downloaded as PDF and opened and read at the relevant theorems;
every page citation below is to the arXiv-v1 pagination, and the critical
statements and proofs were verified against the rendered pages, not only
against extracted text. Nothing in this document is a new result, a
discovery, or evidence toward any open conjecture; it is a faithful
extraction of published proofs, with an honest accounting of what the
project already machine-checks and what it does not. Nothing is proved in
this brief: the extraction is paper-level scoping for the proof briefs it
decomposes into in §4.

## 1. The consumption sites — what Corollary 2 uses, exactly

Corollary 2 of the project paper states:

> **Corollary 2.** *Let G be a group of odd order. If ψ′(G) > 85/301, then
> G is nilpotent. If G is not nilpotent and ψ′(G) = 85/301, then
> G ≅ (C₇ ⋊ C₃) × C_m with (m, 42) = 1.*

Its proof in the paper:

> *Proof.* Let q be the smallest prime divisor of |G| and suppose G is not
> nilpotent, so not cyclic. If q ≥ 5, the bound of [4] gives
> ψ′(G) ≤ f(q) ≤ f(5) = 121/521, where
> f(x) = (x⁴ + x³ − x² + 1)/(x⁵ + 1). If q = 3 and 9 ∣ |G|, Theorem 1
> gives ψ′(G) ≤ 679/2623. Both values are below 85/301. The remaining case,
> q = 3 exactly dividing |G|, is Theorem A of [5], including its equality
> statement. ∎

The two consumption sites, typed:

- **Site [4].** *Input*: `G` of odd order, not nilpotent (hence not
  cyclic), smallest prime divisor `q ≥ 5`. *Consumed from [4]*: the
  inequality `ψ′(G) ≤ f(q)` — **the inequality only**. Since
  `f(q) ≤ f(5) = 121/521 < 85/301` is strict, **the equality
  classification of [4] is never used**, and neither is anything about
  even-order groups (`q = 2`). What is used beyond the statement is the
  monotonicity of `f` at integer points (`f(q) ≤ f(5)` for `q ≥ 5`).
- **Site [5].** *Input*: `G` of odd order `n`, not nilpotent, `q = 3` and
  `3` exactly divides `n` (that is, `n = 3m` with `(m, 3) = 1`). *Consumed
  from [5]*: **Theorem A part (1), both the inequality** `ψ′(G) ≤ 85/301`
  **and its equality classification** — equality exactly for
  `n = 3 · 7 · m₁` with `(m₁, 42) = 1` and `G = (C₇ ⋊ C₃) × C_{m₁}` with
  `C₇ ⋊ C₃` non-abelian. Theorem A part (2) (`q > 3`) is never used, and
  neither are Corollaries B and C.

One structural fact dominates the consumption map and is recorded here
because it decides the ordering of everything below: **the proof of
Theorem A in [5] itself consumes the `f(q)` bound of [4]** — cited inside
[5] as "Theorem 4 of [14]" and restated inside [5] as its own "Theorem 9"
(see §3.1 for the reference-key disambiguation) — at every opening
reduction step of both Proposition D and Proposition E, applied to
possibly-nilpotent non-cyclic groups `M` whose order may be a prime power.
So [4]'s inequality, at full non-cyclic strength for odd `q` including
prime-power orders, is a *prerequisite* of [5]'s proof, not a sibling of
it. The extraction order below and the brief decomposition of §4.3 both
respect this.

## 2. Extraction of [4]: the second-maximal-groups bound

### 2.1 Bibliographic data and reference key

arXiv:1901.09662v1 [math.GR], 28 Jan 2019, 12 pages, three sections plus
references. Inside [4], the citations relevant below are: **[1]** is
Amiri–Jafarian Amiri–Isaacs, *Sums of element orders in finite groups*,
Comm. Algebra 37 (2009), 2978–2980 (the AAI paper); **[12]** is
Herzog–Longobardi–Maj, *An exact upper bound for sums of element orders in
non-cyclic finite groups*, J. Pure Appl. Algebra 222 (7) (2018), 1628–1642;
**[14]** is Herzog–Longobardi–Maj, *Sums of element orders in groups of
order 2m with m odd*, Comm. Algebra (to appear); **[16]** is Shen–Chen–Wu,
*On groups with the second largest value of the sum of element orders*,
Comm. Algebra 43 (6) (2015), 2618–2631. Note for cross-reading: these
numbers differ inside [5], where the same papers are numbered [1], [11],
[13] and [17] respectively, and [4] itself is [14] — see §3.1.

### 2.2 The exact statements, verbatim with page positions

A group `G` is a "`q∗`-group" when `q` is the least prime divisor of its
order [p. 2]. The function

```
f(x) = ((x² − 1)x + 1)(x + 1) / (x⁵ + 1)
```

is defined on [p. 2] and proved strictly decreasing for `x ≥ 2` there, by
the derivative computation `f(x) = (x³ − x + 1)/(x⁴ − x³ + x² − x + 1)` —
an exact algebraic identity, since `(x⁵+1) = (x+1)(x⁴−x³+x²−x+1)` —
and `f′(x) = −x(x³(x² − 4) + 5x² + (x − 2)(3x − 1))/(x⁴ − x³ + x² − x + 1)² < 0`.
Note `(x²−1)x+1 = x³−x+1` and `(x³−x+1)(x+1) = x⁴+x³−x²+1`, so this `f`
is exactly the project's `hlmF` packaging `(x⁴+x³−x²+1)/(x⁵+1)`.

**Theorem 4 [p. 3, verbatim].** *Let q be a prime and let G be a non-cyclic
q∗-group of order n. Then*

```
ψ(G) ≤ ((q² − 1)q + 1)(q + 1)/(q⁵ + 1) · ψ(C_n) = f(q)ψ(C_n)
```

*and the equality holds if and only if n = q²k with (k, q!) = 1 and
`G = (C_q × C_q) × C_k`.*

**Theorem 5 [p. 3, verbatim].** *Let q denote a prime. The q∗-group G of
order n is a second maximal q∗-group if and only if n = q²k with
(k, q!) = 1 and `G = (C_q × C_q) × C_k`.* — where "second maximal
`q∗`-group" means `ψ(G) = f(q)ψ(C_n)` [p. 3].

**Proposition 6 [p. 3, verbatim].** *Let q be a prime and let G be a
non-cyclic q∗-group of order n. Then
`ψ(G) ≤ ((q² − 1)q + 1)(q + 1)/(q⁵ + 1) · ψ(C_n)`.* — the inequality of
Theorem 4, proved in Section II.

**Proposition 7 [pp. 3–4, verbatim].** *Let q be a prime and let G be a
q∗-group of order n. Then
`ψ(G) = ((q² − 1)q + 1)(q + 1)/(q⁵ + 1) · ψ(C_n)` if and only if
`n = q²k` with `(k, q!) = 1` and `G = (C_q × C_q) × C_k`.* — the equality
classification, proved in Section III.

**Lemma 2.1 [p. 4, verbatim parts].** *Here G denotes a finite group,
p, pᵢ denote primes and n, m, αᵢ denote positive integers:*

1. *([12], Lemma 2.9(1))* `ψ(C_{p^m}) = (p^{2m+1} + 1)/(p + 1) = (p(p^m)² + 1)/(p + 1)`.
2. *([12], Lemma 2.2(3))* *If `G = A × B` with `(|A|, |B|) = 1`, then
   `ψ(G) = ψ(A)ψ(B)`.*
3. *([12], Lemma 2.9(2))* *If `n = ∏ pᵢ^{αᵢ}` with distinct primes then
   `ψ(C_n) = ∏ ψ(C_{pᵢ^{αᵢ}})`.*
4. *([12], Proof of Lemma 2.9(2))* `ψ(C_n) ≥ q/(p+1) · n²` *— with `q`, `p`
   the smallest and largest prime divisors of `n` (as restated in [5]'s
   Lemma 2.3(4)).*
5. *([1], Corollary B)* *If `P` is a cyclic normal Sylow subgroup of `G`
   then `ψ(G) ≤ ψ(P)ψ(G/P)`, with equality if and only if `P` is central
   in `G`.*
6. *([12], Lemma 2.2(5))* *Let `G = P ⋊ F`, where `P` is a cyclic
   `p`-group, `|F| > 1`, `(p, |F|) = 1` and `Z = C_F(P)`. Then
   `ψ(G) < ψ(P)ψ(F)(ψ(Z)/ψ(F) + |P|/ψ(P))`.*
7. *([14], Lemma 2.7)* *Let `G = P ⋊ F`, where `P` is a cyclic Sylow
   `p`-subgroup of `G` and `F` is a cyclic `p`-complement. If `ψ(G)` has
   the second largest value for groups of order `|G|`, then `C_F(P)` is a
   maximal subgroup of `F`.*

### 2.3 What precisely is proved — the scoping answers

The brief asks three exact questions; the answers, read at the statements:

1. **Is the bound `f(q)` exactly?** Yes — the right-hand side is exactly
   `f(q)ψ(C_n)` with `f` the displayed polynomial, no error terms, no
   implicit constants.
2. **What classifies the extremal groups?** Proposition 7/Theorem 5:
   equality holds *if and only if* `n = q²k` with `(k, q!) = 1` — that is,
   the `q`-part of `n` is exactly `q²` and no prime `≤ q` divides `k` —
   and `G = (C_q × C_q) × C_k`. Note `(k, q!) = 1` means `k` is coprime to
   every prime `≤ q`, so in particular the smallest prime divisor of `n`
   is exactly `q` and the extremal group is the direct product of the
   elementary abelian group of order `q²` with a cyclic `q′`-part.
3. **Does the result cover `q² ∣ n` or assume coprime parts?** It covers
   everything: the hypothesis is only "non-cyclic `q∗`-group", with **no**
   divisibility restriction on `n` whatsoever — prime powers, exact
   divisibility, and higher powers alike. There is no coprimality
   hypothesis beyond what the conclusion states. This is precisely why it
   can feed Corollary 2 at `q ≥ 5` without case distinction, and why its
   prime-power case (the `p = q` branch of Proposition 6) is load-bearing
   for the induction and cannot be dropped from the formalisation target.

For orientation within [4] but **not consumed** anywhere in the project:
Theorems 1, 2, 3 (the `7/11` second-maximal theory at `q = 2`).

### 2.4 The complete proof of Proposition 6, line by line

The proof is [4] Section II, pp. 4–7. Notation is the paper's; the project
counterpart of each consumed piece is tagged in the margin as `[status: …]`
with the inventory in §2.6. Remember the scope decision recorded in §4.1:
the project needs this only for **odd** `q`; the proof below is the paper's,
and the `q = 2` step is marked where it enters.

**Setup [p. 4].** Assume for contradiction that `G` is a non-cyclic
`q∗`-group of order `n` with `ψ(G) > f(q)ψ(C_n)`. Let `p` denote the
largest prime divisor of `n`. The proof is by **induction on the size of
`p`** (not on `|G|`). Since `G` is non-cyclic, `n ≠ q` (else `|G| = q` is
prime and `G` cyclic), and since `q ∣ n` with all prime divisors `≥ q`,
`n ≥ q²`.

**Step 1 (the even exclusion) [p. 4].** *If `q = 2`, then
`ψ(G) > f(2)ψ(C_n) = (7/11)ψ(C_n)`, contradicting Theorem 1; so assume
`q > 2`.* — This is the **only** use of the `7/11` theorem ([4]'s
Theorem 1, proved in [12]) in the entire paper. `[status: not needed —
the project scopes to odd q and never invokes this step; the 7/11 theorem
is not machine-checked in the project and stays unformalised]`

**Step 2 (a small-index element) [pp. 4–5].** By Lemma 2.1(4),
`ψ(C_n) ≥ q/(p+1) · n²`, hence
`ψ(G) > ((q²−1)q+1)(q+1)q/((q⁵+1)(p+1)) · n²`. Since `ψ(G)` is a sum of
`n` element orders, some `x ∈ G` has
`o(x) > ((q²−1)q+1)(q+1)q/((q⁵+1)(p+1)) · n`, equivalently

```
(∗)   [G : ⟨x⟩] < (q⁵ + 1)(p + 1) / (((q² − 1)q + 1)(q + 1)q).
```

`[status: machine-checked — T1 is the project's Lemma-2.3(4) input
inside the parametric Step-1 averaging machinery
(General/CyclicArithmetic.lean, General/SylowIndexFour.lean); the
averaging-to-index passage is the exists_zpowers_index_lt_* family]`

**Step 3 (the prime-power case `p = q`) [p. 5].** Then `n` is a power of
`q`, and `(∗)` reads `[G : ⟨x⟩] < (q⁵+1)/(((q²−1)q+1)q)`. Since
`((q²−1)q+1)q > (q²+1)q > (q⁵+1)/q²` — the first inequality reduces to
`q² − q − 1 > 0`, true at `q ≥ 2`; the second is immediate — the index is
`< q²`. It is a power of `q` and it is not `1` (else `G = ⟨x⟩` is
cyclic), so `[G : ⟨x⟩] = q`. Every element of `G` has `q`-power order at
most `n/q` (order `n` would make `G` cyclic), and `⟨x⟩` is cyclic of order
`n/q`, so summing orders over the cosets:

```
ψ(G) ≤ ψ(C_{n/q}) + ((q−1)/q · n)(n/q)
      = (q(n/q)² + 1)/(q + 1) + (q−1)/q² · n²
      = (q² + q − 1)/(q²(q + 1)) · n² + 1/(q + 1),
```

using Lemma 2.1(1) for `ψ(C_{n/q})`. It remains to bound this by
`f(q)ψ(C_n) = f(q)·(qn² + 1)/(q + 1)` (again Lemma 2.1(1) with `n` a
`q`-power), i.e. to show

```
(q² + q − 1)/(q²(q + 1)) · n² + 1/(q + 1)
    ≤ ((q² − 1)q + 1)(q + 1)/(q⁵ + 1) · (qn² + 1)/(q + 1).
```

Multiplying out by `(q+1)(q⁵+1)q²` and cancelling the common monomials
`(q²+q−1)(q⁵+1) = q⁷+q⁶−q⁵+q²+q−1` against `(q³−q+1)(q+1)q³ = q⁷+q⁶−q⁵+q³`
reduces the inequality to `(q⁷+q²) − (q⁶+q⁵−q⁴+q²) ≤ (q³−q²−q+1)n²`;
the left side factors as `q⁴(q³−q²−q+1)`, so it suffices that
`q⁴ ≤ n²` — true since `n ≥ q²` and `q³−q²−q+1 = (q²−1)(q−1) > 0`.
Contradiction; the case `p = q` is complete.
`[status: the coset-counting step is elementary and close to existing
cyclic-index machinery; the final polynomial inequality is a
norm_num/nlinarith-style certificate of the kind the project already
carries (shifted-polynomial certificates in GeneralQ); no new machinery]`

**Step 4 (the index estimate when `p > q`) [pp. 5–6].** Since `q > 2` and
`p > q` are odd primes, `p ≥ q + 2`. Then `[G : ⟨x⟩] < p`: it suffices
that `(q⁴ − q³ + q − 1)p > q⁵ + 1`, and indeed
`(q⁴ − q³ + q − 1)p ≥ (q⁴ − q³ + q − 1)(q + 2) > (q⁴ − q³)(q + 2) = q⁵ + q⁴ − 2q³ > q⁵ + 1`
for `q ≥ 3`. `[status: pure rational arithmetic, norm_num/nlinarith]`

**Step 5 (a normal cyclic Sylow `p`-subgroup) [p. 6].** Since
`[G : ⟨x⟩] < p`, the prime `p` does not divide the index, so `⟨x⟩`
contains a Sylow `p`-subgroup `P` of `G`, cyclic because `⟨x⟩` is. Then
`⟨x⟩ ≤ N_G(P)`, so `[G : N_G(P)] < p`; but `[G : N_G(P)] ≡ 1 (mod p)` —
the Sylow congruence, since `[G : N_G(P)]` is the number of Sylow
`p`-subgroups — hence the index is `1` and `P ⊴ G`, a cyclic normal Sylow
`p`-subgroup. `[status: machine-checked in exactly this shape —
General/SylowSmallIndex.lean is "a small-index cyclic subgroup leads to a
normal cyclic Sylow subgroup"]`

**Step 6 (descent to the quotient) [p. 6].** By Lemma 2.1(5) (AAI
Corollary B), `ψ(P)ψ(G/P) ≥ ψ(G) > f(q)ψ(C_|P|)ψ(C_|G/P|)` — using
`ψ(C_n) = ψ(C_|P|)ψ(C_|G/P|)` from Lemma 2.1(3) — and since
`P ≅ C_|P|`, cancellation yields `ψ(G/P) > f(q)ψ(C_|G/P|)`. Now `G/P` is
a `q∗`-group whose largest prime divisor is smaller than `p`, so the
induction hypothesis applies: were `G/P` non-cyclic it would satisfy
Proposition 6's inequality, contradiction. **Hence `G/P` is cyclic.**
`[status: AAI Corollary B including its equality case is machine-checked
— General/CyclicMaximality.lean, psi_le_mul_complement_and_eq_iff_centralizer
and its quotient form; the cyclic multiplicativity is in
General/ElementOrderSums.lean and CyclicArithmetic.lean]`

**Step 7 (the semidirect decomposition) [p. 6].** Since `P` is a normal
Hall subgroup (it is a normal Sylow `p`-subgroup), Schur–Zassenhaus gives
`G = P ⋊ F` with `F ≅ G/P` cyclic; `|F| ≠ 1` since `G` is not cyclic;
`(|F|, |P|) = 1`. As `P` and `F` are cyclic of coprime order,
`ψ(C_n) = ψ(P)ψ(F)`. `[status: machine-checked — the complement
existence is mathlib's Subgroup.exists_right_complement'_of_coprime, used
throughout the project's assembly layer]`

**Step 8 (the strict semidirect estimate) [p. 6].** Let `Z = C_F(P)`.
Lemma 2.1(6) gives

```
(∗∗)   ψ(G) < ψ(P)ψ(F)(ψ(Z)/ψ(F) + |P|/ψ(P)) = (ψ(Z)/ψ(F) + |P|/ψ(P))ψ(C_n).
```

`[status: machine-checked in a sharper exact form — the exact identity
psi_eq_of_isComplement_and_fixedPointFree in General/CoprimeActions.lean,
from which the strict inequality is immediate since ψ(F ∖ Z) < ψ(F)
when Z < F; the project form of HLM Lemma 2.3(6) is exactly this]`

**Step 9 (the `|P|/ψ(P)` estimate) [p. 6].** Since `P` is cyclic of order
a power of `p ≥ q + 2`, using Lemma 2.1(1):

```
|P|/ψ(P) = |P|(p + 1)/(p|P|² + 1) < (p + 1)/(p|P|) ≤ (p + 1)/p²
         = 1/p + 1/p² ≤ (q + 3)/(q + 2)²,
```

the first inequality by dropping the `+1`, the second since `|P| ≥ p`,
the last since `(p+1)/p²` decreases in `p` and `p ≥ q+2`.
`[status: pure rational arithmetic on the machine-checked ψ(C_{p^a})
formula — elementary]`

**Step 10 (the `ψ(Z)/ψ(F)` estimate) [pp. 6–7].** If `C_F(P) = F` then
`G = P × F` is cyclic — contradiction. So `Z < F`. Since `F` is cyclic,
`ψ(F)` is the product of `ψ(S)` over its Sylow subgroups `S`, and `ψ(Z)`
the corresponding product; as `Z` is proper, at least one Sylow
`r`-subgroup of `Z` is properly contained in that of `F`, of order `r^s`
say. Hence

```
ψ(Z)/ψ(F) ≤ (r^{2(s−1)+1} + 1)/(r^{2s+1} + 1) ≤ 1/(r² − r + 1),
```

where `r ≥ 3`, `s ≥ 1`; the second inequality unrolls cross-multiplication
to `r − r·r^{2s−2} − 1 + r^{2s−2} ≤ 0`, i.e. `r − 1 ≤ (r − 1)r^{2s−2}`,
i.e. `1 ≤ r^{2s−2}` — true. Since `r` divides `|F|` hence `n`, `r ≥ q`,
and `1/(r²−r+1)` decreases in `r`:

```
ψ(Z)/ψ(F) ≤ 1/(q² − q + 1).
```

`[status: machine-checked in exactly the needed cyclic form —
General/CyclicPrimeDrop.lean, psiC_div_le_inv_quad_of_prime_dvd_div: for
d ∣ s and a prime ℓ ∣ s/d, psiC d/psiC s ≤ 1/(ℓ²−ℓ+1); here Z and F are
both cyclic so ψ(Z) = psiC|Z|, ψ(F) = psiC|F|, |Z| a proper divisor of
|F|; the one-step prime-power drop inequality is the R(ℓ,b) machinery of
CyclicArithmetic.lean]`

**Step 11 (the final comparison) [p. 7].** Assembling,

```
ψ(G) < (1/(q² − q + 1) + (q + 3)/(q + 2)²)ψ(C_n) < f(q)ψ(C_n),
```

the second inequality being the claim verified as follows. Multiply
through by `q³ + 1 = (q² − q + 1)(q + 1)`; the claim becomes
`q + 1 + (q+3)(q³+1)/(q²+4q+4) < (q³−q+1)(q+1)(q³+1)/(q⁵+1)`. Then

```
q + 1 + (q+3)(q³+1)/(q²+4q+4)
    < q + 1 + (q+3)(q+1)(q²−q+1)/(q²+4q+3) = q + 1 + q² − q + 1 = q² + 2,
```

using `q³+1 = (q+1)(q²−q+1)` and `q²+4q+3 = (q+1)(q+3)` and the slackening
of the denominator, and

```
q² + 2 < (q³ − q + 1)(q⁴ + q³)/(q⁵ + 1) < (q³−q+1)(q+1)(q³+1)/(q⁵+1),
```

the first because it unrolls to `3q⁵ + q² + 2 < q⁶ + q³`, true for
`q ≥ 3`, the second since `(q+1)(q³+1) = q⁴+q³+q+1 > q⁴+q³`. The paper
notes parenthetically [p. 7] that the comparison **fails at `q = 2`**
(being equivalent to `341 < 336`) and at `q = 3` is barely true
(equivalent to `4087 < 4375`; indeed `f(3) = 100/244 = 25/61` versus
`1/7 + 6/25 = 67/175`, and `67·61 = 4087 < 4375 = 25·175`). Contradiction;
**Proposition 6 is complete.** `[status: pure rational arithmetic —
degree-7 polynomial certificates, the same shape as the project's existing
q = 3 arithmetic in CyclicArithmetic.lean]`

### 2.5 The proof of Proposition 7 — extracted for completeness, not consumed

Proposition 7 is [4] Section III, pp. 7–11. **Corollary 2 never uses it**
(the strict inequality `121/521 < 85/301` suffices), and neither does
Theorem A of [5] anywhere. It is extracted here at statement-and-architecture
level with its dependency inventory, because the extraction brief requires
the exact equality classification to be on record; a line-by-line
formalisation of it is **not** scoped into the proof briefs of §4.3.

**The construction direction [p. 8].** If `G = (C_q × C_q) × C_k` with
`(k, q!) = 1`, then `ψ(G) = ψ(C_q × C_q)ψ(C_k)` and the ratio evaluates:
every non-identity element of `C_q × C_q` has order `q`, so
`ψ(C_q × C_q) = (q²−1)q + 1`, while `ψ(C_{q²}) = (q⁵+1)/(q+1)` — giving
`ψ(G) = ((q²−1)q+1)/ψ(C_{q²}) · ψ(C_n) = f(q)ψ(C_n)`.

**The uniqueness direction.** Suppose `ψ(G) = f(q)ψ(C_n)`; induct on the
largest prime divisor `p` of `n`.

- **Case `p = q` (prime powers) [p. 8].** `n = q^r`, `r ≥ 2`. If `r = 2`
  the only non-cyclic group is `C_q × C_q`, which qualifies. If `q = 2`,
  `n = 8`: direct computation shows `Q₈` attains the maximum among
  non-cyclic groups of order `8` with `ψ(Q₈) = 27 < f(2)ψ(C₈) = (7/11)·43`,
  so no group of order `8` qualifies. For `r = 3` with `q > 2`, or
  `r ≥ 4`: **by Theorem 4.4(1) and Lemma 4.2 of [16] (Shen–Chen–Wu)** —
  the maximal value of `ψ` among non-cyclic groups of order `q^r` is
  attained by `C_q × C_{q^{r−1}}` and
  `M_{q^r} = ⟨a, b ∣ a^{q^{r−1}} = b^q = 1, a^b = a^{q^{r−2}+1}⟩` —
  with value `(q^{2r} + q³ − q² + 1)/(q + 1)`. The comparison
  `(q^{2r}+q³−q²+1)(q⁵+1) < (q⁴+q³−q²+1)(q^{2r+1}+1)` unrolls to
  `q⁴ < q^{2r}`, true since `r ≥ 3` — so no prime-power beyond `q²`
  qualifies. `[status: the Shen–Chen–Wu prime-power classification is NOT
  machine-checked in the project and is a genuinely external input —
  but it is not consumed by Corollary 2]`
- **Case `p > q` [pp. 8–11].** The averaging step is rerun with equality;
  the same index analysis gives `[G : ⟨x⟩] < (q⁵+1)(p+1)/(q⁵+q⁴−q³+q)`.
  - **Case A: `p ∣ [G : ⟨x⟩]`** forces `[G : ⟨x⟩] = p`, then
    `p < (q⁵+1)/(q⁴−q³+q−1) < q + 2`, forcing `q = 2`, `p = 3` — impossible
    at odd `q`, and excluded at `q = 2` by the `7/11` comparison of the
    proof of Theorem 1 in [12]. `[status: vacuous at odd q]`
  - **Case B: `p ∤ [G : ⟨x⟩]`.** `P` cyclic normal Sylow as before. If
    `G/P` is non-cyclic, equality in Lemma 2.1(5) forces `P` central and
    `G = P × K` with `K ≅ G/P` inductively of extremal form, giving
    `G = (C_q × C_q) × C_{s|P|}` as required. If `G/P` is cyclic, then
    `G = P ⋊ F` metacyclic; **Lemma 2.1(7)** — `C_F(P)` maximal in `F`,
    a consequence of `ψ(G)` being second-largest — forces `[F : C_F(P)]`
    prime, and the analysis then splits off a central `q`-part or
    contradicts the bound via the same estimates as Proposition 6.
    `[status: Lemma 2.1(7), the maximality input from the 2m paper [14],
    is NOT machine-checked — but again not consumed by Corollary 2]`

**Honest accounting**: of Proposition 7's two external inputs, both —
Shen–Chen–Wu's prime-power classification and the `2m` paper's maximality
lemma — are unformalised and both are **orphaned for the project's
purposes**: nothing in the mission consumes them, because Corollary 2
needs only strict inequalities at `q ≥ 5`. Should the project ever want
the full Theorem 5 classification (a complete formalisation of [4]), these
are the two gaps; they are recorded here and deliberately not priced into
§4.3.

### 2.6 Dependency inventory of [4] Proposition 6, with project status

| # | consumed piece | where used | project status |
|---|---|---|---|
| 1 | `ψ(C_{p^m}) = (p^{2m+1}+1)/(p+1)` — Lemma 2.1(1) | Steps 3, 9 | **machine-checked** — `psiC_prime_pow` in `General/CyclicArithmetic.lean` |
| 2 | coprime direct-product multiplicativity — Lemma 2.1(2) | Steps 6–8 | **machine-checked** — the external direct-product theorems `psi_prod_of_coprime` and `psiRatio_prod_of_coprime` in `General/EqualityTools.lean` |
| 3 | `ψ(C_n)` prime-power factorisation — Lemma 2.1(3) | Step 6 | **machine-checked** — `psiC_eq_prod_primeFactors` |
| 4 | `ψ(C_n) ≥ qn²/(p+1)` — Lemma 2.1(4), T1 | Step 2 | **machine-checked** — inside the Step-1 machinery (`minFac_div_maxPrimeFac_succ_le_prod_prime_ratio` and the scaled averaging in `General/SylowIndexFour.lean`) |
| 5 | AAI Corollary B incl. equality-iff-central — Lemma 2.1(5) | Step 6 | **machine-checked** — `psi_le_mul_complement_and_eq_iff_centralizer` in `General/CyclicMaximality.lean` |
| 6 | the strict semidirect estimate — Lemma 2.1(6), a corollary of T2 | Step 8 | **machine-checked in sharper exact form** — `psi_eq_of_isComplement_and_fixedPointFree` in `General/CoprimeActions.lean` |
| 7 | Schur–Zassenhaus complement existence | Step 7 | **machine-checked** — mathlib `Subgroup.exists_right_complement'_of_coprime`, in use in the assembly |
| 8 | Sylow congruence and normaliser index descent | Step 5 | **machine-checked** — `General/SylowSmallIndex.lean` |
| 9 | cyclic divisor drop `ψ(Z)/ψ(F) ≤ 1/(q²−q+1)` | Step 10 | **machine-checked** — `psiC_div_le_inv_quad_of_prime_dvd_div` in `General/CyclicPrimeDrop.lean` plus the `R(ℓ,b)` arithmetic |
| 10 | `f` decreasing at integers `≥ 5` down to `f(5)` | consumption site | **machine-checked in exactly the needed form** — `hlmF_le_121_521` gives `hlmF r ≤ 121/521` for every natural `r ≥ 5`, which is all the mission-critical path ever uses; no general monotonicity lemma is needed (see §4.5) |
| 11 | the polynomial comparisons of Steps 3, 4, 9, 11 | throughout | **elementary, no machinery** — `norm_num`/`nlinarith` certificates of the kind the project already carries |
| 12 | Theorem 1 of [4] (the `7/11` bound) | Step 1 only, `q = 2` | **not machine-checked, not needed** — the odd-`q` scoping never invokes it |
| 13 | Lemma 2.1(7) (maximality of `C_F(P)`) | Proposition 7 only | **not machine-checked, not consumed** |
| 14 | Shen–Chen–Wu prime-power classification | Proposition 7 only | **not machine-checked, not consumed** |
| 15 | the induction architecture on the largest prime divisor | overall | **pattern present** — the project's parametric assembly inducts on group order; strong induction on `p` is the same fabric, no machinery |

**Extraction completeness declaration for [4].** Every line of the proof
of Proposition 6 in [4] Section II is accounted for above — each step
named, each citation resolved, each arithmetic inequality verified against
the rendered pages (pp. 5, 6, 7 in particular). The proof of Proposition 7
is extracted at architecture level with all inputs named; its two external
inputs are explicitly marked not-consumed. No step of either proof rests
on anything beyond the fifteen inventoried pieces.

## 3. Extraction of [5]: Theorem A

### 3.1 Bibliographic data and reference key

arXiv:1905.12291v1 [math.GR], 29 May 2019, 14 pages, five sections plus
references. Inside [5], the citations relevant below are: **[1]** the AAI
paper; **[11]** the exact-upper-bound paper (HLM 2018); **[13]** the `2m`
paper (HLM, Comm. Algebra, DOI 10.10809/00927872.2018.1527924); **[14]**
is **[4] itself** — the second-maximal paper extracted in §2; **[16]**
Robinson, *A course in the theory of groups*; **[17]** Shen–Chen–Wu.
Warning for cross-reading: [5]'s "Theorem 9" is its own restatement of
[4]'s Theorem 4 (see §3.2); [5]'s "Theorem 4 of [14]" is the same theorem
cited at the source. The paper writes `ψ(t)` for `ψ(C_t)` and
`λ(k) = ψ(k)/k` [p. 5].

### 3.2 The exact statements, verbatim with page positions

**Theorem A [p. 4, verbatim].** *Let G be a non-cyclic group of odd order
n = qm, where q is the smallest prime divisor of n and (m, q) = 1. Then
the following statements hold.*

1. *If q = 3, then `ψ(G)/ψ(C_n) ≤ 85/301`, and equality holds if and only
   if `n = 3 · 7 · m₁` with `(m₁, 42) = 1` and `G = (C₇ ⋊ C₃) × C_{m₁}`,
   with `C₇ ⋊ C₃` non-abelian.*
2. *If q > 3, then `ψ(G)/ψ(C_n) ≤ (p⁴+p³−p²+1)/(p⁵+1)`, where p is the
   smallest prime bigger than q, and equality holds if and only if
   `n = qp²m₁` with `(m₁, p!) = 1` and `G = C_q × C_p × C_p × C_{m₁}`.*

**Proposition D [p. 5, verbatim].** *Let G be a non-cyclic group of odd
order n = qm, where q is the smallest prime divisor of n and (m, q) = 1.
Then (1) if q = 3, `ψ(G)/ψ(C_n) ≤ 85/301`; (2) if q > 3,
`ψ(G)/ψ(C_n) ≤ (p⁴+p³−p²+1)/(p⁵+1)` where p denotes the smallest prime
bigger than q.* — the inequality half, proved in Section 3.

**Proposition E [p. 5, verbatim].** *Let |G| = n = qm, where q is the
smallest prime divisor of n and (m, q) = 1. Then (1) if q = 3,
`ψ(G)/ψ(C_n) = 85/301` if and only if `n = 3·7·m₁` with `(m₁, 42) = 1` and
`G = (C₇ ⋊ C₃) × C_{m₁}`; (2) if q > 3 and p denotes the smallest prime
bigger than q, `ψ(G)/ψ(C_n) = (p⁴+p³−p²+1)/(p⁵+1)` if and only if
`n = qp²m₁` with `(m₁, p!) = 1` and `G = C_q × C_p × C_p × C_{m₁}`.* —
the equality half, proved in Section 4 (misnumbered "3" in the arXiv
header).

**Theorem 9 of [5] [p. 3, verbatim] — the restatement of [4]'s Theorem 4.**
*If G is a non-cyclic group of order n and if q denotes the smallest prime
divisor of n, then `ψ(G)/ψ(C_n) ≤ (q⁴+q³−q²+1)/(q⁵+1)`, and the equality
holds if and only if `n = q²k` with `(k, q!) = 1` and
`G = C_q × C_q × C_k`.* — the paper adds: *as shown in Lemma 2.1, the
function `f(x) = (x⁴+x³−x²+1)/(x⁵+1)` is strongly [strictly] decreasing
for `x ≥ 2`; notice `f(2) = 7/11` and `f(3) = 25/61`*.

**Lemma 2.1 [p. 6, verbatim].** *The functions
`f(x) = (x⁴+x³−x²+1)/(x⁵+1)` and
`g_q(x) = (x²−x+1+x(q²−q))/((x²−x+1)(q²−q+1))` are strongly decreasing
for `x ≥ 2`* — proved by the derivative computations
`g_q′(x) = (q²−q)(1−x²)/((q²−q+1)(x²−x+1)²) < 0` and
`f′(x) = −x·h(x)/(x⁴−x³+x²−x+1)²` with `h(x) = x⁵−4x³+8x²−7x+2 > 0` for
`x ≥ 2`. [p. 6]

**Proposition 2.2 [p. 6, verbatim].** *Let q ≥ 3 be a prime. Denote by p
the smallest prime bigger than q and by q₁ the smallest prime congruent to
1 (mod q). Then (1) if q = 3, then q₁ = 7, p = 5 and
`85/301 = g₃(q₁) > f(p) = 121/521`; (2) if q > 3, then
`g_q(q₁) = (q₁²−q₁+1+q₁(q²−q))/((q₁²−q₁+1)(q²−q+1)) < f(p) = (p⁴+p³−p²+1)/(p⁵+1)`.*
— the arithmetic pivot of the whole paper, proved using Bertrand's
postulate (the paper says "Bertrand's conjecture"): `p ≤ 2q − 3` for part
(2), and the verification that `g_q(2q+1) < f(2q−3)` unrolls to
`116q³ + 32q < 44q⁴ + 72q² + 32`, true for `q > 3` [pp. 6–7].

**Lemma 2.3 [p. 7, verbatim parts].** The seven basic facts: (1) the
prime-power formula; (2) coprime direct-product multiplicativity; (3) the
`ψ(C_n)` factorisation; (4) *If q and p are the smallest and the largest
prime divisors of n, then `ψ(C_n) ≥ q/(p+1)·n²`* — this is the project's
(T1); (5) AAI Corollary B; (6) *Let `G = P ⋊ F`, where P is a cyclic
p-group and F is a group satisfying `|F| > 1` and `(p, |F|) = 1`. Let
`Z = C_F(P)`. Then `ψ(G) = ψ(P)ψ(Z) + |P|ψ(F ∖ Z)`* — the exact identity,
the project's (T2); (7) *Let `G = P ⋊ F`, where P and F are as described
above. Then each element of F acts on P either trivially or
fixed-point-freely.*

**Lemma 2.4 [pp. 7–8, verbatim].** *Let `G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩`, where p
is an odd prime number and `o(a) = p^{α−1}` for some integer `α > 1`,
`o(b) = p`, `(o(y), p) = 1`, `a^y = a` and `b^y = b^r` for some integer r
not congruent to 1 modulo p. Then `ψ(G) < ψ(⟨a⟩ × ⟨b⟩)ψ(⟨y⟩)`.* — the
project's (T5). Its proof in [5] consumes **Theorem 3.2 of [13]**:
`ψ(G) = (p−1)²ψ(Z) + pψ(⟨a⟩)ψ(⟨y⟩)` where `Z = C_{⟨y⟩}(⟨b⟩)`, together
with the evaluation `ψ(⟨a⟩×⟨b⟩) = ψ(⟨b⟩) + p(ψ(⟨a⟩)−1) = (p−1)² + pψ(⟨a⟩)`
and the strictness `ψ(Z) < ψ(⟨y⟩)` from `Z ⊊ ⟨y⟩`. [p. 8, verified at the
page]

**Lemma 2.5 [p. 8, verbatim].** *Let G be a non-cyclic group and
`G = P ⋊ ⟨y⟩`, where P is a non-trivial cyclic p-subgroup of G for some
prime p and `(|P|, |⟨y⟩|) = 1`. If q is the smallest prime divisor of
`|⟨y⟩|`, then*

```
ψ(G)/ψ(|G|) ≤ (p² − p + 1 + p(q² − q))/((p² − p + 1)(q² − q + 1)).
```

— note the right-hand side is exactly `g_q(p)`. Its proof [p. 8, verified
at the page]: write `F = ⟨y⟩`, `Z = C_F(P)`; by Lemma 2.3(6),
`ψ(G) = ψ(P)ψ(Z) + |P|(ψ(F) − ψ(Z))`; since `P`, `F` cyclic of coprime
order, `ψ(|G|) = ψ(P)ψ(F)`, so

```
ψ(G)/ψ(|G|) = ψ(Z)/ψ(F) + (|P|/ψ(P))(1 − ψ(Z)/ψ(F)).
```

Write `|P| = p^α` and `λ(k) = ψ(k)/k`. **By Lemma 2.8 of [13]**,
`λ(p) ≤ λ(p^α)`, so `1/λ(p^α) ≤ 1/λ(p)`; since `1 − ψ(Z)/ψ(F) ≥ 0`,

```
ψ(G)/ψ(|G|) ≤ ψ(Z)/ψ(F)(1 − 1/λ(p)) + 1/λ(p).
```

*Arguing as in the proof of Proposition 6 of [14]* (that is, of [4] — the
Step-10 cyclic divisor drop of §2.4 above), `ψ(Z)/ψ(F) ≤ 1/(q²−q+1)`; the
expression increases in `ψ(Z)/ψ(F)` since `1 − 1/λ(p) > 0`, and with
`1/λ(p) = p/(p²−p+1)` — because `ψ(C_p) = (p³+1)/(p+1) = p²−p+1` — the
assembly is

```
ψ(G)/ψ(|G|) ≤ 1/(q²−q+1) · (1 − p/(p²−p+1)) + p/(p²−p+1)
            = ((p²−2p+1) + p(q²−q+1))/((q²−q+1)(p²−p+1))
            = (p²−p+1 + p(q²−q))/((q²−q+1)(p²−p+1)).   ∎
```

**Equality-propagation note, load-bearing for Proposition E**: the only
non-strict steps are `1/λ(p^α) ≤ 1/λ(p)` — strict when `α > 1` because
`λ(p^α) > λ(p)` for `α > 1` — and the divisor drop. When the final value
is attained, `α = 1` is forced, i.e. `|P| = p` — this is exactly the use
made at [5] p. 11: *"The second equality implies, by the proof of Lemma
2.5, that `|P| = p₂ = 7`."*

### 3.3 What precisely is proved — the scoping answers

1. **The exact-division hypothesis is intrinsic, not incidental.** The
   hypothesis `(m, q) = 1` — `q` exactly divides `n` — enters the proof at
   exactly two architecturally decisive points, both analysed in §3.4:
   (a) the opening decomposition `G = M ⋊ C`, where the Sylow
   `q`-subgroup `C` must have prime order `q` to force the normal
   complement; and (b) the induction on `|G|`, where the quotient `G/P`
   inherits exact divisibility (`|G/P| = qm₁` with `(m₁, q) = 1`) so the
   inductive hypothesis stays inside the theorem's class. The project
   paper's own remark (Section 3) is exactly right: *"That induction fails
   when `9 ∣ n`, since `G/P` may be a non-cyclic nilpotent group with
   large `ψ′`"* — which is why the project's Theorem 1 needed the new
   Step (4b).
2. **The equality classification is exact and constructive.** The
   extremal group is the non-abelian group of order 21 — `C₇ ⋊ C₃`, the
   faithful action — times a cyclic coprime tail; the constant `85/301`
   is the exact value `ψ(C₇ ⋊ C₃)/ψ(C₂₁)`: indeed `ψ(C₇ ⋊ C₃) = (7²−7+1) + 14·3 = 43 + 42 = 85`
   (the `7²−7+1 = 43` being `ψ(C₇)` and every one of the 14 elements
   outside `C₇` having order exactly 3 because the action is
   fixed-point-free), and `ψ(C₂₁) = ψ(C₇)ψ(C₃) = 43·7 = 301`.
3. **What Corollary 2 consumes is part (1) only** — but both halves of it:
   Proposition D at `q = 3` for the inequality and Proposition E at
   `q = 3` for the classification. Part (2) is extracted below at the same
   standard because the brief requires the extraction of Theorem A's proof
   itself, its induction architecture included; the parts are structurally
   parallel.


### 3.4 The complete proof of Theorem A, line by line

Sections 3 and 4 of [5], pp. 9–13. Notation: `p₂` is the largest prime
divisor of `n` (the paper's subscript, kept to avoid clashing with the
`p` of Theorem A part (2)); `q₁` is the smallest prime `≡ 1 (mod q)`.
Statuses are inventoried in §3.5.

#### 3.4.0 The opening move — where exact division first enters [p. 9]

*We assume that G is a non-cyclic group of odd order `|G| = n = qm` with
`(m, q) = 1`. This implies that `G = M ⋊ C`, where `C ≃ C_q` and `M` is
its normal complement.* The paper compresses this to one sentence; the
content, needed verbatim for formalisation, is: the Sylow `q`-subgroup
`C` of `G` has order exactly `q` — because `q` exactly divides `n` — hence
is cyclic of prime order; `N_G(C)/C_G(C)` embeds in `Aut(C_q) ≅ C_{q−1}`,
but every prime divisor of `|G|` is `≥ q` while every prime divisor of
`q − 1` is `< q`, so the image is trivial, `N_G(C) = C_G(C)`, and
**Burnside's normal `q`-complement theorem** yields a normal `q`-complement
`M`; then `G = M ⋊ C`. `[status: Burnside's transfer theorem IS in
mathlib — MonoidHom.ker_transferSylow_isComplement' in
Mathlib/GroupTheory/Transfer.lean, already used by the project in
General/NonNormalSylow.lean; the smallest-prime normaliser-centraliser
argument is elementary new glue, no machinery — see §4.4]`

#### 3.4.1 Proposition D at `q = 3` [pp. 9–10, verified at the pages]

Assume `ψ(G)/ψ(|G|) > 85/301` for contradiction; **induct on `|G|`**.

**D3.1 (the direct-product exclusion).** If `G = M × C`, then
`ψ(G) = ψ(M)ψ(C)` with `M` non-cyclic and `3 ∤ |M|`; the smallest prime
divisor of `|M|` is `≥ 5`, so **Theorem 4 of [14] — the `f(q)` bound of
[4], §2 above — and Lemma 2.1** give
`ψ(M) ≤ f(5)ψ(|M|) = (121/521)ψ(|M|)`, hence
`ψ(G) ≤ (121/521)ψ(|G|) < (85/301)ψ(|G|)`, contradiction. **Therefore `C`
is not normal in `G`.** `[status: this is the consumption of [4] inside
[5] — the coupling of §1; here applied to `M` of possibly prime-power
order]`

**D3.2 (the small-index element).** `p₂ ≥ 5` clearly — else `n = 3` and
`G` cyclic. By Lemma 2.3(4), `ψ(|G|) ≥ 3/(p₂+1) · n²`, so
`ψ(G) > (85/301)ψ(|G|) ≥ 255/(301(p₂+1)) · n²`; averaging, some `x ∈ G`
has `o(x) > 255/(301(p₂+1)) · n`, hence
`[G : ⟨x⟩] < (301/255)(p₂+1) < 2p₂` — the last inequality since
`301(p₂+1) < 510·p₂` reduces to `301 < 209·p₂`, true for `p₂ ≥ 5`.
`[status: T1 plus averaging, machine-checked pattern; arithmetic
elementary]`

**D3.3 (case `p₂ ∤ [G : ⟨x⟩]` — the normal-Sylow branch).** Then `⟨x⟩`
contains a cyclic Sylow `p₂`-subgroup `P`; `⟨x⟩ ≤ N_G(P)` gives
`[G : N_G(P)] < 2p₂`; the Sylow congruence `[G : N_G(P)] = 1 + kp₂` with
`k ≥ 0`; `1 + kp₂ < 2p₂` forces `k ∈ {0, 1}`; and `k = 1` is impossible
**because `G` has odd order** — `1 + p₂` is even and cannot divide the odd
number `n`. Hence `P ⊴ G`, cyclic normal Sylow. By Lemma 2.3(5) (AAI
Corollary B) `ψ(P)ψ(G/P) ≥ ψ(G) > (85/301)ψ(P)ψ(|G/P|)`, so
`ψ(G/P) > (85/301)ψ(|G/P|)`. Since `3` divides `|G/P|` — which therefore
still has the shape `3m₁` with `(m₁, 3) = 1`, **exact division inherited
by the quotient** — the induction hypothesis applies: `G/P` cannot be
non-cyclic, so **`G/P` is cyclic**. Write `G = P ⋊ F` with `F ≅ G/P`
cyclic (Schur–Zassenhaus); `3 ∣ |F|`. Now comes the step the paper
compresses into the clause *"since C is not normal in G, 3 does not
divide C_F(P)"* — spelled out to formalisation grade, because the
original Sylow `3`-subgroup `C` is not literally a subgroup of the chosen
complement `F`. Let `D` be the unique subgroup of order `3` of the cyclic
group `F` (it exists since `3 ∣ |F|`). **Claim: `D` does not centralise
`P`.** For suppose it did. Then `P ≤ N_G(D)` (centralising implies
normalising) and `F ≤ N_G(D)` (since `F` is abelian, `D ⊲ F`); since
`G = P ⋊ F` is generated by `P` and `F` together, `N_G(D) = G`, so
`D ⊴ G`. But `3` exactly divides `|G|`, so the Sylow `3`-subgroups of `G`
have order exactly `3`; `D` is a normal subgroup of order `3`, hence
itself a Sylow `3`-subgroup, and a normal Sylow subgroup is the unique
one — forcing `C = D` and `C ⊴ G`, contradicting the hypothesis that `C`
is not normal in `G`. Hence `D` acts nontrivially, and since `D` is the
unique order-`3` subgroup of `F`, `3 ∤ |C_F(P)|` — the centraliser
contains no element of order `3`. By Lemma 2.3(7) (the
trivial-or-fixed-point-free dichotomy) the order-3 elements of `F` act
fixed-point-freely, so `Aut(P)` has an element of order 3, forcing
`3 ∣ |Aut P| = p₂^{a−1}(p₂−1)`, hence `p₂ ≡ 1 (mod 3)` and `p₂ ≥ 7`, so
`g₃(p₂) ≤ g₃(7)` by Lemma 2.1. Now **Lemma 2.5** applies:

```
ψ(G)/ψ(|G|) ≤ (p₂² − p₂ + 1 + 6p₂)/(7(p₂² − p₂ + 1)) = g₃(p₂) ≤ g₃(7) = 85/301,
```

contradiction. `[status: the branch is fully parallel to the project's
own Step-2/Step-4 architecture; the new content is Lemma 2.5 as a package,
the complement-normalisation chain displayed above, and the
p₂ ≡ 1 (mod 3) modular deduction — glue, not machinery; the chain is on
the gap list as sylow_minFac_nonnormal_forces_coprime_action, §4.5]`

**D3.4 (case `p₂ ∣ [G : ⟨x⟩]` — the prime-index branch).** Then
`[G : ⟨x⟩] = p₂`, and **Theorem 3.1 of [13] — the project's (T4),
machine-checked as thm31Statement_proved** — gives `G = P ⋊ F` with `P` a
normal Sylow `p₂`-subgroup, `F` cyclic, and either (i) `P` cyclic, (ii)
`G` nilpotent, or (iii) the exceptional `(⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩` configuration.
Case (i) contradicts the previous paragraph's argument; case (ii) makes
`C` normal in `G`, contradiction. In case (iii), **Lemma 2.4 — the
project's (T5), machine-checked as lemma24Statement_proved** — gives
`ψ(G) < ψ(⟨a⟩×⟨b⟩)ψ(⟨y⟩)`; **Theorem 9 (the `f` bound of [4])** applied
to the non-cyclic `⟨a⟩×⟨b⟩` gives
`ψ(G) < f(p₂)·ψ(|⟨a⟩×⟨b⟩|)ψ(⟨y⟩) = f(p₂)ψ(|G|)` — the equality
`ψ(|⟨a⟩×⟨b⟩|)ψ(⟨y⟩) = ψ(|G|)` by coprimality, both factors cyclic of
coprime order — and since `p₂ ≥ 5`, Lemma 2.1 gives `f(p₂) ≤ f(5) = 121/521`.
Thus `ψ(G) < (121/521)ψ(|G|) < (85/301)ψ(|G|)`, contradiction.
**Proposition D at `q = 3` is complete.** `[status: the application of
the `f`-bound to the exceptional group ⟨a⟩×⟨b⟩ in this branch is
already machine-checked — `psiRatio_case3_sylow_le_hlmF` in
`General/PrimeIndexArithmetic.lean` is exactly this instance
(`psi P / psiC (r^α) ≤ hlmF r` at `r ≥ 5`); what remains unformalised
in Proposition D is: the opening-step application of [4]'s bound to `M`
(D3.1 — the general odd-`q` inequality, gt-brief-02's target), the
Lemma-2.5 package, the opening Burnside decomposition, the
complement-normalisation chain, the modular deduction, and the
certificates of rows 8/15]`.

#### 3.4.2 Proposition D at `q > 3` [pp. 9–10]

Assume `ψ(G)/ψ(|G|) > f(p)` with `p` the smallest prime above `q`; induct
on `|G|`. **Not consumed by Corollary 2** but extracted for completeness.

**Dq.1.** If `G = M × C`: `ψ(G)/ψ(|G|) = ψ(M)/ψ(|M|)`; `M` non-cyclic
with smallest prime divisor `q₂ ≥ p`; **Theorem 9 ([4]'s bound)** and
Lemma 2.1 give `ψ(M)/ψ(|M|) ≤ f(q₂) ≤ f(p)`, contradiction. So `C` is
not normal in `G`.

**Dq.2.** `ψ(|G|) ≥ q/(p₂+1)·n² > ((q−1)/p₂)·n²` — the second inequality
the paper's harmless weakening; averaging gives `x` with
`[G : ⟨x⟩] < (p⁵+1)p₂/((p⁴+p³−p²+1)(q−1))`. **By Bertrand's postulate**
`p ≤ 2q − 2`, so `q − 1 ≥ p/2`, hence
`[G : ⟨x⟩] < 2(p⁵+1)p₂/((p⁴+p³−p²+1)p) < 2p₂` — the last since
`2(p⁵+1) < 2(p⁴+p³−p²+1)p` reduces to `p⁵+1 < p⁵+p⁴−p³+p`, true.
`[status: Bertrand's postulate is in mathlib —
Nat.exists_prime_lt_and_le_two_mul]`

**Dq.3 (case `p₂ ∤ [G : ⟨x⟩]`).** As at `q = 3`: `P` normal cyclic Sylow,
`G/P` cyclic by induction (the quotient inherits `qm₁` with `(m₁,q) = 1`),
`G = P ⋊ F`, `F` cyclic, `q ∣ |F|`; `C` not normal forces the order-`q`
subgroup of `F` to act nontrivially — by the same complement-normalisation
chain spelled out in D3.3, mutatis mutandis — hence fixed-point-freely by
Lemma 2.3(7), so `p₂ ≡ 1 (mod q)`, `p₂ ≥ q₁` and `g_q(p₂) ≤ g_q(q₁)`. Lemma 2.5
then gives `ψ(G)/ψ(|G|) ≤ g_q(p₂) ≤ g_q(q₁) < f(p)` — the last inequality
being **Proposition 2.2(2)**, the Bertrand-fed arithmetic pivot —
contradiction.

**Dq.4 (case `p₂ ∣ [G : ⟨x⟩]`).** `[G : ⟨x⟩] = p₂`; Theorem 3.1 of [13]
trichotomy. `P` cyclic contradicts as above; `G` nilpotent makes `C`
normal; the exceptional case gives, by Lemma 2.4 and Theorem 9,
`ψ(G) < f(p₂)ψ(|G|) ≤ f(p)ψ(|G|)` — since `p₂ ≥ p` and `f` decreases —
contradiction. **Proposition D is complete.**

#### 3.4.3 Proposition E at `q = 3` [pp. 10–12, verified at the page]

**E3.0 (the construction direction).** If `G = C_k × (C₇ ⋊ C₃)` with
`(k, 42) = 1`: `ψ(G) = ψ(C_k)ψ(C₇ ⋊ C₃) = ψ(C_k)·(7²−7+1+14·3) = 85·ψ(C_k)`
— the count being `ψ(C₇) = 43` inside the normal subgroup and `14`
elements outside, each of order exactly `3` because the action is
fixed-point-free — while `ψ(|G|) = ψ(C_k)ψ(C₇)ψ(C₃) = 301·ψ(C_k)`, so
`ψ(G)/ψ(|G|) = 85/301`. `[status: the faithful prime-prime extremal
configuration and its exact psiRatio are machine-checked in generality
— Parametric/PrimePrimeExtremal.lean, psiRatio_group_formula, with the
fixed-point-free coset order count in CoprimeActions.lean — but the
numeric instantiation at ell = 3, p = 7 evaluating to the numerals 85
and 301 is not currently a named Lean fact; it is certificate work on
the machine-checked general formula]`.

Now the "only if": suppose `q = 3`, `|G| = n = 3m`, `(m, 3) = 1` and
`ψ(G)/ψ(|G|) = 85/301`. `G` non-cyclic, `G = M ⋊ C` as in §3.4.0; the
least prime divisor `r` of `|M|` satisfies `r ≥ 5`. Induct on `|G|`.

**E3.1.** If `G = M × C`: `M` non-cyclic, Theorem 9 and Lemma 2.1 give
`ψ(M) ≤ ((5³−5+1)(5+1)/(5⁵+1))·ψ(|M|) = (121/521)·ψ(|M|)`
— the factored form of `f(5)`, since `(r²−1)r+1 = r³−r+1` — hence `ψ(G)/ψ(|G|) = ψ(M)ψ(C)/(ψ(|M|)ψ(C)) ≤ 121/521 < 85/301`,
contradiction. **`C` is not normal in `G`.**

**E3.2.** The averaging step is rerun with equality:
`ψ(G) = (85/301)ψ(|G|) ≥ 255/(301(p₂+1))·n²`, giving `x` with
`[G : ⟨x⟩] < (301/255)(p₂+1) < 2p₂` exactly as in D3.2.

**E3.3 (case `p₂ ∤ [G : ⟨x⟩]`).** `P` normal cyclic Sylow as before.
Lemma 2.3(5): `ψ(P)ψ(G/P) ≥ ψ(G) = (85/301)ψ(P)ψ(|G/P|)`, **with equality
if and only if `P` is central** — the equality case of AAI Corollary B,
load-bearing here. So `ψ(G/P) ≥ (85/301)ψ(|G/P|)` with
`|G/P| = 3m₁`, `(m₁, 3) = 1`.

*If `G/P` is non-cyclic*: Proposition D forces equality
`ψ(G/P) = (85/301)ψ(|G/P|)`, hence `ψ(P)ψ(G/P) = ψ(G)`, so `P` is central
and `G = P × F` with `F ≅ G/P`; by induction
`G/P = C_k × (C₇ ⋊ C₃)` with `(k, 42) = 1`; since `(|P|, |G/P|) = 1`,
`(|P|, 42k) = 1` and `G = C_|P| × F = C_{k|P|} × (C₇ ⋊ C₃)` with
`(k|P|, 42) = 1` — as required.

*If `G/P` is cyclic*: `G = P ⋊ F`, `F` cyclic, `3 ∣ |F|`; `C` not normal
forces `3 ∤ |C_F(P)|` exactly as in D3.3, so `C₃` acts fixed-point-freely,
`p₂ ≡ 1 (mod 3)`, `p₂ ≥ q₁ = 7` and `g₃(p₂) ≤ g₃(7)`. Lemma 2.5 gives

```
ψ(G)/ψ(|G|) ≤ (p₂²−p₂+1+6p₂)/(7(p₂²−p₂+1)) = g₃(p₂) ≤ g₃(q₁) = ψ(G)/ψ(|G|),
```

so equality holds throughout: `p₂ = q₁ = 7`, and — by the
equality-propagation note of §3.2 — `|P| = p₂ = 7`. Since `p₂ = 7` is the
largest prime divisor of `|G|` and `P` its Sylow subgroup, `F` is cyclic
of order `3·5^c` for some `c ≥ 0` — the only primes available below `7`
being `3` and `5`, and `3` exactly dividing `n` — so
`G = C₇ ⋊ (C₃ × C_{5^c})`. **No 5-element can act fixed-point-freely on
`C₇`** — `Aut(C₇) ≅ C₆` has no element of order `5` — so by Lemma 2.3(7)
the `C_{5^c}` factor acts trivially; since `3 ∤ |C_F(P)|` the `C₃` factor
acts fixed-point-freely, hence faithfully with the orbits forcing the
non-abelian `C₇ ⋊ C₃`; therefore `G = C_{5^c} × (C₇ ⋊ C₃)` with
`(5^c, 42) = 1` — as required.

**E3.4 (case `p₂ ∣ [G : ⟨x⟩]`).** `[G : ⟨x⟩] = p₂`; Theorem 3.1 of [13]
trichotomy. `P` cyclic: the previous arguments apply — the trichotomy
itself supplies the cyclic complement `F` with `G = P ⋊ F`, and `G/P ≅ F`
is therefore cyclic *because the complement given by (T4) is cyclic*, so
the cyclic-complement branch of the argument reruns verbatim and the
conclusion `G = C_{5^c} × (C₇ ⋊ C₃)` follows as above. `G` nilpotent contradicts
`C` non-normal. The exceptional case: since `p₂ ≥ 5`, Lemma 2.4, Theorem
9 and Lemma 2.1 give the strict chain

```
ψ(G) < ψ(⟨a⟩×⟨b⟩)ψ(⟨y⟩) ≤ f(p₂)ψ(|G|) ≤ f(5)ψ(|G|) = (121/521)ψ(|G|) < (85/301)ψ(|G|),
```

contradicting the equality assumption. **Proposition E at `q = 3` is
complete.**

#### 3.4.4 Proposition E at `q > 3` [pp. 12–13]

Not consumed by Corollary 2; extracted for completeness.

**Eq.0 (construction).** If `G = C_k × C_q × C_p × C_p` with `(k, p!) = 1`:
`ψ(C_p × C_p) = (p²−1)p+1` per non-identity element of order `p`
contributing `p`, so the ratio
`ψ(C_p × C_p)/ψ(C_{p²}) = ((p²−1)p+1)(p+1)/(p⁵+1) = (p⁴+p³−p²+1)/(p⁵+1) = f(p)`,
and coprimality of all factors gives `ψ(G)/ψ(|G|) = f(p)`.

**Eq.1.** For the "only if", suppose `ψ(G)/ψ(|G|) = f(p)`; `G = M ⋊ C` as
usual; `r` the least prime divisor of `|M|`, `r ≥ p`. If `G = M × C`:
`ψ(G)/ψ(|G|) = ψ(M)/ψ(|M|) ≤ f(r) ≤ f(p)` by Theorem 9 and Lemma 2.1, so
equality forces `r = p` and `ψ(M)/ψ(|M|) = f(p)`; **Theorem 9's own
equality classification** then gives `M = C_p × C_p × C_k` with
`(k, p!) = 1`, hence `G = C_q × C_p × C_p × C_k` as required. **This is
the one place Theorem A consumes the equality classification of [4] — and
it is inside part (2), which Corollary 2 never uses** (part (1) consumes
only the inequality). So assume `C` not normal.

**Eq.2.** Averaging with equality: `ψ(G) = f(p)ψ(|G|) ≥ f(p)q/(p₂+1)·n²`,
giving `x` with `[G : ⟨x⟩] < (p₂+1)/(f(p)q)`. Bertrand: `p ≤ 2q − 3`, so
`q ≥ (p+3)/2`; since `f(p) > 1/p` — which reduces to
`p⁴+p³−p²+1 > (p⁵+1)/p`, i.e. `p⁵+p⁴−p³+p > p⁵+1`, true for `p ≥ 2` —
`f(p)q > (p+3)/(2p)`. Hence
`[G : ⟨x⟩] < 2p(p₂+1)/(p+3) < 2p₂`, the last inequality because
`2p(p₂+1)/(p+3) < 2p₂` iff `p(p₂+1) < p₂(p+3)` iff `p·p₂ + p < p·p₂ + 3p₂`
iff `p < 3p₂`, true.

**Eq.3 (case `p₂ ∤ [G : ⟨x⟩]`).** `P` normal cyclic Sylow;
`ψ(G/P) ≥ f(p)ψ(|G/P|)` with equality-iff-central as before. If `G/P`
non-cyclic: Proposition D forces equality, `P` central, `G = P × F`;
induction gives `G/P = C_q × C_p × C_p × C_{k₁}` with `(k₁, p!) = 1`, and
`G = C_{k₁|P|} × C_q × C_p × C_p` with `(k₁|P|, p!) = 1` — as required.
If `G/P` cyclic: `G = P ⋊ F`, the order-`q` subgroup acts
fixed-point-freely (same complement-normalisation chain as D3.3,
see §3.4.1), `p₂ ≡ 1 (mod q)`, `p₂ ≥ q₁` — the paper writes `p₁`
for `q₁` here — and Lemma 2.5 gives
`ψ(G)/ψ(|G|) ≤ g_q(p₂) ≤ g_q(q₁) < f(p)` by Proposition 2.2(2) —
**strict** inequality, contradicting the equality assumption. Note the
contrast with part (1): at `q = 3` equality can be reached through this
branch because `g₃(7) = 85/301` exactly; at `q > 3` the branch is killed
strictly by Proposition 2.2.

**Eq.4 (case `p₂ ∣ [G : ⟨x⟩]`).** As before: `P` cyclic contradicts
through the cyclic branch; nilpotent contradicts `C` non-normal; the
exceptional case gives the strict chain
`ψ(G) < ψ(⟨a⟩×⟨b⟩)ψ(⟨y⟩) ≤ f(p₂)ψ(|G|) ≤ f(p)ψ(|G|) = ψ(G)` —
contradiction. **Proposition E is complete, hence Theorem A.**

**Corollary B** [p. 13] is the uniform numeric form (`85/301 ≈ 0.282` at
`q = 3`; `337/2101 ≈ 0.160` at `q > 3` since `f(p) ≤ f(7) = 337/2101`),
proved by the monotonicity of `f`; **Corollary C** [pp. 4–5] is the
`n = mq^α` table over all `α`, using [7], [14], [17] — neither corollary
is consumed by the project, and Corollary C's additional inputs are not
inventoried here because they are outside the mission entirely.

### 3.5 Dependency inventory of [5] Theorem A at `q = 3`, with project status

Only pieces consumed by the `q = 3` parts are inventoried as load-bearing;
pieces exclusive to `q > 3` are marked.

| # | consumed piece | where used | project status |
|---|---|---|---|
| 1 | Burnside normal `q`-complement at smallest-prime exact division | §3.4.0, the opening move | **mathlib-verified, new glue needed** — `MonoidHom.ker_transferSylow_isComplement'` is in use in the project; the smallest-prime `N_G(C) = C_G(C)` argument is elementary new glue (§4.4) |
| 2 | `ψ(C_n) ≥ qn²/(p+1)` — Lemma 2.3(4), T1 | D3.2/E3.2 averaging | **machine-checked** — project Step 1 |
| 3 | averaging over `G` for a large-order element | D3.2/E3.2 | **machine-checked** — the `exists_zpowers_index_lt_*` family (`General/SylowIndexFour.lean`, `General/SylowIndexQ.lean`, `exists_zpowers_index_lt_maxPrimeFac_of_psiC_le` in `General/CyclicMaximality.lean`), which bundles the T1 scaling, the averaging, and the index conversion in one |
| 4 | Sylow congruence, odd-order excludes `1 + p₂` | D3.3/E3.3 | **machine-checked pattern** — General/SylowSmallIndex.lean |
| 5 | AAI Corollary B, equality iff central | E3.3 | **machine-checked** — psi_le_mul_complement_and_eq_iff_centralizer |
| 6 | [4]'s `f`-bound (Theorem 4 of [4] = Theorem 9 of [5]) | D3.1/E3.1, D3.4/E3.4 | **the WS2-extracted input — the mission's core gap, unformalised** — with one honest exception: the exceptional-configuration instance `psiRatio_case3_sylow_le_hlmF` (`General/PrimeIndexArithmetic.lean`) is already machine-checked, covering the D3.4/E3.4 application to `⟨a⟩×⟨b⟩`; the gap is the general inequality needed at the opening step for `M` |
| 7 | `f` decreasing down to `f(5)` at integers `≥ 5` | D3.1, Dq.x | **machine-checked in exactly the needed form** — `hlmF_le_121_521`; every mission-critical application is a comparison down to `f(5)` at a prime `r ≥ 5`; general monotonicity belongs only to the orphaned `q > 3` material |
| 8 | `121/521 < 85/301` | D3.1/E3.1, E3.4 | **certificate work, zero machinery** — `hlmF 5 = 121/521` (`hlmF_five`) and the endpoint monotonicity `hlmF_le_121_521` are machine-checked in `General/CyclicArithmetic.lean`, but the numeral comparison with `85/301` is not currently a named lemma anywhere (`85/301` appears nowhere in the development, exactly because Theorem A is unformalised); it is a one-line `norm_num` |
| 9 | Lemma 2.3(6) — the exact semidirect identity, T2 | inside Lemma 2.5 | **machine-checked** — psi_eq_of_isComplement_and_fixedPointFree |
| 10 | Lemma 2.3(7) — trivial-or-fixed-point-free dichotomy | D3.3/E3.3, the modular step | **machine-checked** — `mulAut_trivial_or_fixedPointFree` in `General/CoprimeActions.lean` |
| 11 | Lemma 2.8 of [13]: `λ(p) ≤ λ(p^α)` for `λ(k) = ψ(k)/k`, strict for `α > 1` — the equality propagation of Lemma 2.5 | inside Lemma 2.5 | **NOT machine-checked — elementary new certificate work, honestly reclassified**: the unnormalised monotonicity `psiC_prime_pow_mono` exists in `General/CyclicArithmetic.lean`, but the normalised ratio comparison does not; it unrolls on the machine-checked closed form `psiC_prime_pow` as follows: `psiC(p^α)/p^α ≥ psiC(p)/p` cross-multiplies to `p(p^{2α+1}+1) ≥ p^α(p³+1)`, whose difference factors exactly as `p^{2α+2} + p − p^{α+3} − p^α = p(p^{α−1}−1)(p^{α+2}−1)` — non-negative for `α ≥ 1` and strictly positive for `α > 1`, which is exactly the equality-propagation certificate gt-brief-03 needs. On the gap list as part of the `hlm_lemma25` package — glue, not machinery |
| 12 | cyclic divisor drop `ψ(Z)/ψ(F) ≤ 1/(q²−q+1)` | inside Lemma 2.5 | **machine-checked** — psiC_div_le_inv_quad_of_prime_dvd_div |
| 13 | **Lemma 2.5 as a packaged lemma** — `g_q(p)` bound incl. its equality propagation (`α = 1` at equality) | D3.3/E3.3 — the quantitative heart | **NOT yet packaged in the project** — ingredients: rows 9 and 12 machine-checked, row 11 elementary new certificates; the package assembly itself is the mission's first-order obligation |
| 14 | the modular deduction: nontrivial order-3 action ⇒ `3 ∣ |Aut C_{p₂^a}|` ⇒ `p₂ ≡ 1 (mod 3)` | D3.3/E3.3 | **elementary new glue** — `(Z/p₂^aZ)×` cardinality machine-checked in mathlib; the extraction into a contradiction is glue, not machinery |
| 15 | `g₃(7) = 85/301` and `g₃` decreasing in the second argument | D3.3/E3.3 | **endpoint arithmetic, elementary** — the general `g_q` monotonicity is calculus in the paper but finite arithmetic in use |
| 16 | Theorem 3.1 of [13] — the prime-index trichotomy, T4 | D3.4/E3.4 | **machine-checked** — `thm31Statement_proved` in `General/PrimeIndex.lean`, used in Step 4 |
| 17 | Lemma 2.4 — the exceptional-case strictness, T5 | D3.4/E3.4 | **machine-checked** — `lemma24Statement_proved` in `General/SemidirectIdentities.lean` |
| 18 | the extremal group count: `ψ(C₇ ⋊ C₃) = 85` | E3.0 | **machine-checked in generality, not yet instantiated** — the parametric formula `psiRatio_group_formula` in `Parametric/PrimePrimeExtremal.lean` is machine-checked, but its numeric evaluation at `ell = 3, p = 7` to the numerals `85` and `301` is not currently a named Lean fact — certificate work on the general formula |
| 19 | `Aut(C₇) ≅ C₆` excludes 5-actions | E3.3 | **elementary glue** — mathlib has `(Z/7Z)×` cyclic of order 6 |
| 20 | strong induction on `|G|` within the exact-division class | architecture | **pattern present** — no machinery |
| 21 | Bertrand's postulate | Dq.x/Eq.x only (`q > 3`) | **mathlib-verified** — Nat.bertrand; not needed for the consumed half |
| 22 | Proposition 2.2(2): `g_q(q₁) < f(p)` for `q > 3` | Dq.3/Eq.3 only | **not consumed at `q = 3`** — at `q = 3` the paper verifies `85/301 = g₃(7) > f(5)` by hand, pure `norm_num` |
| 23 | Theorem 9's equality classification (Proposition 7 of [4]) | Eq.1 only (`q > 3` construction branch) | **not consumed** — see §2.5's honest accounting |
| 24 | Theorem 3.2 of [13] (the `2m` paper's ψ-formula) | inside Lemma 2.4 only | **already inside the machine-checked T5** — no separate obligation |
| 25 | the complement-normalisation chain: the order-3 subgroup `D` of the cyclic complement centralising `P` forces `D ⊴ G`, hence — the Sylow `3`-subgroups having prime order by exact division — `C = D ⊴ G`, contradiction; so non-normality of `C` forces the faithful fixed-point-free action | D3.3/E3.3, the step the paper compresses to "since C is not normal in G" | **elementary new glue, honestly on the gap list** — subgroup-of-cyclic-group uniqueness, normaliser generation from the complement decomposition, Sylow conjugacy/uniqueness: all mathlib-available, but the chain is real glue with no existing packaged form in the project (`sylow_minFac_nonnormal_forces_coprime_action`, §4.5) |

**Extraction completeness declaration for [5].** Every line of the proofs
of Propositions D and E in [5] Sections 3–4 is accounted for above: each
case split traced, each citation resolved to its source, each inequality
verified against the rendered pages (pp. 6–13; the derivative computations
of Lemma 2.1 at p. 6, the Lemma-2.5 assembly at p. 8, the `q = 3` branches
at pp. 9–11, the `q > 3` branches at pp. 10–13). The only inputs to the
`q = 3` half not already machine-checked in the project are: **[4]'s
Proposition 6** (the WS2-extracted input — the mission's central object),
**Lemma 2.5 as a package** (including its row-11 ratio certificates), the
**multi-step elementary glue** of rows 1, 14, 19, 25, and the **arithmetic
certificates** of rows 8 and 15 — every one of them elementary, none of
them machinery; row 7 is machine-checked in exactly the needed form.
Nothing else. Corollaries B and C are extracted at statement level
and explicitly not consumed.

## 4. The consumption map, reuse inventory, and costing

### 4.1 The two consumption sites, typed as target statements in project notation

No Lean registration is made in this brief — these are paper-level scoping
statements in the project's own encoding idiom (`General/Statements.lean`
style), the exact shapes the proof briefs of §4.3 must discharge.

**Site [4] — already encoded verbatim in the project.** The project
carries the exact encoding as `Thm9Statement` in
`General/Statements.lean`:

```
def Thm9Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    psiRatio H ≤ hlmF ((Fintype.card H).minFac : ℚ)
```

This is precisely [4]'s Proposition 6/Theorem-4 inequality — **but note
the scope decision the extraction forces**: as encoded it quantifies over
all finite groups including even-order ones (`q = 2`), whose proof in [4]
passes through the `7/11` theorem of the 2018 exact-upper-bound paper
([4]'s Theorem 1, proved in [12] there) — an entire further paper,
machine-checked nowhere, and **never consumed** by the project: Corollary
2 applies the bound only at odd `q ≥ 5`, and [5]'s own proof applies it
only at odd `q` (to `M` with least prime divisor `≥ 5` and to `p₂ ≥ 5`;
see §3.4.1–2). The scoped target is therefore the odd form:

```
def Thm9StatementOdd : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    psiRatio H ≤ hlmF ((Fintype.card H).minFac : ℚ)
```

Since the smallest prime divisor of an odd-order group is odd, this is
exactly Proposition 6 for odd `q` — self-contained per §2.4, with the
`q = 2` step of the paper's proof irrelevant rather than missing. The
consumption in Corollary 2 additionally uses `f(q) ≤ f(5)` for `q ≥ 5` —
and this is already machine-checked in exactly the needed form: the
endpoint theorem `hlmF_le_121_521` in `General/CyclicArithmetic.lean`
gives `hlmF r ≤ 121/521` for every natural `r ≥ 5`, with `hlmF_five`
giving `hlmF 5 = 121/521`; **no general monotonicity theorem is needed
anywhere on the mission-critical path** (see §4.5). The numeral
comparison `121/521 < 85/301`, by contrast, is **not** a machine-checked
lemma anywhere — `85/301` appears nowhere in the development, exactly
because Theorem A is unformalised; it is a one-line `norm_num`
certificate, costed as such in §4.5. **The equality classification
(Proposition 7) is not part of either target** — Corollary 2 never uses
it, per §1.

**Site [5] — not yet encoded anywhere.** Theorem A part (1), both halves,
in project idiom reusing the extremal-family encoding
`IsPrimePrimeExtremalAt` of `Parametric/PrimePrimeExtremal.lean`:

```
def HlmTheoremAQ3Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    (Fintype.card H).minFac = 3 →
    ¬ 9 ∣ Fintype.card H →
    psiRatio H ≤ 85 / 301 ∧
      (psiRatio H = 85 / 301 ↔ IsPrimePrimeExtremalAt 3 7 H)
```

Encoding notes, for exactness: `IsPrimePrimeExtremalAt 3 7 H` unpacks to
`H ≃* E.group × cyclicZMod m` with `E` a faithful `C₇ ⋊ C₃` configuration
and `m.Coprime (3 * 7)` — coprimality to `21`, which for the odd `m` at
hand is the paper's `(m₁, 42) = 1` exactly; `minFac = 3` together with
`¬ 9 ∣ card` is the exact-division hypothesis `n = 3m`, `(m, 3) = 1`;
non-cyclicity (not non-nilpotence) is the theorem's own hypothesis, the
application in Corollary 2 specialising to non-nilpotent `G`.

### 4.2 The reuse inventory — mapped step by step, with the orphan accounting

The decisive structural fact, repeated because it organises everything:
**[4]'s Proposition 6 for odd `q` uses none of the heavy machinery** — no
prime-index trichotomy, no Lemma 2.4, no external input beyond the
element-order-sum toolkit the project machine-checks in full. The heavy
machinery (T4, T5) enters only inside [5]'s Propositions D/E — and there
it is **already machine-checked**. The step map:

**[4] Proposition 6, step by step (§2.4):**

| step | content | reuse |
|---|---|---|
| Setup | strong induction on the largest prime divisor `p` | pattern present (the project inducts on `\|G\|`; same well-founded fabric, new instance) |
| 2 | T1 + averaging to `[G : ⟨x⟩]` small | **machine-checked** — `exists_zpowers_index_lt_two_of_large_ratio_of_ge` family, `Q3/Equality.lean` |
| 3 | prime-power case: coset counting + polynomial comparison | counting is glue near existing index machinery; arithmetic is certificate work |
| 4 | index `< p` arithmetic | certificate work, no machinery |
| 5 | normal cyclic Sylow from small index | **machine-checked** — `General/SylowSmallIndex.lean` |
| 6 | AAI Corollary B descent | **machine-checked** — `General/CyclicMaximality.lean` |
| 7 | Schur–Zassenhaus decomposition | **mathlib**, in use in the assembly |
| 8 | strict semidirect estimate | **machine-checked in sharper exact form** — `General/CoprimeActions.lean` |
| 9 | `\|P\|/ψ(P)` rational estimate | certificate work on machine-checked formulas |
| 10 | cyclic divisor drop | **machine-checked** — `General/CyclicPrimeDrop.lean` |
| 11 | final polynomial comparison at `q ≥ 3` | certificate work, degree ≤ 7 |

**[5] Propositions D/E at `q = 3`, step by step (§3.4.1, §3.4.3):**

| step | content | reuse |
|---|---|---|
| opening | Burnside normal complement at smallest-prime exact division | **mathlib** (`MonoidHom.ker_transferSylow_isComplement'`, already used in `General/NonNormalSylow.lean`); the `N_G(C) = C_G(C)` argument is glue |
| D3.1/E3.1 | direct-product exclusion via **[4]'s bound** | this is the coupling — Brief-A output consumed here |
| D3.2/E3.2 | T1 + averaging | machine-checked, as above |
| D3.3/E3.3 | normal-Sylow branch: descent, induction, the complement-normalisation chain, modular deduction `p₂ ≡ 1 (mod 3)`, Lemma 2.5 closure | descent machine-checked; **the complement-normalisation chain, the modular deduction, and Lemma 2.5 are the genuinely new glue** — see §4.4, §4.5 |
| D3.4/E3.4 | prime-index branch: T4 trichotomy, T5 strictness, the exceptional-case `f`-instance | **all machine-checked** — `thm31Statement_proved`, `lemma24Statement_proved`, and `psiRatio_case3_sylow_le_hlmF` for the exceptional instance of [4]'s bound |
| E3.0 | extremal count `ψ(C₇ ⋊ C₃) = 85` | **machine-checked in generality** — `psiRatio_group_formula`; the numeric instantiation to `85`/`301` is certificate work, not a named fact |
| E3.3-end | final form `C_{5^c} × (C₇ ⋊ C₃)`: trivial/faithful splitting of the complement's action | glue on the machine-checked dichotomy (`mulAut_trivial_or_fixedPointFree`) and the extremal uniqueness machinery (`semidirect_primePrime_unique_of_cyclic`) |

**The honest orphan accounting.** Machine-checked pieces of the project
that the two proofs *consume* are exactly the rows above — the entire
element-order-sum toolkit is load-bearing. The orphans run the other way:
content in the *sources* that the mission never consumes —

- [4]'s Theorems 1–3 (the `q = 2` second-maximal theory) — orphaned by
  the odd-`q` scoping;
- [4]'s Proposition 7 in full, with its two external inputs (Shen–Chen–Wu
  prime-power classification; Lemma 2.1(7) from the `2m` paper) — orphaned
  because Corollary 2 needs only strict inequalities at `q ≥ 5`;
- [5]'s Theorem A part (2), Proposition 2.2(2), and Bertrand's postulate —
  orphaned at `q = 3` (but note Bertrand is in mathlib regardless:
  `Nat.bertrand` — a zero-cost orphan);
- [5]'s Corollaries B and C — orphaned outside the mission entirely.

And one reverse-orphan to record honestly: the project's own Step (4b)
machinery (`step4b_ratio_le_param` and the `Q3` equality fabric) exists
precisely *because* Theorem A's induction fails at `9 ∣ n` — the mission's
Theorem 1 is the machine-checked piece with no counterpart in either
source; nothing in the two proof briefs reuses it beyond shared toolkit.

### 4.3 The decomposition into proof briefs, priced

**Two briefs, ordered.** The coupling is one-way and strict: [5]'s proof
opens by consuming [4]'s bound (step D3.1/E3.1), so the second-maximal
inequality must be machine-checked first. The two halves are otherwise
independent in machinery and each is already large for one brief by the
track's standards. Calibration basis: the group-theory files' own sizes —
`CoprimeActions.lean` 834 lines for the exact semidirect identity family,
`CyclicMaximality.lean` 718 for AAI Corollary B, `CyclicArithmetic.lean`
988 mostly rational-arithmetic machinery, `PrimeIndex.lean` 3097 for the
T4 trichotomy (the heaviest single input, *already paid*), the `Q3`
equality fabric 1331 + 523 lines for one equality classification of the
same shape — and the Brief-57 calibration of 400–800 lines for
well-specified finite-algebra glue.

**gt-brief-02 (scoped): the odd-`q` second-maximal inequality —
`Thm9StatementOdd`.** Content: the induction architecture on the largest
prime divisor (new instance of a present pattern, ~150–250 lines); the
averaging-to-index chain reusing the machine-checked Step-1 family
(~100–150); the prime-power coset-counting case (~150–250 — the one
genuinely new *counting* argument, though its shape is the project's own
index-machinery shape); the normal-Sylow descent assembly (~150–200,
reuse-heavy); and the polynomial certificates of Steps 3, 4, 9, 11 in a
variable prime `q` (~200–400 — see the friction below). **Priced at
800–1400 lines.** The friction, named honestly: (i) the arithmetic is in
a *variable* `q`, not numerals — `nlinarith` certificates with polynomial
side-conditions are the least predictable part of every group-theory
brief this project has run, and several comparisons here are degree 5–7;
mitigation: the paper's own factorisations are extracted in §2.4 with the
cancellations displayed, so each certificate is guided rather than
searched; (ii) the well-founded induction on `p` needs the strict descent
`maxPrimeFac (G/P) < p` packaged cleanly, a known-friction Lean point
(termination arguments in the project cost disproportionately); (iii) the
coset-counting split of `ψ` over a subgroup and its complement is present
in spirit (`SylowIndexFour`/`SylowIndexQ`) but not in the exact shape
needed, so expect adaptation friction rather than verbatim reuse.

**gt-brief-03 (scoped): Theorem A at `q = 3` — `HlmTheoremAQ3Statement`.**
Content: the Burnside opening decomposition `G = M ⋊ C` (~150–300 —
mathlib's transfer machinery plus the smallest-prime
normaliser-centraliser glue); **Lemma 2.5 as a package** with its
equality propagation (~250–400 — the quantitative heart, assembling the
two machine-checked pieces — the exact semidirect identity and the cyclic
divisor drop — plus the ratio-monotonicity certificates of §3.5 row 11,
which are new but elementary); the modular deduction `p₂ ≡ 1 (mod 3)`
(~150–300 — see §4.4 for why this is glue, not machinery); the
complement-normalisation chain (~100–200 — elementary but multi-step:
uniqueness of subgroups of the cyclic complement, normaliser generation
from the complement decomposition, Sylow uniqueness at exact division;
see §4.4 item 8); the D/E
assembly reusing T4/T5 verbatim (~300–500); the equality classification
with its induction and the final `C_{5^c} × (C₇ ⋊ C₃)` splitting
(~400–600 — equality classifications are consistently the expensive half:
`Q3/Equality.lean` cost 1331 lines for the same shape, though large parts
of that fabric — the extremal family, the uniqueness theorem, the
psiRatio formula — are directly reusable here, which is why the price is
not higher). **Priced at 1300–2200 lines** (the complement-normalisation
chain added in review is inside this range). The friction, named honestly:
(i) equality propagation through a chain of ≤-steps is the project's
most consistently expensive pattern — every intermediate inequality must
be audited for strictness, and Lemma 2.5's propagation (`α = 1` forced at
equality) is exactly such a point; (ii) the induction for the equality
half runs the *whole* D/E argument with weak inequalities, doubling the
assembly surface in the worst case — the paper does exactly this
explicitly, so no compression is available; (iii) the final splitting
`F = C₃ × C_{5^c}` with the 5-part acting trivially and the 3-part
faithfully is elementary group theory but has no existing packaged form
in the project — a half-day-class friction point, not a machinery gap.

**Sequencing note.** gt-brief-02 has no dependency on anything in this
extraction beyond what is machine-checked; gt-brief-03's first consumed
input is gt-brief-02's output. Total mission-critical path:
2100–3600 lines across two briefs, **with zero new machinery** — the
entire cost is assembly, glue, and arithmetic certificates on a toolkit
that is already machine-checked. This is the extraction's central
economic finding, and it is a consequence of the project's history: T4,
T5, AAI-Corollary-B, and the exact semidirect identity were machine-checked
for Theorem 1's own proof, and [4]/[5] are built from exactly the same
toolkit — the extraction confirms the project paper's own remark that its
argument "follows the proof of Theorem A in [5]".

### 4.4 The elementary-attack check

Standing policy applied: every candidate "machinery" piece was given one
bounded examination asking whether it is elementary or already present in
disguise. The full list of candidates from the extractions, with verdicts:

1. **Burnside's normal `q`-complement** (the opening move of [5]).
   Candidate for "machinery"; verdict: **already present** — mathlib's
   `MonoidHom.ker_transferSylow_isComplement'` is not merely available but
   in use in the project (`General/NonNormalSylow.lean`, lines 127–177).
   What remains is the smallest-prime `N_G(C) = C_G(C)` argument: the
   normaliser/centraliser quotient embeds in `Aut(C_q) ≅ C_{q−1}`, and no
   prime `< q` divides `|G|`, so the action is trivial. Standard
   conjugation-action glue; no machinery.
2. **The modular deduction** (the one genuinely novel-looking step):
   a nontrivial action of an order-3 element on `P ≅ C_{p₂^a}` yields an
   order-3 automorphism, hence `3 ∣ |Aut(C_{p₂^a})| = p₂^{a−1}(p₂−1)`,
   hence `p₂ ≡ 1 (mod 3)`. Verdict: **already present in disguise** — the
   project's own prime-prime machinery is built on exactly this bridge:
   `zmodUnitMulAut`, `orderOf_zmodUnitMulAut`,
   `exists_zmod_unit_orderOf_eq_of_prime_dvd_pred`
   (`Parametric/ExtremalConstruction.lean`) identify units of `ZMod` with
   automorphisms of cyclic groups and control their orders; mathlib's
   `totient_prime_pow` gives the cardinality `φ(p₂^a) = p₂^{a−1}(p₂−1)`.
   The assembly — pulling an order-3 action back to an order-3 unit and
   reading off the divisibility — is glue of moderate size, no machinery.
   One honest caveat: the bridge in the project is currently used for
   *prime* `p` (actions on `C_p`); the prime-power case `C_{p₂^a}` needs
   the same construction over `ZMod (p₂^a)` — generality adaptation, not
   new machinery, but a real friction point since `ZMod (p^a)` is not a
   field for `a ≥ 2`.
3. **The `f`/`g` monotonicities.** The papers use calculus (derivatives).
   Verdict: **elementary** — every application is at integer/prime points,
   where the comparisons unroll to polynomial inequalities in one
   variable; the derivatives are the papers' convenience, not a logical
   input. Moreover the mission-critical path needs no monotonicity
   theorem at all: every application is a comparison down to `f(5)` at
   an integer `≥ 5`, exactly the machine-checked `hlmF_le_121_521`.
   The `g₃`-in-`p₂` comparison `g₃(p₂) ≤ g₃(7)` at variable `p₂ ≥ 7` is
   the one genuine monotonicity-shaped certificate needed — a rational
   inequality in one variable, elementary.
4. **Bertrand's postulate.** Consumed only in the `q > 3` half —
   **orphaned for the mission** — but present anyway in mathlib
   (`Nat.exists_prime_lt_and_le_two_mul`, `NumberTheory/Bertrand.lean`).
   Zero cost either way.
5. **The prime-power coset count** ([4] Step 3). Verdict: **elementary** —
   a sum-split over a subgroup and its complement with order bounds; the
   project's index machinery (`SylowIndexFour`, `SylowIndexQ`,
   `exists_zpowers_index_lt_*`) is built of exactly such splits.
   Adaptation, not machinery.
6. **Shen–Chen–Wu prime-power classification** ([4] Prop. 7 only) and
   **Lemma 2.1(7) of the `2m` paper** ([4] Prop. 7 only). Verdict: not
   attacked, because **not consumed** — the scoping decision of §4.1
   removes them from the mission-critical path entirely. Recorded here so
   the omission is deliberate, not overlooked: if the equality
   classification of [4] is ever wanted, these are real machinery-class
   external inputs and would need their own extraction brief.
7. **The exact semidirect identity, AAI Corollary B, T4, T5, the cyclic
   estimates.** Verdict: **machine-checked** — the extraction's inventory
   tables (§2.6, §3.5) already mark them; no attack needed.
8. **The complement-normalisation chain** (D3.3/E3.3 — the step the paper
   compresses into "since `C` is not normal in `G`"). Candidate for
   "perhaps already present". Verdict: **elementary glue, not present in
   packaged form** — the ingredients are all mathlib-available:
   uniqueness of subgroups of a cyclic group (`Cyclic`/`ZMod` machinery
   the project already uses), the normaliser generation argument
   (`P` and `F` generate `G` from the complement decomposition, both lie
   in `N_G(D)`), and Sylow uniqueness at exact division (a normal
   subgroup whose order is the exact prime power is the unique Sylow).
   But no existing project lemma packages the chain, and the first
   version of this extraction compressed it beyond the line-by-line
   standard — it is on the gap list as
   `sylow_minFac_nonnormal_forces_coprime_action`.

**Outcome of the check: no piece on the mission-critical path requires
new machinery.** Every candidate is machine-checked, mathlib-verified, or
elementary glue; the two genuine machinery-class inputs in the sources
are orphaned by the scoping. The honest concentration of cost is exactly
where §4.3 prices it: assembly surface, equality propagation, and
variable-prime arithmetic certificates.

### 4.5 The gap list — named lemmas, not areas

Everything missing, named as target lemmas in project idiom. **For
gt-brief-02** (`Thm9StatementOdd`):

- `hlm_prop6_induction` — the well-founded induction on
  `(Fintype.card G).maxPrimeFac` reducing to the descent chain of §2.4;
  packaging lemma, the brief's spine.
- `psi_le_primepow_of_index_eq_minFac` — the Step-3 coset count: for a
  non-cyclic `q`-group with a cyclic subgroup of index `q`,
  `psi G ≤ psiC (n/q) + (q−1)/q · n · (n/q)`-shape bound in project
  notation.
- `hlmF_step3_comparison`, `hlmF_step11_comparison` — the named rational
  certificates of Steps 3 and 11 (variable `q ≥ 3`).
- `psiC_ratio_drop_exact` — the Step-10 assembly in the exact form
  consumed: `psiC d / psiC s ≤ 1/(ℓ²−ℓ+1)` composed with
  `ψ(C_n) = ψ(P)ψ(F)` bookkeeping (the underlying drop is machine-checked;
  this is the packaging).

**For gt-brief-03** (`HlmTheoremAQ3Statement`):

- `burnside_smallest_prime_exact` — the opening decomposition: for `G` of
  odd order with `minFac = q` exactly dividing `|G|`, a normal
  `q`-complement exists and `G = M ⋊ C_q`.
- `sylow_minFac_nonnormal_forces_coprime_action` — the complement-
  normalisation chain of D3.3/E3.3: for `G = P ⋊ F` with `P` a normal
  Sylow `p₂`-subgroup, `F` cyclic coprime complement, `3 ∣ |F|` exactly
  dividing `|G|`-shape hypotheses, and the Sylow `3`-subgroup `C` not
  normal in `G`: the order-`3` subgroup of `F` does not centralise `P`.
  (The contrapositive of the chain displayed in §3.4.1: centralising
  would make the unique order-`3` subgroup normal in `G`, hence the
  unique Sylow, forcing `C` normal.)
- `hlm_lemma25` — **the** package: for `G = P ⋊ ⟨y⟩` with `P` a nontrivial
  cyclic `p`-subgroup, coprime complement, `q` the smallest prime divisor
  of `|⟨y⟩|`: `psiRatio G ≤ g_q(p)` in project notation, **with the
  equality propagation** (`psiRatio G = g_q(p) → |P| = p` — the
  `α = 1` strictness of the normalised ratio monotonicity, which is
  itself part of the package to be built: elementary on the
  machine-checked `psiC_prime_pow` closed form, see §3.5 row 11).
- `three_dvd_autCard_of_fpf_action` — the modular deduction: fixed-point-free
  order-3 action on `C_{p^a}` gives `3 ∣ p − 1`.
- `gq3_antitone` / `gq3_at_seven` — `g₃` decreasing in the second argument
  at integer points, with `g₃(7) = 85/301` (certificate work).
- `hlmF_five_lt_85_301` — the numeral certificate `121/521 < 85/301`:
  one-line `norm_num`, named here because the mission-critical path uses
  it in both propositions and `85/301` appears nowhere else in the
  development yet.
- `hlm_propD_q3` / `hlm_propE_q3` — the two propositions as named
  intermediate theorems (the brief's architecture follows the paper's).
- `extremal_split_cyclic_complement` — the final form: from the equality
  branch, `G ≅ (C₇ ⋊ C₃) × C_{5^c}`-shape splitting into
  `IsPrimePrimeExtremalAt 3 7 G` (reusing
  `semidirect_primePrime_unique_of_cyclic`).

**Explicitly not on the list** (deliberate omissions): anything for
Proposition 7 of [4], Theorem A part (2), Corollaries B/C, the `7/11`
theorem, Shen–Chen–Wu — all orphaned per §4.2; and
`hlmF_antitone_on_primes` — a general prime monotonicity theorem for
`hlmF`, which the first version of this document listed but review
correctly removed: every mission-critical application is a comparison
down to `f(5)` at an integer `r ≥ 5`, exactly the already-machine-checked
`hlmF_le_121_521`, so the general theorem is unneeded on the critical
path (it would matter only for the orphaned `q > 3` material). Should the
mission later
extend to the full Theorem 5 of [4] or the `q > 3` half of Theorem A, the
extraction above already maps exactly which of these become live.

## 5. Summary of the extraction's findings

1. Both sources were opened, read at the relevant theorems, and extracted
   line by line against the rendered pages; the completeness declarations
   are at the ends of §2.6 and §3.5.
2. Corollary 2 consumes exactly: the inequality of [4] at odd `q` (never
   the equality classification, never `q = 2`), and Theorem A part (1) of
   [5] whole. The project already encodes the first consumption verbatim
   as `Thm9Statement`; the scoped target is its odd form.
3. [5]'s own proof consumes [4]'s bound — the formalisation order is
   forced: second-maximal first, Theorem A second.
4. **Zero new machinery is needed.** T4, T5, AAI Corollary B, the exact
   semidirect identity, the cyclic arithmetic, and the extremal-family
   encoding are all machine-checked; the gaps are assembly, glue, and
   arithmetic certificates, priced at 800–1400 lines (gt-brief-02) and
   1300–2200 lines (gt-brief-03).
5. The mission-critical external inputs are exactly the two papers
   extracted here. The machinery-class inputs inside the sources
   (Shen–Chen–Wu; the `2m` paper's Lemma 2.7; the `7/11` theorem) are all
   orphaned by the scoping — deliberately, and recorded.

## 6. Status note (gt-brief-05, additive)

As of gt-brief-05 the following additional material of [5] is
machine-checked, all unconditional (standard axioms only):

1. **Theorem A part (2) at `q > 3`, the inequality half**
   (`hlmTheoremAQGt3IneqStatement_proved`): for `G` non-cyclic of odd
   order with smallest prime divisor `q > 3` exactly dividing `|G|`,
   `psiRatio G ≤ f(p)` where `p` is the smallest prime strictly above
   `q`, with `Nat.nextPrime` machine-checked against its three anchoring
   characterizations.
2. **Corollary B, the inequality content**
   (`hlmCorollaryBIneqStatement_proved`): the uniform numerals — `85/301`
   at `q = 3` (the inequality half of the already machine-checked
   Theorem A part (1)) and `337/2101` at `q > 3` (the variable-`q`
   Proposition D descended through `f(p) ≤ f(7)`).
3. The supporting machinery, all new and additive: the **strong form of
   Bertrand's postulate** (`exists_prime_strong_bertrand`,
   `nextPrime_add_two_le`) — for `3 < n` a prime in `(n, 2n − 2]`,
   Bertrand's original assertion, proved by mirroring mathlib's
   central-binomial analysis with the extra prime factor absorbed at the
   same concavity threshold `512` plus an explicit prime ladder below;
   the variable-`q` certificate layer (`hlmF` and `hlmGQ` monotonicity,
   the Proposition-2.2 polynomial pivot `prop22_chain`); and the
   variable-`q` structural glue (complement normalisation, the modular
   deduction, exact-division quotient inheritance).

**What is not machine-checked, said plainly**: every equality
classification at `q > 3` — Proposition E at `q > 3`, the equality half
of Theorem A part (2), and the equality characterizations of Corollary B
— is Tier-2 material (through Proposition 7 of [4] and two further
papers) and no part of gt-brief-05. Nothing here is evidence toward any
equality case at `q > 3`.

