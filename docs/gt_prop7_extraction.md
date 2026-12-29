# Proposition 7 of the second-maximal paper and the `q > 3` equality classifications — extraction and consumption map

**gt-brief-10, 2026-12-27. A living extraction document of the
group-theory track.** This document extracts Proposition 7 of Herzog,
Longobardi and Maj's second-maximal paper, the two external inputs its proof
uses, and the exact consumption of that proposition by the equality halves of
the odd-order paper at `q > 3`. It is an extraction and costing document only:
**nothing is proved here, no Lean file is created or modified, and no statement
in this document is a new result or a discovery**. Page citations are to the
arXiv-v1 pagination of the two arXiv sources. Critical statements and proofs
are checked against rendered pages, not only against extracted text; where a
source cannot be opened, the statement is marked **UNVERIFIED** and attributed
to the citing paper, never to the unopened source.

## Bibliographic data and reference-key disambiguation

The two principal sources are:

- **[4]** M. Herzog, P. Longobardi, M. Maj, *The second maximal groups with
  respect to the sum of element orders*, arXiv:1901.09662v1 [math.GR],
  28 January 2019, 12 pages; published in J. Pure Appl. Algebra 225 (2021),
  106531. Local working copy `tmp/hlm-second-maximal-1901.09662.pdf`
  (temporary, uncommitted).
- **[5]** M. Herzog, P. Longobardi, M. Maj, *Sums of element orders in groups
  of odd order*, arXiv:1905.12291v1 [math.GR], 29 May 2019, 14 pages;
  published in Internat. J. Algebra Comput. (2021),
  doi:10.1142/S021819672140004X. Local working copy
  `tmp/hlm-odd-order-1905.12291.pdf` (temporary, uncommitted).

The bracket numbers **[4]** and **[5]** are those of the project paper's
bibliography. The internal keys differ:

| work | key in the project paper | key inside [4] | key inside [5] |
|---|---:|---:|---:|
| Amiri–Jafarian Amiri–Isaacs, *Sums of element orders in finite groups*, Comm. Algebra 37 (2009) | [1] | [1] | [1] |
| HLM, *An exact upper bound for sums of element orders in non-cyclic finite groups*, J. Pure Appl. Algebra 222 (2018) | [2] | [12] | [11] |
| HLM, *Sums of element orders in groups of order `2m` with `m` odd*, Comm. Algebra 47 (2019), 2035–2048, doi:10.1080/00927872.2018.1527924 | [3] | [14] | [13] |
| HLM, *The second maximal groups …* (this extraction's [4]) | [4] | — | [14] |
| HLM, *Sums of element orders in groups of odd order* (this extraction's [5]) | [5] | — | — |
| Shen–Chen–Wu, *On groups with the second largest value of the sum of element orders*, Comm. Algebra 43(6) (2015), 2618–2631, doi:10.1080/00927872.2014.900686 | not in the project paper | [16] | [17] |

Thus "Theorem 4 of [14]" inside [5] is the `f(q)` bound of the project
paper's [4], restated in [5] as [5]'s own Theorem 9; "Lemma 2.7 of [14]"
inside [4] is Lemma 2.7 of the `2m` paper (the project paper's [3]); and
"Theorem 4.4(1) and Lemma 4.2 of [16]" inside [4] refers to Shen–Chen–Wu.
When this document writes `[4]`, `[5]`, `[2m]` and `[SCW]` without numerals,
it means the four rows above in the project-paper sense, the `2m` paper and
the Shen–Chen–Wu paper respectively.

## Honesty frame and scope

This is a faithful extraction of published proofs and of their dependency
structure. Nothing here is evidence toward any open conjecture, and nothing in
the project paper is strengthened by this document. In particular, the payoff
under examination is explicitly **not** consumed by Corollary 2 or by any other
result of the project paper: it would only complete the formalised content of
[4] and [5]. Machine-checked-status claims made in later sections are checked
against the codebase at the time of writing and cite declaration names, not
recollections.

The extraction is scoped to:

1. Proposition 7 of [4], its construction direction, its uniqueness direction,
   its parity usage, and its relation to Theorem 5 of [4] and Theorem 9 of [5];
2. the two external inputs consumed by that proof — the Shen–Chen–Wu
   prime-power classification and the maximality lemma from the `2m` paper;
3. Proposition E at `q > 3`, the equality half of Theorem A part (2), and the
   equality cases of Corollary B at `q > 3` in [5];
4. a costed recommendation about possible future proof briefs.

Out of scope, per the brief: every `.lean` file, fingerprints, baselines and
`check.sh`; the paper; Corollary C of [5]; the solvability stratum of the
exact-upper-bound paper; Theorem 5 of [4] beyond what Proposition 7 requires;
and all formal proof.

## Document map

- §1 Proposition 7 of [4]: statement, construction direction, uniqueness
  direction, parity and scoping audit.
- §2 The two external inputs: accessibility, exact statements, consumption,
  elementary-attack checks and verdicts.
- §3 The consumption side in [5]: Proposition E at `q > 3`, Theorem A part
  (2)'s equality half and Corollary B's equality cases, re-checked line by
  line.
- §4 The machine-checked reuse inventory and the named gap list.
- §5 The consumption map, costed decomposition, evidence and recommendation.

Sections §1–§5 are filled in in the workstream commits of gt-brief-10.

## 1. Proposition 7 of [4], line by line

### 1.1 Statement, `q*`-groups, and the two coprimality typographies

**Proposition 7 [4, p. 3; restated p. 8, verbatim].** *Let `q` be a prime and
let `G` be a `q*`-group of order `n`. Then*

```
(***)   ψ(G) = ((q² − 1)q + 1)(q + 1)/(q⁵ + 1) · ψ(C_n) = f(q)ψ(C_n)
```

*if and only if `n = q²k` with `(k, q!) = 1` and
`G = (C_q × C_q) × C_k`.*

A **`q*`-group** is defined in the introduction [4, p. 2]: `q` is the least
prime divisor of the order of `G`. The function is

```
f(x) = ((x² − 1)x + 1)(x + 1)/(x⁵ + 1)
     = (x⁴ + x³ − x² + 1)/(x⁵ + 1),
```

and the introduction proves it strictly decreasing for real `x ≥ 2` by the
displayed derivative. In project notation the rational function is exactly
`hlmF` (`General/CyclicArithmetic.lean`), and `(***)` is

```
psiRatio G = hlmF ((Fintype.card G).minFac : ℚ)
```

when `q` is the least prime divisor of `Fintype.card G`.

There is a typographical discrepancy inside [4]: the abstract [p. 1] writes
`(k, q) = 1`, while Theorem 4, Theorem 5 and both occurrences of Proposition 7
[pp. 3, 8] write `(k, q!) = 1`. Under the standing `q*` hypothesis the two
forms are equivalent here: no prime `< q` can divide `k`, since such a prime
would divide `n` and contradict the minimality of `q`; the remaining condition
is precisely `q ∤ k`. The theorem body and proof use `(k, q!) = 1`, and this is
the form relevant to [5].

**Relation to Theorem 5 and Theorem 9.** Theorem 5 of [4, p. 3] is the same
classification phrased for “second maximal `q*`-groups”, where that phrase is
defined by the equality `ψ(G) = f(q)ψ(C_n)`. Thus Proposition 7 is exactly the
equality half needed for Theorem 5; Proposition 6 supplies the inequality half
of Theorem 4. In [5], Theorem 9 restates the inequality and its equality
classification in the form `n = q²k`, `(k, q!) = 1`,
`G = C_q × C_q × C_k`. It is this **body/`q!` form**, not the abstract's
shorthand `(k, q) = 1`, that the consumption step Eq.1 of [5] uses.

### 1.2 The construction direction [4, p. 8]

Assume `G = (C_q × C_q) × C_k`, `n = q²k`, `(k, q!) = 1`. The printed proof is
three lines:

```
ψ(G) = ψ(C_q × C_q)ψ(C_k)
     = ((q² − 1)q + 1)/ψ(C_q²) · ψ(C_n),
ψ(C_q²) = (q⁵ + 1)/(q + 1).
```

Expanded, the steps are:

1. `(k, q!) = 1` implies `(k, q²) = 1`, so coprime direct-product
   multiplicativity gives both `ψ(G) = ψ(C_q × C_q)ψ(C_k)` and
   `ψ(C_n) = ψ(C_q²)ψ(C_k)`.
2. Every nonidentity element of `C_q × C_q` has order `q`; hence
   `ψ(C_q × C_q) = (q² − 1)q + 1`.
3. The cyclic-prime-power formula gives
   `ψ(C_q²) = (q⁵ + 1)/(q + 1)`.
4. Cancelling the common positive factor `ψ(C_k)` gives

   ```
   ψ(G)/ψ(C_n) = ((q² − 1)q + 1)(q + 1)/(q⁵ + 1) = f(q).
   ```

Independent exact-algebra check: `((q²−1)q+1)(q+1)/(q⁵+1) −
(q⁴+q³−q²+1)/(q⁵+1)` simplifies to `0`; the numerator identity is
`((q²−1)q+1)(q+1) = q⁴+q³−q²+1`.

**Machine-checked status, checked by grep against the current codebase.**

- Coprime direct-product multiplicativity is machine-checked as
  `psi_prod_of_coprime` and in normalised form as
  `psiRatio_prod_of_coprime` in `General/EqualityTools.lean`;
  `psiRatio_of_cyclic` is also there.
- The cyclic-prime-power formula is machine-checked as `psiC_prime_pow` in
  `General/CyclicArithmetic.lean`, with rational closed form
  `psiC_prime_pow_rat_closed` in `General/HLMPrimePower.lean` (and the
  parametric-layer `psiC_prime_sq_rat`).
- The explicit external-product numeral is machine-checked only at `q = 2`:
  `psi_klein : psi (cyclicZMod 2 × cyclicZMod 2) = 7` in
  `General/HLM711Arithmetic.lean`, and `psiRatio_klein` in
  `General/HLM711Theorem1.lean`.
- The underlying variable-prime order count exists in internal-direct-product
  form as `psi_zpower_pair_eq_hlm` in `General/SemidirectIdentities.lean`;
  specialised to two independent order-`q` generators it yields the same
  numerical formula. **But there is no packaged declaration** saying
  `psi (cyclicZMod q × cyclicZMod q) = (q²−1)q+1` for arbitrary prime `q`,
  nor a packaged external-product attainment endpoint
  `psiRatio ((cyclicZMod q × cyclicZMod q) × cyclicZMod k) = hlmF q`.
  The construction direction is therefore close reuse plus a small packaging
  gap, not already an off-the-shelf theorem.

### 1.3 Uniqueness direction: opening and the averaged element [4, pp. 8–9]

Now suppose a `q*`-group `G` of order `n` satisfies `(***)`.

1. **`G` is non-cyclic.** The paper says only “Since `f(q) < 1`”. Indeed

   ```
   (q⁵ + 1) − (q⁴ + q³ − q² + 1) = q²(q − 1)²(q + 1) > 0
   ```

   for `q ≥ 2`, so `f(q) < 1`; a cyclic group would have ratio `1`.
   `[status: hlmF is defined, but no project declaration named hlmF_lt_one
   was found; trivial rational arithmetic, not yet packaged.]`

2. **Induction.** Let `p` be the maximal prime divisor of `n`. The proof is
   by strong induction on the size of `p`; the prime-power case `p = q` is
   the base case in effect, and in the `p > q` case the quotient by a normal
   Sylow `p`-subgroup has only smaller prime divisors.
   `[status: the same strong-induction-on-a-largest-prime-bound architecture
   is machine-checked for the inequality as hlm_thm9odd_aux in
   General/HLMOddDescent.lean, but it proves Thm9StatementOdd, not this
   equality classification; no equality-induction package exists.]`

3. **The cyclic-value lower bound and averaging.** Since `p > q` in the
   present branch, Lemma 2.1(4) is applied in the form

   ```
   ψ(C_n) ≥ qn²/(p + 1),
   ```

   hence

   ```
   ψ(G) = f(q)ψ(C_n)
        ≥ (q⁵ + q⁴ − q³ + q)/((q⁵ + 1)(p + 1)) · n².
   ```

   The numerator conversion is exact:
   `((q²−1)q+1)(q+1)q = (q³−q+1)(q+1)q = q⁵+q⁴−q³+q`.
   The paper then asserts the existence of `x ∈ G` with

   ```
   o(x) > (q⁵ + q⁴ − q³ + q)/((q⁵ + 1)(p + 1)) · n,
   [G : ⟨x⟩] < (q⁵ + 1)(p + 1)/(q⁵ + q⁴ − q³ + q).
   ```

   **Strictness reconstruction.** The displayed Lemma 2.1(4) is non-strict,
   and a non-strict lower bound alone does not imply strict averaging. The
   citation is explicitly to the *proof* of Lemma 2.9(2) of the
   exact-upper-bound paper, however, and that proof contains the strict step.
   Opened at rendered page 11 of arXiv:1610.03669v1, it reads

   ```
   ψ(C_n) = ∏ (p_i|P_i|² + 1)/(p_i + 1)
          > ∏ p_i/(p_i + 1) · |P_i|²
          ≥ 2/(p + 1) · n².
   ```

   Replacing the final weakening by the same telescoping at smallest prime
   `q` gives the needed strict form

   ```
   ψ(C_n) > qn²/(p + 1).
   ```

   Indeed, if the prime divisors are `q = p₁ < ⋯ < p_t = p`, then
   `p_i + 1 ≤ p_{i+1}` for `i < t`, so
   `∏ p_i/(p_i+1) ≥ (p₁/p₂)(p₂/p₃)⋯(p_{t−1}/p_t)·p_t/(p_t+1)
   = q/(p+1)`. Thus the strict averaged element is justified, but only after
   opening the cited proof; the non-strict displayed inequality in [4] would
   not suffice by itself. `[status: the project has the non-strict machine-
   checked psiC_lower in General/CyclicArithmetic.lean. No strict
   psiC_lower-style declaration was found. The existing hlm_step2_averaging
   in General/HLMOddDescent.lean proves the same index conclusion from the
   strict violation hypothesis hlmF q < psiRatio G, not from equality plus
   strict T1; no equality-facing variable averaging endpoint exists yet.

   **WS5 correction to the cost assessment.** Although the strict form is the
   paper-faithful justification, it is not logically necessary for the scoped
   formalisation. Non-strict averaging produces an element of order at least
   the mean; the reciprocal index bound is then non-strict at the displayed
   constant, but every downstream use passes through a strict arithmetic
   comparison (`< q+1` in the prime-power case and `< p` in the odd large-prime
   case). This is exactly the architecture already machine-checked at `q = 3`
   as hlm_q3_averaging_weak. Thus the genuine gap is a variable weak-averaging
   endpoint, not strict T1.]`

### 1.4 The prime-power case `p = q` [4, p. 8]

Here `n = q^r`. Since `G` is non-cyclic, `r ≥ 2`.

1. **`r = 2`.** A non-cyclic group of order `q²` is `C_q × C_q`; it satisfies
   both conclusion conditions.
   `[status: mathlib's IsPGroup.isMulCommutative_of_card_eq_prime_sq is
   already used in General/PrimeIndex.lean, so the abelianness input is
   present in machine-checked form, but no packaged project declaration says
   that a non-cyclic group of order q² is the external product C_q × C_q.
   No exact corresponding endpoint.]`

2. **`q = 2`, `n = 8`.** The paper says `Q₈` attains the maximum among
   non-cyclic groups of order `8`, and

   ```
   ψ(Q₈) = 27 < f(2)ψ(C₈) = (7/11)·43,
   ```

   so no non-cyclic group of order `8` satisfies `(***)`.
   `[status: no machine-checked Q₈ numeral or order-8 enumeration was found.
   Irrelevant after odd-q scoping.]`

3. **`r = 3` with `q > 2`, or `r ≥ 4`.** The proof invokes Theorem 4.4(1)
   and Lemma 4.2 of [4]'s reference [16], Shen–Chen–Wu. As cited there, the
   groups

   ```
   C_q × C_{q^{r−1}},
   M_{q^r} = ⟨a, b | a^{q^{r−1}} = b^q = 1, a^b = a^{q^{r−2}+1}⟩
   ```

   attain the maximal value of `ψ` among non-cyclic groups of order `q^r`,
   with common value

   ```
   (q^{2r} + q³ − q² + 1)/(q + 1).
   ```

   **UNVERIFIED at source**: the Shen–Chen–Wu paper has not been opened; the
   statement above is exactly the statement as cited inside [4], not a claim
   read from Shen–Chen–Wu itself. Accessibility and possible replacement are
   the subject of §2. `[status: no machine-checked declaration of this
   prime-power second-maximum classification or even of the numerical value
   for the two displayed candidate groups was found. The existing
   hlm_primepower_case/psiRatio_le_hlmF_of_primepow_index_eq machinery is the
   Proposition-6 upper-bound proof and does not classify the maximum among
   non-cyclic q^r groups.]`

4. **The comparison excluding all `r ≥ 3`.** It suffices to show

   ```
   (q^{2r} + q³ − q² + 1)(q⁵ + 1)
     < (q⁴ + q³ − q² + 1)(q^{2r+1} + 1).
   ```

   The paper compresses this to
   `(q⁷+q⁴)(q−1) < (q^{2r+3}+q^{2r})(q−1)`, hence to `q⁴ < q^{2r}`, true
   for `r ≥ 3`. Independent exact algebra gives the sharper factorisation

   ```
   RHS − LHS
     = −(q − 1)(q + 1)(q² − q^r)(q² + q^r)(q² − q + 1)
     = (q − 1)(q + 1)(q^r − q²)(q^r + q²)(q² − q + 1),
   ```

   positive for `r ≥ 3`. Equivalently, with

   ```
   T = f(q)ψ(C_{q^r})
     = ((q⁴+q³−q²+1)/(q⁵+1)) · ((q^{2r+1}+1)/(q+1)),
   S = (q^{2r}+q³−q²+1)/(q+1),
   ```

   exact algebra gives

   ```
   T − S = (q − 1)(q^r − q²)(q^r + q²)(q² − q + 1) /
             ((q + 1)²(q⁴ − q³ + q² − q + 1)) > 0.
   ```

   `[status: no existing declaration proves this exact prime-power equality-
   exclusion comparison; it is elementary rational arithmetic. The nearby
   Proposition-6 Step-3 comparison hlm_step3_comparison is a different
   inequality and does not carry this one.]`

Thus, among prime powers, only `n = q²` and `G = C_q × C_q` can satisfy the
equality.

### 1.5 Case A in the large-prime case: `p` divides the index [4, p. 9]

Assume now `p > q` and `p ∣ [G : ⟨x⟩]`. Write `[G : ⟨x⟩] = pl`. The printed
chain is

```
pl < ((q⁵ + 1)/(q⁵ + q⁴ − q³ + q))(p + 1) < p + 1,
```

so `l = 1` and `[G : ⟨x⟩] = p`. Substituting this in the original index
bound and cross-multiplying positive denominators gives

```
p(q⁴ − q³ + q − 1) < q⁵ + 1,
p < (q⁵ + 1)/(q⁴ − q³ + q − 1).
```

The paper then uses

```
q⁵ + 1 < (q⁴ − q³ + q − 1)(q + 2)
```

to obtain `p < q + 2`; since `p > q` and both are primes, `p = q + 1`, hence
necessarily `q = 2`, `p = 3`. Independent exact algebra:

```
(q⁴ − q³ + q − 1)(q + 2) − (q⁵ + 1)
  = q⁴ − 2q³ + q² + q − 3
  = (q + 1)(q³ − 3q² + 4q − 3),
```

and the cubic shifted at `q = u + 2` is `u³ + 3u² + 4u + 1`, so the
difference is positive for every `q ≥ 2` (value `3` at `q = 2`). The printed
algebra therefore closes.

**Odd-`q` scoping.** Case A is impossible for odd `q` already from this
printed conclusion, because `p = q + 1` would be an even prime `> 2`. In fact
the stronger Proposition-6 index arithmetic makes it vacuous one step earlier:
odd primes `q < p` satisfy `p ≥ q + 2`, and the verified Step-4 comparison
gives `[G : ⟨x⟩] < p`; a positive integer divisible by `p` cannot be `< p`.
The corresponding ingredients are already machine-checked as
`hlm_odd_primes_gap`, `hlm_step4_comparison` and `hlm_step4_index_lt` in
`General/HLMOddDescent.lean` / `General/HLMArithmetic.lean`. Consequently,
**none of the even `2^a3^b` analysis in Case A is needed for the odd-`q`
consumption**.

At statement level, the remaining printed Case-A branch is as follows. At
`q = 2`, `p = 3`, `[G : ⟨x⟩] = 3`, the order is `n = 2^a3^b` with `a,b ≥ 1`;
`⟨x⟩` contains a cyclic Sylow `2`-subgroup `Q`, while the Sylow
`3`-subgroup `P` is normal, so `G = P ⋊ Q`. If an element `y` of index `2`
exists, either a second outside element of index `2` forces centrality of `P`
and cyclicity of `G`, or all outside elements have order at most `n/3` and

```
ψ(G) ≤ ψ(C_{n/2}) + (n/2)(n/3),
```

which the proof of Theorem 1 of the exact-upper-bound paper sharpens to
`ψ(G) < (7/11)ψ(C_n)`. If no index-`2` element exists, all elements have
order at most `n/3`, and

```
ψ(G) ≤ ψ(C_{n/3}) + 2(n/3)²
     = ψ(C_{2^a})ψ(C_{3^{b−1}}) + 2(n/3)²,
```

again below `(7/11)ψ(C_n)` by the same proof. Thus Case A is impossible.
`[status: hlm711_theorem1 is machine-checked and gives psiRatio H ≤ 7/11
for every non-cyclic finite H. By itself that non-strict theorem does not
exclude equality in these configurations, since equality is attained by
other groups. The exact coset arithmetic exists as coset_bound_le_index2 and
coset_bound_le_index3 in General/HLM711Theorem1.lean, but those exported
certificates are non-strict ≤ forms; the strict equality-excluding strength
visible in the source chain is not separately packaged. This is moot for
odd q.]`

### 1.6 Case B: `p` does not divide the index [4, pp. 9–11]

#### 1.6.1 A normal cyclic Sylow `p`-subgroup

If `p ∤ [G : ⟨x⟩]`, then `⟨x⟩` contains a Sylow `p`-subgroup `P`, necessarily
cyclic because `⟨x⟩` is cyclic, and `⟨x⟩ ≤ N_G(P)`. Writing the number of
Sylow `p`-subgroups as `1 + hp`,

```
[G : ⟨x⟩] = [G : N_G(P)][N_G(P) : ⟨x⟩]
          = (1 + hp)[N_G(P) : ⟨x⟩]
          < (q⁵ + 1)(p + 1)/(q⁵ + q⁴ − q³ + q) < p + 1.
```

Since the positive factor `1 + hp` is congruent to `1 mod p` and the whole
integer is `< p + 1`, `h = 0`; hence `P` is a normal cyclic Sylow
`p`-subgroup. For odd `q` the stronger bound `[G : ⟨x⟩] < p` makes the same
conclusion immediate.

`[status: machine-checked components exist exactly. exists_cyclic_sylow_le_zpowers
in General/SylowSmallIndex.lean extracts a cyclic Sylow subgroup inside
zpowers x; sylow_normal_of_index_lt_prime in General/HLM711Structural.lean is
the parity-free normaliser-index argument at the tight < p bound. No further
external input enters this step.]`

#### 1.6.2 Descent to `G/P`

Lemma 2.1(5) gives

```
ψ(G) ≤ ψ(P)ψ(G/P),
```

with equality iff `P` is central. Since `P` is cyclic and coprime to the
quotient order, `ψ(C_n) = ψ(P)ψ(C_|G/P|)`. Therefore equality `(***)` yields

```
f(q)ψ(P)ψ(C_|G/P|) = ψ(G) ≤ ψ(P)ψ(G/P),
```

and cancellation of the positive cyclic factor gives

```
ψ(G/P) ≥ f(q)ψ(C_|G/P|).
```

`[status: psi_sylow_factor_bound in General/CyclicMaximality.lean is exactly
AAI Corollary B in quotient form, including the equality-iff-central clause;
psiC_mul_coprime and the cyclic-prime-power formulae carry the cyclic
factorisation. hlm_quotient_inherits in General/HLMOddDescent.lean is the
strict inequality analogue used in Proposition 6. No packaged equality-
cancellation declaration for this exact situation was found.]`

#### 1.6.3 If `G/P` is non-cyclic: the successful branch

If `G/P` is non-cyclic, it is still a `q*`-group, so Proposition 6 gives the
opposite inequality. Hence equality holds exactly:

```
ψ(G/P) = f(q)ψ(C_|G/P|).
```

Back-substitution gives `ψ(G) = ψ(P)ψ(G/P)`, so the equality clause of Lemma
2.1(5) makes `P` central. Then `G = P × K` for a complement `K ≅ G/P`. Since
`K` satisfies the same equality and its maximal prime divisor is strictly
below `p`, the induction hypothesis gives

```
K = (C_q × C_q) × C_s,   (s, q!) = 1.
```

Therefore

```
G = (C_q × C_q) × C_{s|P|},   (s|P|, q!) = 1,
```

using cyclicity of the coprime product `C_s × P`. This is the required
extremal form.

`[status: the equality-iff-central input and direct-product recognition are
machine-checked as psi_sylow_factor_bound and
mulEquivProdOfCentralisingComplement; complement existence is the
Schur–Zassenhaus machinery already used in the development, in particular
exists_complement_cyclic_of_quotient_cyclic. The package “equality descends to
the quotient, induction classifies K, and the cyclic coprime tail reassembles”
does not exist as a declaration. Nor does a project-level encoding of the
final q!-coprime extremal form. This is structural glue, not an external
mathematical input.]`

#### 1.6.4 If `G/P` is cyclic: the metacyclic obstruction

Now suppose `G/P` is cyclic. Schur–Zassenhaus gives

```
G = P ⋊ F,
```

with `P` a cyclic `p`-group, `F` cyclic of coprime order, and
`ψ(C_n) = ψ(P)ψ(F)`. Since `q` is the least prime divisor of `n`, every group
of order `n` is a `q*`-group; Proposition 6 bounds every non-cyclic group of
that order by `f(q)ψ(C_n)`, while the cyclic group is the unique maximum by
AAI. As `G` attains `f(q)ψ(C_n)`, `ψ(G)` is the second largest value among
groups of order `n`.

Then Lemma 2.1(7) applies: `C_F(P)` is maximal in `F`, hence the cyclic-group
subgroup lattice gives `[F : C_F(P)]` prime.

**Source status of Lemma 2.1(7).** This input has now been opened in the `2m`
paper itself. Lemma 2.7 there [PDF pp. 7–8] states exactly: if
`G = P ⋊ H`, `P` a cyclic Sylow `p`-subgroup and `H` a cyclic `p`-complement,
and `ψ(G)` has the second largest value for groups of order `|G|`, then
`C_H(P)` is maximal in `H`. The statement matches [4]'s citation. Its proof
uses the preceding Lemma 2.6 comparison of element-order sums for two cyclic
coprime actions; see §2 for the full extraction. `[status: no corresponding
machine-checked declaration was found. In particular, there is no formalised
“second largest value among groups of order n” predicate.]`

Put `Z = C_F(P)`. If the prime index `[F : Z]` is **not** `q`, then `q` does
not divide `[F : Z]`; hence the Sylow `q`-subgroup of the cyclic complement
`F` is contained in `Z`. It is also a Sylow `q`-subgroup `Q` of `G`, because
`F` is a `p`-complement. Since `Q ≤ Z`, it centralises `P`; since `F` is
cyclic, it centralises `F`; therefore `Q` is central in `G`. It follows that
`G = Q × K` with `|K| = k`, `q ∤ k`, and `K` non-cyclic. Coprime
multiplicativity and cyclicity of `Q` give

```
ψ(G) = ψ(Q)ψ(K),
ψ(C_n) = ψ(Q)ψ(C_k),
```

so cancellation yields `ψ(K) = f(q)ψ(C_k)`. But if `s` is the least prime
divisor of `k`, then `s > q`, and Proposition 6 gives
`ψ(K) ≤ f(s)ψ(C_k)`. Strict decrease of `f` gives `f(s) < f(q)`, a
contradiction. Therefore

```
[F : Z] = q.
```

Then `Z × P` is a cyclic subgroup of `G` of index `q`, so there is `y ∈ G`
with `[G : ⟨y⟩] = q` and `P ≤ ⟨y⟩`.

`[status: several ingredients exist, but the chain is not packaged.
thm9Statement_proved (and in odd scope thm9StatementOdd_proved) supplies the
Proposition-6 upper bound; psi_prod_of_coprime/psiRatio_prod_of_coprime
supply multiplicativity; direct-product recognition exists through
mulEquivProdOfCentralisingComplement and mathlib's cyclic-product criteria.
No machine-checked declaration was found for: maximality of C_F(P); extraction
of a central Sylow q-subgroup from the index comparison; the central-Sylow
split G = Q × K; or strict decrease hlmF s < hlmF q for q < s. The existing
hlmF_le_of_le is only non-strict, and non-strictness is insufficient here.]`

#### 1.6.5 The odd-`q` endgame in the cyclic quotient branch

It remains to exclude `[F : Z] = q` when `q ≥ 3` (the `q = 2` branches are
postponed to §1.7). Lemma 2.1(6) gives the strict semidirect estimate

```
ψ(G) < ψ(P)ψ(F)(ψ(Z)/ψ(F) + |P|/ψ(P))
     = (ψ(Z)/ψ(F) + |P|/ψ(P))ψ(C_n).
```

The two ratio estimates are:

```
|P|/ψ(P) = |P|(p + 1)/(p|P|² + 1)
          < (p + 1)/(p|P|)
          ≤ (p + 1)/p² = 1/p + 1/p²
          ≤ (q + 3)/(q + 2)²,
```

using `p ≥ q + 2`, and

```
ψ(Z)/ψ(F) ≤ 1/(q² − q + 1),
```

the cyclic-divisor drop, here with `[F : Z] = q`. Hence

```
ψ(G) < (1/(q² − q + 1) + (q + 3)/(q + 2)²)ψ(C_n).
```

The final comparison is the same as in Proposition 6:

```
1/(q² − q + 1) + (q + 3)/(q + 2)² < f(q),   q ≥ 3.
```

The paper's chain multiplies by `q³ + 1 = (q² − q + 1)(q + 1)`, uses

```
q + 1 + (q + 3)(q³ + 1)/(q + 2)²
  < q + 1 + (q + 3)(q + 1)(q² − q + 1)/(q² + 4q + 3)
  = q² + 2,
```

then `q² + 2 < (q³−q+1)(q⁴+q³)/(q⁵+1)` because this unrolls to
`3q⁵+q²+2 < q⁶+q³`, and finally
`(q+1)(q³+1) = q⁴+q³+q+1 > q⁴+q³`. Independent exact algebra gives

```
f(q) − (1/(q²−q+1) + (q+3)/(q+2)²)
  = (q⁶ − 9q⁴ + 13q³ − 7q² + q − 3) /
    ((q+2)²(q²−q+1)(q⁴−q³+q²−q+1))
```

after cancelling a positive common factor `q+1`; the sextic shifted at
`q = t+3` is
`t⁶+18t⁵+126t⁴+445t³+839t²+796t+288`, so the difference is positive for
`q ≥ 3`. At `q = 3` it is `288/10675`. Thus the cyclic-quotient branch
contradicts equality.

`[status: this is the best-developed part of the codebase.
hlm_strict_ratio_prime_power_complement in General/HLMOddDescent.lean is the
strict semidirect ratio estimate in almost exactly this form;
hlm_step9_ratio is the |P|/ψ(P) bound; hlm_step10_ratio is the cyclic-divisor
drop; hlm_step11_comparison in General/HLMArithmetic.lean is exactly the final
comparison. hlm_semidirect_case_false already assembles them, but in the
Proposition-6 contradiction architecture hlmF q < psiRatio G rather than as a
standalone exclusion of equality. The equality-facing packaging remains
missing.]`

### 1.7 The `q = 2` and even cases at statement level

The odd-`q` proof never enters Case A and never uses the `q = 2` endgame. For
completeness, the even branches printed in [4] are:

1. **Prime-power order 8.** `Q₈` has `ψ(Q₈)=27`, the maximum among
   non-cyclic groups of order `8`, and `27 < (7/11)·43`; no order-`8` group
   attains the equality.
2. **Case A.** As extracted in §1.5, the index algebra forces `q = 2`,
   `p = 3`, `[G : ⟨x⟩] = 3`, `n = 2^a3^b`; the two coset-count alternatives
   are strict below `7/11` by the proof of Theorem 1 of the exact-upper-bound
   paper.
3. **Case B, index `2`.** After `[F : C_F(P)] = q = 2`, if there is a second
   outside cyclic subgroup of index `2`, centrality forces `G` cyclic;
   otherwise outside elements have order at most `n/3` and
   `ψ(G) ≤ ψ(C_{n/2}) + (n/2)(n/3)`. For `p = 3` this is again the
   `2^a3^b` strict comparison.
4. **Case B, `q = 2`, `p ≥ 5`.** Here `p ≥ q + 3`, so
   `|P|/ψ(P) < 1/p + 1/p² ≤ 6/25` and `ψ(Z)/ψ(F) ≤ 1/3`; hence

   ```
   ψ(G) < (1/3 + 6/25)ψ(C_n) = (43/75)ψ(C_n) < (7/11)ψ(C_n).
   ```

   The final numeral is exact: `43/75 − 7/11 = −52/825`.

The machine-checked `7/11` development changes the status of these branches
but does not by itself discharge the equality classification:

- `hlm711_theorem1` proves `psiRatio H ≤ 7/11` for every non-cyclic finite
  group;
- `hlm711_proposition2` proves attainment for the Klein-times-coprime-tail
  family, and `psiRatio_klein` gives the numeral at the Klein group;
- `coset_bound_le_index2` and `coset_bound_le_index3` machine-check the two
  master coset-count comparisons, but exported as non-strict `≤` certificates;
- no machine-checked `Q₈`/order-`8` enumeration, and no standalone strict
  equality-exclusion forms of those coset comparisons, were found.

Thus even with gt-brief-07, the even equality classification is not already
present. It is, however, entirely unnecessary for the consumption in [5]:
Eq.1 applies Proposition 7 to a group `M` of **odd** order whose least prime
is at least `7`, so the odd-`q` case suffices. This answers the scoping part
of the first brief question at the Proposition-7 level; §3 rechecks it at the
exact consumption step.

### 1.8 Parity and scoping audit

| use of parity/oddness | where it occurs | needed after odd-`q` scoping? |
|---|---|---|
| `q ≥ 3` because `q` is odd | the final comparison `1/(q²−q+1)+(q+3)/(q+2)² < f(q)`, false at `q=2` | yes — this is the actual scoped case |
| odd primes `q < p` differ by at least `2`, so `p ≥ q+2` | sharpens the averaged index to `< p`; Step-9 uses `p ≥ q+2` | yes, but already machine-checked as `hlm_odd_primes_gap` |
| Case A algebra forces `p = q+1`, hence `q=2,p=3` | makes Case A impossible for odd `q` | no — and the sharper `<p` index makes it vacuous even earlier |
| `Q₈`/order-`8` computation | prime-power case at `q=2,r=3` | no |
| `2^a3^b` coset counts | Case A and Case B at `q=2,p=3` | no |
| `43/75 < 7/11` | Case B at `q=2,p≥5` | no |
| tight Sylow normality | `[G:⟨x⟩] < p` or the paper's `<p+1` Sylow congruence | no parity input needed; the machine-checked tight version is parity-free |
| strict final comparison | the cyclic-quotient obstruction | yes; this is exactly why the proof separates `q≥3` |

Hence the honest formalisation scope for the consumption is: **prime `q ≥ 3`
(or in the consumption `q ≥ 7`), order odd, Case A vacuous, no order-`8`
computation, no `2^a3^b` coset machinery, no `43/75` branch**. What remains
external-heavy is the prime-power Shen–Chen–Wu input and the `2m` maximality
lemma; parity itself is not the main obstruction.

### 1.9 Step-by-step machine-status matrix for the odd-`q` proof

| Proposition 7 step | exact machine-checked carrier found | status |
|---|---|---|
| construction coprime splitting | `psi_prod_of_coprime`, `psiRatio_prod_of_coprime`, `psiRatio_of_cyclic` | machine-checked |
| `ψ(C_{q²})` formula | `psiC_prime_pow`, `psiC_prime_pow_rat_closed` | machine-checked |
| `ψ(C_q×C_q)=(q²−1)q+1` at variable `q` | close internal form `psi_zpower_pair_eq_hlm`; only `q=2` external numeral `psi_klein` | partial; no packaged declaration |
| `f(q)<1` | none named | elementary gap |
| strict T1 paper justification | only non-strict `psiC_lower`; strict source proof opened | paper-faithful gap, but unnecessary for the scoped formal target |
| equality averaging | `hlm_step2_averaging` is the strict-violation version; no variable weak equality version | small adaptation gap |
| strong induction on largest prime | inequality spine `hlm_thm9odd_aux` | architecture present, equality version missing |
| order-`q²` classification | mathlib abelianness input used in `PrimeIndex.lean` | partial; no endpoint |
| Shen–Chen–Wu prime-power maximum | none | external input, source UNVERIFIED |
| prime-power polynomial exclusion | none exact | elementary certificate gap |
| Case A vacuity at odd `q` | `hlm_odd_primes_gap`, `hlm_step4_comparison`, `hlm_step4_index_lt` | machine-checked |
| cyclic Sylow in `⟨x⟩` | `exists_cyclic_sylow_le_zpowers` | machine-checked |
| normal Sylow at tight index | `sylow_normal_of_index_lt_prime` | machine-checked |
| AAI factor bound with equality iff central | `psi_sylow_factor_bound`, complement form `psi_le_mul_complement_and_eq_iff_centralizer` | machine-checked |
| equality cancellation/descent | strict inequality analogue `hlm_quotient_inherits` | partial; no equality package |
| cyclic quotient complement | `exists_complement_cyclic_of_quotient_cyclic` | machine-checked |
| second-largest-value predicate/application of Lemma 2.1(7) | none | external/not machine-checked |
| central-`q` split when `[F:Z]≠q` | product recognition pieces only | structural gap |
| strict monotonicity `f(s)<f(q)` | only non-strict `hlmF_le_of_le` | arithmetic gap |
| strict semidirect ratio | `hlm_strict_ratio_prime_power_complement` | machine-checked |
| `|P|/ψ(P)` bound | `hlm_step9_ratio` | machine-checked |
| `ψ(Z)/ψ(F)` bound | `hlm_step10_ratio` | machine-checked |
| final comparison | `hlm_step11_comparison` | machine-checked |
| equality-facing endgame assembly | contradiction-only `hlm_semidirect_case_false` | partial; repackaging gap |

No machine-checked-status claim in this matrix is based on recollection: the
named declarations were grepped in the current tree while writing this
section.

## 2. The two external inputs: accessibility, exact context, and scoped necessity

### 2.0 Headline verdicts

| input | source status | exact-statement status | necessity at odd `q` | verdict |
|---|---|---|---|---|
| Shen–Chen–Wu [4, ref. 16], Theorem 4.4(1) and Lemma 4.2 | publisher/metadata found; no full text opened | **UNVERIFIED at source** | **not necessary** for the equality exclusion | bypass by strictening the already machine-checked prime-power coset count; do not conditionalise on the unopened paper |
| Herzog–Longobardi–Maj `2m` paper [4, ref. 14], Lemma 2.7 (with Lemma 2.6) | opened locally from the UniSA IRIS bitstream; rendered PDF pp. 6–8 checked | **VERIFIED at source** | **not necessary** for the odd-`q` cyclic-quotient obstruction | extractable and formalisable at moderate structural cost if a paper-faithful proof were required, but bypass it in the scoped proof |

The two bypasses are different in nature. The Shen–Chen–Wu bypass uses the
large-order element already produced by the equality averaging argument and a
strict version of an arithmetic comparison already present in the project. The
`2m` bypass is even more direct: in the odd-`q` cyclic-quotient branch, the
centralizer is proper whenever the group is non-cyclic, and the existing
strict semidirect endgame depends only on properness, not on maximality.

### 2.1 Shen–Chen–Wu: citation-resolution log

The citation inside [4] is:

> R. Shen, G. Chen, C. Wu, *On groups with the second largest value of the
> sum of element orders*, Communications in Algebra 43(6) (2015), 2618–2631,
> DOI `10.1080/00927872.2014.900686`.

The accessibility search in this brief found:

- DOI/Crossref metadata and the correct bibliographic record, including a
  Taylor & Francis PDF URL; automated access to the publisher PDF returned
  `403 Forbidden`.
- OpenAlex: `open_access.is_oa = false`, `oa_status = closed`,
  `any_repository_has_fulltext = false`.
- Semantic Scholar API: `isOpenAccess = false`,
  `openAccessPdf.status = CLOSED`, empty PDF URL.
- arXiv API title search: zero entries.
- IngentaConnect has an indexed bibliographic/abstract record, but automated
  access returned `403 Forbidden`.
- An Academia.edu entry exists and is indexed as a 15-page PDF, but the page
  is behind a Cloudflare/sign-in flow; it was not opened.
- Gang Chen's CCNU author page and the CCNU 2015 publication list list the
  paper but expose no full text.
- General web/filetype searches found no arXiv or institutional-repository
  PDF.

Therefore the exact statements of Shen–Chen–Wu Theorem 4.4(1) and Lemma 4.2
remain **UNVERIFIED**. The only statement used in §1 is the claim as cited by
[4]: for `r = 3` and odd `q`, or `r ≥ 4`, the groups `C_q × C_{q^{r−1}}` and
the displayed metacyclic group `M` attain the maximum of `ψ` among non-cyclic
groups of order `q^r`, with common value
`(q^{2r}+q³−q²+1)/(q+1)`. That is sufficient to understand the paper's route,
but it is not an opened-source verification of Shen–Chen–Wu itself.

### 2.2 Shen–Chen–Wu is bypassed in the odd-`q` equality proof

The equality proof does not need the true second maximum among non-cyclic
`q^r` groups. It only needs the strict inequality

```
psiRatio G < hlmF q
```

for every non-cyclic `q`-group `G` of order `q^r` with `r ≥ 3` **that arises
in the equality proof**. In fact the averaged element gives exactly the
structure needed.

Let `G` be a non-cyclic `q`-group of order `q^r`, `r ≥ 2`, and suppose it
satisfied equality `(***)`. The equality-facing weak opening of §1.3 gives an
element `x` whose index is at most the displayed constant

```
[G : ⟨x⟩] ≤ (q⁵ + 1)(q + 1)/(q⁵ + q⁴ − q³ + q)
           = (q⁵ + 1)/(q(q³ − q +1)).
```

Since

```
(q + 1) · q(q³ − q + 1) − (q⁵ + 1)
  = q⁴ − q³ + q − 1 > 0,
```

that constant is `< q + 1`, hence so is the index. The index of a subgroup of a `q`-group is a power of
`q`; it is not `1` because `G` is non-cyclic. Hence

```
[G : ⟨x⟩] = q.
```

This is exactly the input to the already machine-checked prime-power coset
count `psi_primepow_le_of_index_eq`:

```
psi G ≤ psiC (q^(r−1)) + (q^r − q^(r−1)) · q^(r−1).
```

The project then has the non-strict comparison assembled as
`psiRatio_le_hlmF_of_primepow_index_eq`. Its key arithmetic identity is
already visible in `hlm_step3_comparison`: writing

```
B_r = (q²+q−1)/(q²(q+1)) · q^(2r) + 1/(q+1),
T_r = hlmF q · psiC(q^r),
```

exact algebra gives

```
T_r − B_r
  = (q^(2r) − q⁴)(q − 1)² / (q²(q⁵+1))
  = (q−1)²(q^r−q²)(q^r+q²) /
      (q²(q+1)(q⁴−q³+q²−q+1)).
```

For `r ≥ 3` this is strictly positive. Consequently the existing proof is not
merely a non-strict endpoint in the equality case: strictening the exported
arithmetic certificate yields

```
psiRatio G < hlmF q     (r ≥ 3),
```

contradicting `(***)`. At `r = 2` the same comparison is sharp rather than
strict, and the separate elementary classification of non-cyclic groups of
order `q²` as `C_q × C_q` gives the extremal case.

Thus the odd-`q` prime-power case requires only:

1. strictness of the already present Step-3 comparison when `r ≥ 3`;
2. the equality-facing averaging input from §1.3;
3. an order-`q²` classification endpoint.

It does **not** require Shen–Chen–Wu. This is also evidence about cost:
importing the cited prime-power classification would mean formalising a sharp
second-maximum theorem for non-cyclic prime-power groups, including the two
extremal presentations — a large and unnecessary input for a proof that only
needs a one-sided strict exclusion. The bypass is the honest scoped route.

`[machine status checked by grep: psi_primepow_le_of_index_eq,
hlm_primepower_count_eq, hlm_step3_comparison,
hlm_primepower_psiC_eq, psiRatio_le_hlmF_of_primepow_index_eq, and
hlm_primepower_case all exist in General/HLMPrimePower.lean /
General/HLMArithmetic.lean. The missing piece is only the strict/exported
equality-facing repackaging.]`

### 2.3 The `2m` paper: provenance and source status

[4]'s reference [14] is:

> M. Herzog, P. Longobardi, M. Maj, *Sums of element orders in groups of
> order `2m` with `m` odd*, Communications in Algebra 47(5) (2019),
> 2035–2048, DOI `10.1080/00927872.2018.1527924`.

A manuscript PDF was located through the University of Salerno IRIS record
`https://www.iris.unisa.it/handle/11386/4734155`. Automated retrieval of the
IRIS pages/bitstream generally returns `403 Forbidden`, but the bitstream was
opened through the browser during this brief and a local copy was saved as

```
tmp/hlm-2m-commalg-2019.pdf
```

with 16 PDF pages, 332,244 bytes, SHA-256

```
37c4539630cdddace4cc7df21db853ca233ca77146ffe32d8556e67e758f5cd2.
```

The first page identifies the paper as published in Communications in Algebra
with the DOI above. The relevant text was checked against rendered PDF pages
6–8, not only text extraction. (The local filename is therefore slightly
misleading: this is the correct `2m` paper, not the exact-upper-bound paper.)

### 2.4 Exact `2m` input: Lemmas 2.2, 2.6 and 2.7

**Lemma 2.2 [PDF p. 6, verbatim statement].** Let `G` be finite with
`G = P ⋊ F`, where `P` is a cyclic `p`-group, `|F| > 1`, and
`(p, |F|) = 1`. Then:

1. each element of `F` acts on `P` either trivially or fixed-point-freely;
2. if `u ∈ P` and `x ∈ C_F(P)`, then `|ux| = |u||x|`;
3. if `u ∈ P` and `x ∈ F \ C_F(P)`, then `|ux| = |x|`;
4. for `Z = C_F(P)`,

   ```
   ψ(G) = ψ(P)ψ(Z) + |P|ψ(F \ Z)
        < ψ(P)ψ(Z) + |P|ψ(F).
   ```

This is the same decomposition already used as Lemma 2.1(6) in [4]. The
project has the individual coset/order facts and the assembled identity in
machine-checked form: `conj_action_fixedPointFree_of_not_mem_centralizerIn`,
`sum_orderOf_coset_eq_psi_mul_of_mem_centralizerIn`,
`sum_orderOf_coset_eq_card_mul_of_fixedPointFree`, and most importantly
`psi_eq_of_prime_power_complement` in `General/CoprimeActions.lean`.

**Lemma 2.6 [PDF p. 7, verbatim statement].** *Suppose that `P` is a
non-trivial finite cyclic `p`-group, where `p` is a prime, and suppose that
`H` and `K` are cyclic groups acting on `P` via automorphisms. Assume also
that `|H| = |K|` is prime to `p` and
`|C_H(P)| = s|C_K(P)|` for some integer `s > 1`. Then*

```
ψ(P ⋊ K) < ψ(P ⋊ H).
```

The proof writes `G = P ⋊ H` and `G₁ = P ⋊ K`. Since both `H` and `K` are
cyclic of the same order, it chooses `X < C_H(P)` with
`|X| = |C_K(P)|`, applies Lemma 2.2(4), separates the centralizing sum over
`X` from the rest of `C_H(P)`, and replaces `ψ(P)` by the smaller `|P|` on
the nonempty complement `C_H(P) \ X`. The resulting expression is exactly the
Lemma-2.2(4) expression for `G₁`, using

```
∑_{x∈X} |x| = ∑_{x∈C_K(P)} |x|,
∑_{x∈H\X} |x| = ∑_{x∈K\C_K(P)} |x|.
```

Those equalities hold because cyclic groups of the same order have
order-isomorphic subgroup lattices; equivalently, subgroup and complementary
order sums depend only on the subgroup order. The strict step uses
`|P| < ψ(P)`, true because `P` is nontrivial. In fact the comparison can be
repackaged algebraically as

```
ψ(P⋊H) − ψ(P⋊K)
  = (ψ(P) − |P|)(ψ(C_H(P)) − ψ(C_K(P))) > 0,
```

once the outside-centralizer sums are written as complements of the subgroup
order sums; the paper's choice of `X` is one way to make that comparison
concrete.

**Lemma 2.7 [PDF pp. 7–8, verbatim statement].** *Let `G` be a finite group
and suppose that `G = P ⋊ H`, where `P` is a cyclic Sylow `p`-subgroup of
`G` and `H` is a cyclic `p`-complement. If `ψ(G)` has the second largest
value for groups of order `|G|`, then `C_H(P)` is a maximal subgroup of
`H`.*

The printed proof is:

1. Suppose not; choose a maximal subgroup `M < H` with
   `C_H(P) < M`.
2. Since `H` is cyclic, `[H:M] = q` is prime, and `q` divides
   `[H:C_H(P)]`; hence `q` divides `|Aut(P)|`.
3. Choose `σ ∈ Aut(P)` of order `q`.
4. Write `|H| = r`, `P = ⟨a⟩`, and define

   ```
   S = ⟨a, g | g^r = 1, a^g = a^σ⟩ = P ⋊ ⟨g⟩.
   ```

5. Then

   ```
   |C_{⟨g⟩}(P)| = r/q = |M| = [M:C_H(P)]·|C_H(P)|.
   ```

6. Lemma 2.6 gives `ψ(S) > ψ(G)`, contradicting the second-largest property
   (the printed text abbreviates this as “contradicting the maximality of
   ψ(G)”).

The last inference needs one sentence of unpacking. The new group `S` has the
same order `|P||H|` as `G`; it is non-cyclic because the action of `g` on
`P` is nontrivial. Since the cyclic group of that order is the unique first
maximum by AAI and `ψ(S) > ψ(G)`, `G` cannot have the second largest value.
With that expansion the proof closes as printed.

### 2.5 Conditional-import cost of Lemmas 2.6 and 2.7

A paper-faithful import would be feasible but is not small glue:

- **Reused directly.** The exact coset decomposition behind Lemma 2.2(4) is
  already machine-checked as `psi_eq_of_prime_power_complement`; the cyclic
  prime-power formula and coprime multiplicativity are also present.
- **Lemma 2.6 comparison.** Once outside sums are rewritten as complements
  of subgroup sums, the comparison reduces to positivity of
  `(ψ(P)−|P|)(ψ(Z_H)−ψ(Z_K))`. The needed monotonicity of `psi` under proper
  subgroups exists as `psi_lt_of_subgroup_ne_top`, and cyclic sums depend only
  on cardinality through `psi_of_cyclic`/`psiC`. This part is moderate.
- **Lemma 2.7 construction.** The proof requires a new external semidirect
  product of the same order, constructed from an order-`q` automorphism of a
  cyclic `p`-group. Cauchy's theorem is available in the project imports, and
  the project has some `cyclicZMod`/`MulAut` action machinery, but there is
  no packaged construction of a homomorphic action of `C_r` factoring through
  a prescribed automorphism, nor a packaged equality of its centralizer order
  with `r/q`, nor a second-largest-value predicate.
- **Logical interface.** One must formalise “second largest among groups of a
  fixed order” sufficiently to derive the contradiction from the AAI cyclic
  maximum and the newly constructed non-cyclic group.

Thus conditional import is a medium structural formalisation, not merely an
arithmetical certificate. More importantly, the scoped proof below does not
need it at all.

### 2.6 Lemma 2.7 is bypassed in the odd-`q` equality proof

In the paper's route, Lemma 2.7 is used only inside the cyclic-quotient branch
of Case B to prove `C_F(P)` maximal, thence to reduce to an index-`q` cyclic
subgroup and separate `q = 2` arguments. At odd `q` this detour is unnecessary.

Suppose, in the notation of §1.6.4, that

```
G = P ⋊ F,
```

where `P` is a normal cyclic Sylow `p`-subgroup, `F` is a cyclic coprime
complement, `q ≥ 3` is the least prime divisor of `|G|`, and `G` satisfies
`(***)`. Put `Z = C_F(P)`.

- If `Z = F`, the action is trivial, so `G = P × F`. Since `P` and `F` are
  cyclic of coprime orders, `G` is cyclic. But equality `(***)` already
  forces `G` non-cyclic because `f(q) < 1`. Hence `Z` is proper.
- If `Z ≠ F`, the strict semidirect estimate applies directly:

  ```
  psiRatio G < psiC|Z|/psiC|F| + |P|/psiC|P|.
  ```

  No maximality of `Z` is needed. Since `Z` is merely proper and every prime
  divisor of `|F|` is at least `q`, the existing cyclic-divisor drop gives

  ```
  psiC|Z|/psiC|F| ≤ 1/(q² − q + 1).
  ```

  The standard prime-power ratio estimate gives

  ```
  |P|/psiC|P| ≤ (q + 3)/(q + 2)²
  ```

  because odd primes `q < p` satisfy `p ≥ q + 2`. Therefore

  ```
  psiRatio G < 1/(q² − q + 1) + (q + 3)/(q + 2)² < hlmF q,
  ```

  contradicting equality `(***)` immediately.

This is exactly the mathematical content of the already machine-checked
Proposition-6 endgame: `hlm_semidirect_case_false` first makes the same
centralizing/proper dichotomy (using `hlm_isCyclic_of_centralizing_complement`)
and then combines `hlm_strict_ratio_prime_power_complement`,
`hlm_step9_ratio`, `hlm_step10_ratio` and `hlm_step11_comparison`. Its exported
formulation assumes the strict violation `hlmF q < psiRatio G` because it was
written for the inequality proof, but the underlying chain itself concludes
`psiRatio G < hlmF q`. Hence equality is contradicted just as directly; the
only missing code is an equality-facing repackaging of that existing argument.

Consequently the odd-`q` proof does not need:

- Lemma 2.7's maximality conclusion;
- Lemma 2.6's comparison of two actions;
- a second-largest-value predicate;
- the construction of a competing semidirect group;
- the central-Sylow-`q` split used when `[F:Z] ≠ q`;
- strict monotonicity `f(s) < f(q)` for that split;
- any of the even-`q` index-`2` coset arguments.

The correct cost comparison is therefore not “formalise Lemma 2.7 versus
leave a conditional input”. It is **repackage an already machine-checked
endgame versus perform a medium-sized external-semidirect construction**. The
first is clearly the honest scoped route.

### 2.7 External-input conclusions for the consumption

For the odd-`q` consumption in [5], both nominally external inputs disappear:

1. **Shen–Chen–Wu**: unopened and exact statements unverified, but not needed;
   the equality-facing prime-power obstruction is already one strict arithmetic
   repackaging away from machine-checked material.
2. **`2m` Lemma 2.7**: opened and verified, including its Lemma 2.6 proof
   context, but not needed; properness of the centralizer suffices at `q ≥ 3`.

This does not mean the printed proof of Proposition 7 is circular or incorrect.
It means that the printed proof is optimised for a uniform all-`q` theorem and
reuses strong external facts, while the narrower odd-`q` consumption admits a
shorter route through machinery already formalized for Proposition 6. Any
formalisation plan should therefore decompose the **scoped equality theorem**,
not the paper's proof verbatim.

## 3. The consumption side in [5]: Proposition E and Corollary B at `q > 3`

### 3.1 Exact statements and notation

All page references in this section are to arXiv:1905.12291v1, whose relevant
pages were re-opened as rendered images: Theorem A and Corollary B on pp. 4–5,
Proposition E on p. 5, and the `q > 3` equality proof on pp. 12–13.

**Proposition E(2) [5, p. 5, verbatim].** *If `q > 3` and if `p` denotes the
smallest prime bigger than `q`, then*

```
ψ(G)/ψ(C_n) = (p⁴+p³−p²+1)/(p⁵+1)
```

*if and only if `n = qp²m₁` with `(m₁,p!) = 1` and
`G = C_q × C_p × C_p × C_{m₁}`.*

Here `|G| = n = qm`, `q` is the smallest prime divisor of `n`, and
`(m,q) = 1`; thus `q` exactly divides `n`. In project notation `p` is exactly
`q.nextPrime`, and the ratio is `hlmF (q.nextPrime : ℚ)`. Since `q` is an odd
prime with `q > 3`, actually `q ≥ 5` and hence `p ≥ 7`.

**Theorem A(2), equality half [5, p. 4].** Theorem A is the conjunction of
Proposition D (the inequality) and Proposition E (the equality
classification). Its equality half is therefore exactly the Proposition-E
statement above; there is no additional proof.

**Corollary B(2), equality case [5, pp. 4, 13].** Under the same hypotheses,
the uniform inequality is

```
ψ(G)/ψ(C_n) ≤ 337/2101,
```

with equality iff

```
q = 5,   n = 5·7²·m₁,   (m₁,7!) = 1,
G = C₅ × C₇ × C₇ × C_{m₁}.
```

This is the monotone specialization of Theorem A(2): `p ≥ 7`,
`f(p) ≤ f(7) = 337/2101`, equality in the uniform numeral forces `p = 7`,
hence `q = 5`, and then Proposition E classifies the group.

Two printed defects in the proof on p. 13 must be recorded. First, the paper
writes `p₁` for the least prime congruent to `1 mod q`, although Proposition
2.2 defines it as `q₁`; this is a notation typo. Second, it cites
“Proposition 2.2(1)” for `g_q(q₁) < f(p)` in the `q > 3` proof, but part (1)
is the numerical `q = 3` statement; the intended and correct citation is
unambiguously **Proposition 2.2(2)**. Thus the mathematical step closes, but
not literally by the printed part number. This is a citation typo, not a gap
in the underlying comparison.

### 3.2 Eq.0 — construction direction [5, p. 12]

If `G = C_k × C_q × C_p × C_p` with `(k,p!) = 1`, the printed computation is

```
ψ(G) = ψ(C_k)ψ(C_q)ψ(C_p × C_p)
     = ψ(C_k)ψ(C_q) · (p⁴+p³−p²+1)/(p+1),
ψ(G)/ψ(|G|)
     = ((p⁴+p³−p²+1)/(p+1)) · 1/ψ(C_{p²})
     = (p⁴+p³−p²+1)/(p⁵+1).
```

Expanded:

1. `(k,p!) = 1` makes all four direct factors pairwise coprime in the
   product order `k q p²`, so coprime multiplicativity applies iteratively.
2. Every nonidentity element of `C_p × C_p` has order `p`, hence
   `ψ(C_p×C_p) = (p²−1)p+1 = p³−p+1`. Exact algebra confirms
   `(p³−p+1)(p+1) = p⁴+p³−p²+1`.
3. `ψ(C_{p²}) = (p⁵+1)/(p+1)`, and the cyclic factors `C_k`, `C_q` cancel
   against the corresponding factors of `ψ(C_n)`.

`[machine status: coprime product machinery is machine-checked as
psi_prod_of_coprime, psiRatio_prod_of_coprime and psiRatio_of_cyclic;
psiC_prime_pow/psiC_prime_pow_rat_closed give the cyclic prime-power factor.
The internal variable-prime pair count psi_zpower_pair_eq_hlm is close reuse,
but there is no packaged external numeral psi (cyclicZMod p × cyclicZMod p) =
(p²−1)p+1, no target extremal predicate, and no construction endpoint for
C_q × C_p × C_p × C_k. This is a packaging gap, not an external mathematical
input.]`

### 3.3 Opening of the only-if proof and Eq.1 — the sole consumption of [4]'s equality classification [5, p. 12]

Suppose `q > 3`, `|G| = n = qm`, `(m,q) = 1`, and
`psiRatio G = hlmF p` with `p = q.nextPrime`. Since `f(p) < 1`, `G` is
non-cyclic. The exact-division Burnside decomposition gives

```
G = M ⋊ C,   C ≅ C_q,   q ∤ |M|.
```

Let `r` be the least prime divisor of `|M|`. Since every prime divisor of
`|M|` is `> q` and `p` is the smallest such prime, `r ≥ p`.

`[machine status: burnside_smallest_prime_exact in General/HLMStructuralGlue.lean
is exactly the machine-checked exact-division decomposition. The deduction
r ≥ q.nextPrime is implemented inside hlm_qgt3_complement_nonnormal in
General/HLMPropositionDQgt3.lean but not exported as a standalone lemma.
hlmF_lt_one remains an elementary unpackaged certificate.]`

#### Eq.1, direct-product case: `C` normal

If `C` is normal, normality of both factors plus disjointness makes the
product direct:

```
G = M × C,
```

so `psiRatio G = psiRatio M`, and `M` is non-cyclic. Since `M` has odd order
and least prime divisor `r`, Theorem 9 gives

```
psiRatio M ≤ f(r) ≤ f(p).
```

But `psiRatio M = psiRatio G = f(p)`, so equality must hold throughout. In
particular `r = p`; this inference uses **strict** decrease of `f`, not just
the non-strict `f(r) ≤ f(p)`. Then

```
psiRatio M = f(r),
```

and Theorem 9's equality classification — Proposition 7 of [4], at least
prime `r = p` — gives

```
M = C_p × C_p × C_k,   (k,p!) = 1.
```

Multiplying back by `C ≅ C_q` gives

```
G = C_q × C_p × C_p × C_k,
```

as required.

This is the **only** consumption of the equality classification of [4] in
Proposition E at `q > 3`. The instance is narrower than the general theorem:
the Proposition-7 prime is `r = p`, where `p` is the next prime after an odd
prime `q ≥ 5`; hence the instance can be scoped to odd prime `p ≥ 7`. The
coprimality form is exactly `(k,p!) = 1`.

`[machine status: the direct-product recognition and ratio collapse are
machine-checked inside hlm_qgt3_complement_nonnormal, using
mulEquivProdOfCentralisingComplement, psiRatio_prod_of_coprime and
psiRatio_of_cyclic; thm9StatementOdd_proved supplies the inequality for M;
hlmF_le_of_le supplies only non-strict monotonicity. Missing: strict decrease
hlmF r < hlmF p for p < r; any machine-checked Proposition-7 equality
classification; the target extremal-shape reassembly. The first is a small
arithmetic strengthening because the step difference underlying
hlmF_succ_le_rat is strict; the second is the main input costed in this
document.]`

### 3.4 Eq.2 — averaging when `C` is not normal [5, p. 12]

Now suppose `C` is not normal. Let `p₂` be the largest prime divisor of
`|G|` and `P` a Sylow `p₂`-subgroup. Lemma 2.3(4) gives the cyclic lower
bound, so the equality assumption yields

```
ψ(G) = f(p)ψ(|G|) ≥ f(p)q/(p₂+1) · n².
```

The paper concludes that some `x ∈ G` satisfies

```
o(x) > f(p)q/(p₂+1) · n,
[G : ⟨x⟩] < (p₂+1)/(f(p)q).
```

As in Proposition 7, strict averaging is compressed in the source. Here the
machine-checked `q = 3` equality development already uses the more robust
weak form: non-strict averaging gives some `x` with order at least the mean;
the final arithmetic comparison is strict, so the resulting index bound is
still strict. That is the correct equality-facing architecture.

The remaining printed chain is:

1. strong Bertrand: `p ≤ 2q − 3`, hence `q ≥ (p+3)/2`;
2. `f(p) > 1/p`; exact algebra gives

   ```
   f(p) − 1/p = (p−1)(p+1)(p²−p+1) /
                  (p(p+1)(p⁴−p³+p²−p+1)) > 0;
   ```

3. hence `f(p)q > (p+3)/(2p)` and

   ```
   [G:⟨x⟩] < 2p(p₂+1)/(p+3) < 2p₂,
   ```

   since `p(p₂+1) < p₂(p+3)` is exactly `p < 3p₂`.

`[machine status: the strict-violation version is already machine-checked as
hlm_qgt3_averaging in General/HLMPropositionDQgt3.lean; it includes the
Bertrand and polynomial chain. The equality-facing weak architecture exists
only in the specialised q = 3 numeral as hlm_q3_averaging_weak in
General/HLMPropositionE.lean. There is no variable-q weak/equality averaging
endpoint. Strong Bertrand and the next-prime layer are machine-checked as
nextPrime_add_two_le in General/StrongBertrand.lean and
nextPrime_le_two_mul_sub_three in General/HLMVariableArithmetic.lean;
hlm_one_lt_hlmF_mul is exactly f(p) > 1/p in multiplicative form.]`

### 3.5 Eq.3 — `p₂` does not divide the index [5, pp. 12–13]

If `p₂ ∤ [G:⟨x⟩]`, then `⟨x⟩` contains a cyclic Sylow `p₂`-subgroup and the
small-index Sylow argument makes `P` a normal cyclic Sylow subgroup. The
paper says “as shown in the proof of Proposition D”.

`[machine status: exists_normal_cyclic_sylow_of_small_index in
General/SylowSmallIndex.lean is exactly this machine-checked input at the
< 2p₂ odd-order bound.]`

#### 3.5.1 Equality descent to `G/P`

AAI's factor bound gives

```
ψ(P)ψ(G/P) ≥ ψ(G) = f(p)ψ(P)ψ(C_|G/P|),
```

hence

```
ψ(G/P) ≥ f(p)ψ(C_|G/P|),
```

and if equality holds at the quotient, then the first inequality was equality,
so `P` is central.

The quotient still has exact-division shape `|G/P| = qm₁`, `(m₁,q) = 1`, and
is smaller than `G`.

`[machine status: psi_sylow_factor_bound is exactly AAI with equality iff
central; psiC_mul_coprime carries the cyclic factorisation; the quotient shape
is machine-checked as hlm_quotient_shape_q in General/HLMStructuralGlueQ.lean.
The equality-inheritance package exists only in q = 3 numeral form as
hlm_q3_quotient_inherits_eq. There is no variable-c/variable-q equality-
inheritance declaration.]`

#### 3.5.2 Non-cyclic quotient: induction succeeds

If `G/P` is non-cyclic, Proposition D at `q > 3` gives the opposite
inequality, so the weak comparison is an equality:

```
psiRatio (G/P) = f(p).
```

Then `P` is central, `G = P × F` with `F ≅ G/P`, and the induction hypothesis
classifies the quotient:

```
G/P = C_q × C_p × C_p × C_{k₁},   (k₁,p!) = 1.
```

Here `p₂ > p`: already `p₂ ≥ p`, while `p₂ = p` is impossible in this
successful branch because the induction-classified quotient still has `p²`
dividing its order even though a Sylow `p₂`-subgroup has been quotiented out.
Since `P` is a `p₂`-group with `p₂ > p`, `|P|` is coprime both to `k₁` and
to `p!`; the cyclic coprime product of `P` with `C_{k₁}` absorbs `P` into the
cyclic tail:

```
G = C_q × C_p × C_p × C_{k₁|P|},   (k₁|P|,p!) = 1.
```

`[machine status: hlm_propD_qgt3 is machine-checked and is exactly the
Proposition-D inequality needed here. The strong-cardinality induction
architectures exist in both hlm_propD_qgt3_aux and the equality analogue at
q = 3, hlm_propE_q3_aux. The q = 3 proof also contains a machine-checked
absorption pattern step4a_eq_primePrime for a different semidirect extremal
shape. The present direct-product target has no predicate/endpoints, and the
absorption of a central cyclic Sylow prime power into a cyclic coprime tail
has only generic components — mulEquivProdOfCentralisingComplement,
Group.isCyclic_prod_iff and mulEquivOfCyclicCardEq — not a packaged theorem.]`

#### 3.5.3 Cyclic quotient: strict obstruction

If `G/P` is cyclic, write `G = P ⋊ F` with `F ≅ G/P` cyclic. Since `q`
divides `|F|` and `C` is not normal, the complement-normalisation chain
forces the Sylow-`q` action to be nontrivial; more precisely `q` does not
divide `|C_F(P)|`. The fixed-point-free alternative then forces a faithful
order-`q` action, so

```
p₂ ≡ 1 (mod q).
```

Since both `p₂` and `q` are odd, `p₂ ≥ 2q+1`. Lemma 2.5 and monotonicity of
`g_q` give

```
psiRatio G ≤ g_q(p₂) ≤ g_q(q₁),
```

where `q₁` is the least prime congruent to `1 mod q`; the printed page uses
`p₁` by typo. Proposition 2.2(2) gives the strict pivot

```
g_q(q₁) < f(p),
```

contradicting `psiRatio G = f(p)`. Thus the cyclic-quotient branch cannot
occur in the equality proof.

`[machine status: almost every input is already machine-checked:
sylow_genPrime_nonnormal_forces_coprime_action,
hlm_modular_deduction_q, hlm_lemma25 (including equality propagation),
hlmGQ_le_of_le, and the assembled strict pivot prop22_chain. In fact
hlm_qgt3_sylow_endgame already assembles exactly this contradiction in the
strict-violation proof. What is missing is only the equality-facing invocation
and quotient-case packaging, not new mathematics.]`

### 3.6 Eq.4 — `p₂` divides the index [5, p. 13]

Since `[G:⟨x⟩] < 2p₂` and `p₂` divides it, the index is exactly `p₂`.
Theorem 3.1 of the `2m` paper (the project's T4) gives `G = P ⋊ F` with `P`
a normal Sylow `p₂`-subgroup, `F` cyclic, and one of:

1. `P` cyclic;
2. `G` nilpotent;
3. the exceptional `(⟨a⟩×⟨b⟩) ⋊ ⟨y⟩` configuration.

In case (1), `G/P ≅ F` is cyclic, so the strict obstruction of §3.5.3
applies verbatim. In case (2), every Sylow subgroup is normal, contradicting
non-normality of `C`. In case (3), Lemma 2.4 and Theorem 9 give

```
ψ(G) < ψ(⟨a⟩×⟨b⟩)ψ(⟨y⟩)
     ≤ f(p₂)ψ(|G|)
     ≤ f(p)ψ(|G|)
     = ψ(G),
```

a contradiction.

`[machine status: thm31Statement_proved is machine-checked in
General/PrimeIndex.lean. The exceptional-case strict comparison is
machine-checked parametrically as psiRatio_lt_of_primeIndexCase3_param in
Parametric/Bounds.lean and is already consumed at variable q in
hlm_qgt3_prime_index_branch. Nilpotence gives normality of Sylow subgroups
through existing typeclass machinery. Missing is the equality-facing branch
assembly and the fact that case (1) feeds the equality-facing cyclic-quotient
obstruction rather than the strict-violation endgame.]`

### 3.7 Corollary B(2)'s equality case [5, pp. 4, 13]

The uniform proof first applies Theorem A(2):

```
psiRatio G ≤ f(p),
```

where `q ≥ 5` and `p = q.nextPrime ≥ 7`. Strict decrease of `f` gives
`f(p) ≤ f(7) = 337/2101`, with strict inequality if `p > 7`. Therefore, if
the uniform equality `psiRatio G = 337/2101` holds, necessarily `p = 7`. The
only prime `q > 3` whose next prime is `7` is `q = 5`. Proposition E(2) then
gives exactly

```
n = 5·7²·m₁,   (m₁,7!) = 1,
G = C₅ × C₇ × C₇ × C_{m₁}.
```

Conversely this family attains `f(7) = 337/2101` by Eq.0.

`[machine status: hlmF_seven is machine-checked, and the uniform inequality
endpoint hlmCorollaryBIneqStatement_proved is already proved in
General/HLMCorollaryB.lean using hlmTheoremAQGt3IneqStatement_proved and
hlmF_le_of_le. The equality case additionally needs strict decrease of f,
the q = 5/p = 7 numeral logic, the missing Proposition-E equality endpoint,
and a formal extremal-shape predicate. No Corollary-B equality statement or
proof exists.]`

For the global Corollary-B equality statement there is also a `q = 3`
exclusion on p. 14: Theorem A(1) gives `psiRatio G ≤ 85/301`, and
`337/2101 < 85/301`, so equality with the smaller uniform numeral is
impossible at `q = 3`. That branch is unusually cheap in the current project
because the full `q = 3` equality classification is already machine-checked
as `hlmTheoremAQ3Statement_proved`; only the numeral comparison and case
assembly would be new.

### 3.8 Exact answer to the brief's consumption-shape questions

1. **Which instance of Proposition 7 is consumed?** Not the bare prime `q` of
   Theorem A. It is the least prime `r` of the Burnside kernel `M`, forced to
   equal `p = q.nextPrime`. Since `q > 3` is prime, `q ≥ 5` and the consumed
   Proposition-7 prime can be scoped to `p ≥ 7`.
2. **Which coprimality typography?** Exactly `(k,p!) = 1` in Theorem 9 /
   Proposition 7. The `(k,q) = 1` shorthand of [4]'s abstract is not the form
   consumed.
3. **Which parts of Proposition 7 are needed?** Only odd-prime instances.
   Case A, the order-`8` computation, the `2^a3^b` analysis, and all `q = 2`
   endgames are unused. Moreover, as shown in §2, neither external citation is
   needed in this scope: Shen–Chen–Wu is bypassed by the strict prime-power
   coset certificate, and the `2m` maximality lemma is bypassed by properness
   of the centralizer.
4. **Where exactly is it consumed?** Only Eq.1, the direct-product case in
   which the Burnside order-`q` complement `C` is normal. The rest of
   Proposition E uses Proposition D, T4, Lemma 2.5, Proposition 2.2 and
   induction, but not Proposition 7 again.


### 3.9 WS4 item 4 — what is possible without Proposition 7?

The verbatim proof's successful non-cyclic-quotient branch appears to make
Proposition E inseparable from Proposition 7 only through Eq.1. Re-examining
the branch structure gives a sharper and useful isolation statement.

#### A normalization reduction that does not use Proposition 7

Consider the weaker statement

```
N(H): if q > 3 exactly divides |H| and psiRatio H = f(nextPrime q),
      then the order-q Burnside/Sylow factor of H is normal.
```

This has a strong-induction proof sketch that never invokes the equality
classification of Theorem 9/Proposition 7:

1. Burnside-decompose `H = M ⋊ C` with `C` of order `q`. If `C` is normal,
   there is nothing to prove; suppose it is not.
2. Run Eq.2 averaging. In the small-index branch, let `P` be the normal
   cyclic Sylow `p₂`-subgroup. Equality descent makes `Q = H/P` inherit the
   weak comparison.
3. If `Q` is cyclic, the cyclic-complement obstruction of Eq.3 gives a strict
   contradiction, using only Lemma 2.5 and Proposition 2.2.
4. If `Q` is non-cyclic, Proposition D upgrades the weak comparison to
   equality. AAI equality propagation makes `P` central. Since `Q` is smaller
   and has the same exact-division shape, the induction hypothesis `N(Q)`
   says that its order-`q` Sylow subgroup is normal.
5. The image of `C` in `Q` is such an order-`q` Sylow subgroup. Its preimage
   in `H` is `PC`, hence `PC` is normal. Since `P` is central, `PC` is the
   direct product of a `p₂`-group and the order-`q` group `C`; therefore `C`
   is the unique, hence characteristic, Sylow `q`-subgroup of `PC`. A
   characteristic subgroup of a normal subgroup is normal in `H`, so `C` is
   normal — contradicting the initial assumption.
6. In the prime-index branch, the cyclic-`P` case reduces to the same cyclic
   quotient obstruction, nilpotence already makes `C` normal, and the
   exceptional T4 case is strictly impossible.

Thus normalization is not merely a corollary of the full equality
classification; it is a genuine intermediate theorem with independent content.
Equivalently, Proposition D's inequality can be strengthened in the
non-normal-complement case:

```
if the order-q Burnside factor is not normal, then psiRatio H < f(nextPrime q).
```

This is a paper-level sketch, not yet a machine-checked theorem. Its heavy
inputs (`hlm_propD_qgt3`, T4, Lemma 2.5, `prop22_chain`, AAI equality
propagation and the small-index Sylow machinery) are present; its missing
interfaces are exactly the variable-`q` weak averaging and variable-ratio
equality-inheritance packages plus normality/characteristic-subgroup glue.

#### Consequences for the decomposition

Once `N(H)` is available, the equality classification proof becomes much
shorter than the printed induction:

1. `H = M × C_q` and `psiRatio M = psiRatio H = f(p)`;
2. Theorem 9 and strict monotonicity force `minFac |M| = p`;
3. Proposition 7 at the single prime `p` classifies `M`.

The paper's successful non-cyclic-quotient reassembly branch — absorbing the
central Sylow `p₂`-factor into a cyclic coprime tail — is then unnecessary.
It is needed only for a verbatim reconstruction of the printed proof, not for
the narrower formal target. This does **not** remove Proposition 7: Eq.1 is
still the mathematical classification input. It removes most of the
Proposition-E induction/absorption cost around it.

#### Honest partial statements

There are therefore three distinct options:

1. **Unconditional partial reduction.** Prove the normalization/strictness
   statement above under an honest auxiliary name. This has real content and
   does not burn the final Proposition-E name, but it is not itself an
   equality classification.
2. **Conditional full assembly.** Introduce the scoped Proposition-7 equality
   classification as an explicitly named `Prop` hypothesis and prove the full
   Proposition-E/Theorem-A/Corollary-B endpoints conditionally. This follows
   the repository's conditional-input discipline and reserves the
   unconditional names. It is honest, but the payoff is limited until the
   input is discharged.
3. **No partial public endpoint.** Keep all of the above as private/internal
   lemmas and expose only the final unconditional equality classifications.
   This is the cleanest bibliographic interface but delays all visible payoff.

The gt-brief-05 reviewer was right to forbid calling a partial branch-assemblage
“Proposition E”: the construction and obstruction branches alone are not the
`iff`. But that verdict does not rule out the honestly named normalization
reduction or a conditional theorem with the Proposition-7 input explicit.

## 4. Machine-checked reuse inventory, checked against the current tree

This inventory was compiled by grepping and reading the current Lean tree after
the gt-brief-09 state. It distinguishes three classes: exact machine-checked
carriers, near misses whose proof objects are reusable only after refactoring,
and missing endpoints. No claim here is based on the older dependency document
alone; where that document was consulted, the declaration was re-grepped.

### 4.1 Exact machine-checked carriers relevant to Proposition E at `q > 3`

| consumption step | machine-checked declaration | assessment |
|---|---|---|
| exact-division Burnside decomposition `G = M ⋊ C`, `C` of order `q` | `burnside_smallest_prime_exact` (`General/HLMStructuralGlue.lean`) | exact |
| coprime direct-product multiplicativity | `psi_prod_of_coprime`, `psiRatio_prod_of_coprime` (`General/EqualityTools.lean`) | exact |
| cyclic ratio triviality | `psiRatio_of_cyclic` (`General/EqualityTools.lean`) | exact |
| direct-product recognition from a centralising complement | `mulEquivProdOfCentralisingComplement` (`General/CoprimeActions.lean`) | exact |
| cyclic coprime product recognition | mathlib `Group.isCyclic_prod_iff`, project `mulEquivOfCyclicCardEq` | exact components |
| Theorem 9 odd-order inequality for `M` | `thm9StatementOdd_proved` (`General/HLMOddDescent.lean`); unscoped form `thm9Statement_proved` (`General/Thm9Assembly.lean`) | exact inequality input |
| non-strict integer monotonicity of `f` | `hlmF_le_of_le` (`General/HLMVariableArithmetic.lean`) | exact but insufficient where equality forces equality of arguments |
| `f(p) > 1/p` | `hlm_one_lt_hlmF_mul` (`General/HLMPropositionDQgt3.lean`) | exact multiplicative form |
| next-prime basic interface | `nextPrime_prime`, `lt_nextPrime`, `nextPrime_le_of_prime_lt` (`General/NextPrime.lean`) | exact |
| strong Bertrand bound | `nextPrime_add_two_le` (`General/StrongBertrand.lean`) | exact |
| parity improvement `p ≤ 2q−3` | `nextPrime_le_two_mul_sub_three` (`General/HLMVariableArithmetic.lean`) | exact |
| Proposition 2.2(2) assembled pivot | `prop22_chain` (`General/HLMVariableArithmetic.lean`) | exact: `g_q(p₂) < f(nextPrime q)` when `p₂ ≥ 2q+1` |
| strict-violation averaging at variable `q` | `hlm_qgt3_averaging` (`General/HLMPropositionDQgt3.lean`) | mathematically exact chain, wrong logical interface for equality |
| normal cyclic Sylow at small index | `exists_normal_cyclic_sylow_of_small_index` (`General/SylowSmallIndex.lean`) | exact |
| AAI factor bound with equality iff central | `psi_sylow_factor_bound`, `psi_le_mul_complement_and_eq_iff_centralizer` (`General/CyclicMaximality.lean`) | exact |
| quotient exact-division shape | `hlm_quotient_shape_q` (`General/HLMStructuralGlueQ.lean`) | exact |
| Proposition D at `q > 3` | `hlm_propD_qgt3` (`General/HLMPropositionDQgt3.lean`) | exact and already unconditional |
| Theorem A(2) inequality statement endpoint | `hlmTheoremAQGt3IneqStatement_proved` (`General/HLMCorollaryB.lean`) | exact |
| complement action forced by non-normal Sylow `q` | `sylow_genPrime_nonnormal_forces_coprime_action` (`General/HLMStructuralGlueQ.lean`) | exact |
| modular deduction `q ∣ p₂−1` | `hlm_modular_deduction_q` (`General/HLMStructuralGlueQ.lean`) | exact |
| Lemma 2.5 semidirect bound | `hlm_lemma25` (`General/HLMLemma25.lean`) | exact, with equality propagation `psiRatio = g_q(p) ⇒ card P = p` |
| T4 prime-index trichotomy | `thm31Statement_proved` (`General/PrimeIndex.lean`) | exact |
| exceptional T4 case strict bound | `psiRatio_lt_of_primeIndexCase3_param` (`Parametric/Bounds.lean`) | exact |
| Corollary B uniform inequality | `hlmCorollaryBIneqStatement_proved` (`General/HLMCorollaryB.lean`) | exact inequality only |
| `f(7)` numeral | `hlmF_seven` (`General/HLMVariableArithmetic.lean`) | exact |

### 4.2 Near misses and reusable architectures

1. **The `q = 3` equality proof.** `hlm_propE_q3`,
   `hlm_propE_q3_aux`, `hlm_q3_extremal_of_noncyclic_quotient`,
   `hlm_q3_extremal_of_cyclic_complement`, and
   `hlm_q3_prime_index_extremal` in `General/HLMPropositionE.lean` form a
   complete equality-classification architecture. They are not numerically or
   structurally the `q > 3` theorem, but their induction shape, equality
   inheritance, branch split and absorption design are directly reusable.
2. **Weak averaging.** `hlm_q3_averaging_weak` is exactly the right logical
   interface for equality proofs but is hard-coded to `85/301` and `q = 3`.
   `hlm_qgt3_averaging` is variable-`q` but hard-coded to the strict violation
   `hlmF (nextPrime q) < psiRatio G`. The needed declaration is the variable-`q`
   weak version.
3. **Equality inheritance.** `hlm_q3_quotient_inherits_eq` proves exactly the
   needed AAI cancellation/centrality package at the numeral `85/301`; no
   variable-ratio version exists. The strict inequality analogue
   `hlm_quotient_inherits` is not a substitute.
4. **The variable-`q` Sylow endgame.** `hlm_qgt3_sylow_endgame` already
   contains the cyclic-complement obstruction chain, including the complement
   normalisation, modular deduction, Lemma 2.5 and `prop22_chain`; however it
   is exported as a `False` proof under the strict-violation hypothesis. It
   must be refactored into a positive strict upper-bound lemma usable under
   equality.
5. **The variable-`q` prime-index branch.** `hlm_qgt3_prime_index_branch` has
   the same issue: correct branch mathematics, wrong logical interface.
6. **Absorption into a coprime tail.** `step4a_eq_primePrime` in
   `Parametric/PrimePrimeClassification.lean` machine-checks the design pattern
   of absorbing a central cyclic prime-power factor into a cyclic coprime tail,
   but for the faithful prime-prime extremal shape, not for the direct-product
   shape `C_q × C_p × C_p × C_m`. Its proof is useful architecture, not an
   applicable theorem.
7. **The variable-prime pair numeral.** `psi_zpower_pair_eq_hlm` in
   `General/SemidirectIdentities.lean` is the close internal counting input for
   `ψ(C_p×C_p)`, but there is no external-product packaged numeral.

### 4.3 Missing endpoints and declarations for Proposition E at `q > 3`

The following are absent as named project declarations after grepping:

1. **Strict monotonicity of `f`** at natural arguments:
   `a < b ⇒ hlmF b < hlmF a` for `2 ≤ a`. Only non-strict `hlmF_le_of_le`
   exists. The underlying step certificate in `hlmF_succ_le_rat` is already
   positive, so this is small arithmetic repackaging.
2. **`hlmF < 1`** at prime/integer inputs, used to infer non-cyclicity from an
   equality ratio. Elementary but unwritten.
3. **A target extremal predicate** for the shape
   `C_q × C_p × C_p × C_m`, including the coprimality condition `(m,p!) = 1`
   (or a faithful Lean encoding of `p!`-coprimality).
4. **The construction direction** for that predicate: attainment
   `psiRatio = hlmF p`. This requires the external `C_p×C_p` numeral and
   iterative coprime direct-product cancellation.
5. **Variable-`q` weak averaging** at equality/weak-comparison interface.
6. **Variable-ratio equality inheritance** through a normal cyclic Sylow
   subgroup, generalising `hlm_q3_quotient_inherits_eq`.
7. **The direct-product opening classification** (`C` normal): strict `f`
   monotonicity plus the scoped Proposition-7 equality classification.
8. **The non-cyclic quotient absorption endpoint**, reassembling the central
   Sylow `p₂`-factor into the cyclic coprime tail while preserving `(m,p!)`.
   This is required for a verbatim reconstruction of the printed proof, but
   not for the normalization-isolation route of §3.9.
9. **The equality-facing cyclic-quotient obstruction**, as a positive strict
   upper-bound package.
10. **The equality-facing prime-index branch assembly**.
11. **The master induction and final `iff` for Proposition E(2)**. In the
    normalization-isolation route this is a normalization induction followed
    by the direct-product classification step, not the printed proof's
    shape-reassembling induction.
12. **The equality halves of Theorem A(2) and Corollary B(2)** as statements,
    and their proofs. `HlmTheoremAQGt3IneqStatement` and
    `HlmCorollaryBIneqStatement` deliberately exclude them at present.

### 4.4 Missing endpoints for the scoped Proposition-7 input itself

For the Proposition-7 equality classification at odd prime `q` (in the
consumption instance actually `q ≥ 7`), the existing reuse inventory is:

- **already exact:** coprime product machinery; cyclic prime-power arithmetic
  (`psiC_prime_pow`, `psiC_prime_pow_rat_closed`); the strict semidirect
  arithmetic chain (`hlm_strict_ratio_prime_power_complement`,
  `hlm_step9_ratio`, `hlm_step10_ratio`, `hlm_step11_comparison`);
  normal-Sylow machinery; the Schur–Zassenhaus cyclic complement
  (`exists_complement_cyclic_of_quotient_cyclic`); the exact coprime-action
  identity (`psi_eq_of_prime_power_complement`); AAI's equality interface;
  Proposition 6's inequality; prime-power coset counting
  (`psi_primepow_le_of_index_eq`); and its rational comparison
  (`hlm_step3_comparison`);
- **small strictenings/repackagings:** variable weak equality averaging; strict
  Step-3 comparison for exponent `r ≥ 3`; strict `f` monotonicity;
  `hlmF < 1`; and the equality-facing semidirect assembly (the existing
  `hlm_semidirect_case_false` is contradiction-oriented, not a
  characterization endpoint);
- **structural gaps:** the order-`q²` external classification endpoint;
  equality cancellation/inheritance through the quotient; the strong
  equality-induction spine; the extremal-shape predicate; direct-product
  reassembly; and the final `iff`;
- **not gaps after the WS3 verdict:** Shen–Chen–Wu's prime-power second
  maximum and the `2m` centralizer-maximality lemma. Both are bypassed in the
  scoped route.

Thus the work splits cleanly into (A) a scoped Proposition-7 equality theorem
and (B) a largely reusable Proposition-E assembly that consumes it once, with
most other heavy inputs already machine-checked.

### 4.5 Reuse map by named proof block

The dependency structure is unusually favourable:

| block | principal external-looking input | current reuse verdict |
|---|---|---|
| Eq.0 construction | direct-product numerals | small packaging gap |
| Eq.1 direct-product opening | **Proposition 7 equality classification** | principal missing input; the target of this brief's costing |
| Eq.2 averaging | T1 and strong Bertrand | both present; weak equality interface missing |
| Eq.3 non-cyclic quotient | Proposition D + induction + absorption | Proposition D and induction architecture present; absorption missing |
| Eq.3 cyclic quotient | Lemma 2.5 + Proposition 2.2 | heavy inputs present; positive equality-facing package missing |
| Eq.4 prime index | T4 + exceptional strict bound | both present; equality-facing assembly missing |
| Corollary B equality | strict monotonicity + Proposition E | strict monotonicity small; Proposition E principal missing input |

For a verbatim reconstruction, the only genuinely theorem-scale missing
mathematical inputs are therefore the scoped Proposition-7 equality
classification itself and the equality-side assembly of Proposition E.
Everything else is either machine-checked, a strict/non-strict interface
correction, or direct-product packaging.

### 4.6 The cheaper normalization-isolation route

The reuse picture improves further if the formal target is the theorem rather
than the printed proof verbatim. Section 3.9's normalization reduction removes
the successful non-cyclic-quotient classification branch entirely. Under that
route the required new work is:

1. variable-`q` weak averaging;
2. variable-ratio equality inheritance and AAI centrality propagation;
3. the positive cyclic-quotient obstruction (already mathematically assembled
   in the strict-violation endgame);
4. the equality-facing T4 branch assembly;
5. quotient/normality lifting through a central Sylow factor and the
   characteristic-Sylow argument;
6. strict `f` monotonicity and the direct-product opening;
7. the scoped Proposition-7 equality classification;
8. the target direct-product predicate, construction direction, and final
   statements.

Notably absent from that list are the central-Sylow tail-absorption endpoint,
the `(m,p!)` reassembly arithmetic, and the printed proof's successful
non-cyclic-quotient induction. The normalization route is therefore the
route that should be costed in WS5; verbatim extraction remains valuable as a
guide, but verbatim formalisation is not the recommended target.

## 5. The consumption map, costed decomposition, evidence, and recommendation

### 5.1 The consumption driver, typed in project notation

Nothing in this subsection is a proposed Lean registration yet; it is the
paper-level typing that a proof brief would have to encode exactly. The
schematic product notation suppresses the unavoidable associativity nesting
of `×`, not the mathematical shape.

**The Proposition-7 extremal predicate.** For prime `q`, the needed shape is

```
IsHlmProp7ExtremalAt q G :=
  ∃ k : ℕ, 0 < k ∧ Nat.Coprime k (Nat.factorial q) ∧
    Nonempty (G ≃* (cyclicZMod q × cyclicZMod q) × cyclicZMod k)
```

up to the exact product nesting chosen by the implementation. The factorial
coprimality is the body-text form `(k,q!) = 1`; under the `q*`-group
hypothesis it is equivalent to the abstract's `(k,q) = 1`, but the factorial
form is the one consumed.

**The scoped Proposition-7 target.** The useful odd-scope theorem is

```
hlm_prop7_odd :
  q.Prime → 3 ≤ q →
  (Fintype.card G).minFac = q →
  (psiRatio G = hlmF (q : ℚ) ↔ IsHlmProp7ExtremalAt q G)
```

No separate oddness hypothesis is needed: if the least prime divisor is odd,
the order is odd. Nor is a non-cyclicity hypothesis needed in the `iff`: the
left side is false for cyclic groups because `hlmF q < 1`, while the right
side is false because the displayed group is non-cyclic. For the actual
consumption one may instantiate at `q ≥ 7`; proving the natural `q ≥ 3`
scope costs no additional even-case machinery because Case A is already
vacuous at odd primes and the final comparison certificate starts at `q = 3`.

**The Proposition-E extremal predicate.** For `p = q.nextPrime`, the target
shape is

```
IsHlmAQgt3ExtremalAt q p G :=
  ∃ m₁ : ℕ, 0 < m₁ ∧ Nat.Coprime m₁ (Nat.factorial p) ∧
    Nonempty (G ≃* cyclicZMod q × cyclicZMod p × cyclicZMod p × cyclicZMod m₁)
```

again up to product nesting. The exactness condition on the order is part of
the Proposition-E hypothesis, not an extra assumption:

```
q.Prime, 5 ≤ q,
(Fintype.card G).minFac = q,
¬ q ^ 2 ∣ Fintype.card G.
```

This is the project encoding of `n = qm`, `(m,q) = 1`. Since `q` is the
least prime divisor and `q ≥ 5`, the group automatically has odd order.

**The Proposition-E target.**

```
hlm_propE_qgt3 :
  q.Prime → 5 ≤ q →
  (Fintype.card G).minFac = q →
  ¬ q ^ 2 ∣ Fintype.card G →
  (psiRatio G = hlmF ((q.nextPrime : ℕ) : ℚ) ↔
    IsHlmAQgt3ExtremalAt q q.nextPrime G)
```

Theorem A(2)'s equality half is exactly this `iff` repackaged beside the
already machine-checked inequality `hlmTheoremAQGt3IneqStatement_proved`.

**The Corollary-B equality target.** In the `q > 3` scope, the target is

```
psiRatio G = 337 / 2101 ↔ IsHlmAQgt3ExtremalAt 5 7 G
```

under the same exact-division/minimum-prime hypotheses. For the global printed
Corollary B, the missing work additionally includes the cheap `q = 3`
exclusion: `85/301` is the sharp bound there and `337/2101 < 85/301`; the
project already has `hlmTheoremAQ3Statement_proved`.

### 5.2 The consumption map in one table

| downstream statement | direct input | where the input enters | current status |
|---|---|---|---|
| Proposition E(2), construction | direct-product numerals and coprime cancellation | Eq.0 | packaging gap only |
| Proposition E(2), only-if | **Proposition 7 at `r = p = q.nextPrime`** | Eq.1 only, after `C` is normal/direct | principal missing input |
| Proposition E(2), nonnormal branches | Proposition D, T4, Lemma 2.5, Proposition 2.2 | Eq.2–Eq.4 | heavy inputs machine-checked; equality-facing interfaces missing |
| Theorem A(2), equality half | Proposition E(2) | restatement | missing only through Proposition E |
| Corollary B(2), equality | strict `f` monotonicity + Proposition E at `(q,p) = (5,7)` | uniform specialization | missing through Proposition E plus small arithmetic |
| Corollary B, global equality | the above plus the `q = 3` numeral exclusion | [5], p. 14 | `q = 3` equality machinery already machine-checked |

The exact Proposition-7 consumption instance is at least prime `p ≥ 7`, not
the original exact-division prime `q ≥ 5`. The odd-scope theorem at `q ≥ 3`
is nevertheless the natural formal target because it costs no additional even
machinery and avoids a consumption-specific artificial restriction.

### 5.3 The gap list as named lemmas

The names below are implementation names, not existing declarations. Each was
checked against the current tree as absent; neighbouring reuse is recorded in
§§1.9 and 4. “Small”, “medium”, and “structural” here refer to the expected
proof burden before integration friction, not to mathematical importance.

#### Arithmetic and numerical packaging

1. `hlmF_lt_of_lt` — strict decrease of `hlmF` at natural arguments,
   `2 ≤ a → a < b → hlmF b < hlmF a`. Small: the step difference behind
   `hlmF_succ_le_rat` is already positive; the work is exporting strictness
   and telescoping it.
2. `hlmF_lt_one` — `2 ≤ q → hlmF q < 1`. Small certificate.
3. `hlm_step3_comparison_strict` — the strict form of the existing prime-power
   coset comparison for exponent `r ≥ 3`. Small certificate.
4. `psiRatio_lt_hlmF_of_primepow_index_eq` — the equality-excluding form of
   `psiRatio_le_hlmF_of_primepow_index_eq` at exponent `r ≥ 3`. Small/medium
   repackaging of existing coset counting plus item 3.
5. `psi_cyclicZMod_pair_self` — for prime `q`,
   `psi (cyclicZMod q × cyclicZMod q) = (q ^ 2 - 1) * q + 1`. Medium packaging
   of the internal variable-prime pair count.
6. `psiRatio_cyclic_pair_self` — the same count as a ratio against
   `cyclicZMod (q^2)`. Small after item 5.
7. `hlm_prop7_weak_averaging` — variable-`q` weak equality averaging for the
   Proposition-7 constant. Medium certificate/index glue. No strict-T1 input
   is required.
8. `hlm_qgt3_averaging_weak` — variable-`q` weak equality averaging for the
   Proposition-E constant `hlmF (q.nextPrime)`. Medium; the strict-violation
   proof `hlm_qgt3_averaging` already contains the Bertrand chain.

#### Extremal predicates and construction directions

9. `IsHlmProp7ExtremalAt` — the `C_q × C_q × C_k` predicate with
   `Nat.Coprime k (Nat.factorial q)`. Small definition, medium integration
   cost.
10. `hlm_prop7_extremal_attains` — construction direction of Proposition 7.
    Medium: iterative coprime cancellation plus items 5–6.
11. `IsHlmAQgt3ExtremalAt` — the `C_q × C_p × C_p × C_m` predicate with
    `Nat.Coprime m (Nat.factorial p)`.
12. `hlm_propE_qgt3_extremal_attains` — construction direction of Proposition
    E(2). Medium: the same numerals and one additional cyclic factor.

#### Proposition 7 structural gaps

13. `mulEquiv_cyclicZMod_pair_self_of_card_eq_prime_sq` — a non-cyclic group
    of order `q^2` is isomorphic to `cyclicZMod q × cyclicZMod q`. Structural;
    the abelianness input exists in mathlib but the external-product endpoint
    does not.
14. `psi_quotient_inherits_eq_at` — variable-ratio equality inheritance
    through a normal cyclic Sylow subgroup, together with equality propagation
    to centrality. Medium; generalises `hlm_q3_quotient_inherits_eq`.
15. `hlm_prop7_cyclic_quotient_false` — the equality-facing repackaging of the
    strict semidirect endgame. Small/medium: the strict chain already exists;
    the contradiction-only `hlm_semidirect_case_false` has the wrong logical
    interface.
16. `hlm_prop7_extremal_of_noncyclic_quotient` — induction classification of
    the quotient and reassembly of the central cyclic Sylow prime-power factor
    into the cyclic coprime tail. Structural glue; this is the Proposition-7
    analogue of the q = 3 absorption pattern, with a simpler direct-product
    target but variable coprimality bookkeeping.
17. `hlm_prop7_odd_aux` — the equality strong-induction kernel on the largest
    prime divisor. Structural integration.
18. `hlm_prop7_odd` — the final scoped `iff`.

#### Proposition E structural gaps on the normalization-isolation route

19. `hlm_qgt3_cyclic_quotient_lt` — the positive strict obstruction of the
    cyclic-quotient branch, using `hlm_lemma25` and `prop22_chain`. Medium;
    most of the chain is already assembled inside `hlm_qgt3_sylow_endgame`.
20. `hlm_qgt3_prime_index_eq_false` — equality-facing T4 branch assembly:
    cyclic case reroutes to item 19, nilpotence contradicts non-normality, and
    the exceptional case is strict by `psiRatio_lt_of_primeIndexCase3_param`.
    Medium.
21. `normal_of_characteristic_of_normal` — the characteristic-subgroup
    transitivity wrapper needed in the normalization lift, if mathlib's exact
    form does not line up. Small.
22. `sylow_minFac_normal_lift_through_central_quotient` — if `P` is central,
    the image of the exact-order-`q` Sylow factor is normal in `G/P`, then the
    factor is normal in `G`. Structural glue; this is the key new group-theoretic
    packaging of the normalization route.
23. `hlm_qgt3_minFac_sylow_normal_of_eq` — the normalization induction of
    §3.9: equality at `hlmF (q.nextPrime)` forces the exact-order-`q` Burnside
    factor to be normal. Structural integration of items 19–22.
24. `hlm_qgt3_direct_product_reduction` — from normalization to
    `G = M × C_q`, `psiRatio M = hlmF (q.nextPrime)`, and
    `minFac |M| = q.nextPrime`, using `thm9StatementOdd_proved` and item 1.
    Medium.
25. `hlm_propE_qgt3` — the final Proposition-E `iff`, using item 24 and the
    scoped Proposition-7 theorem. Small once the inputs exist.
26. `hlmTheoremAQGt3EqStatement_proved` — Theorem A(2)'s equality half,
    packaged beside the already proved inequality. Small assembly.
27. `hlmCorollaryBEqStatement_proved` — Corollary B's equality cases,
    including the `q = 3` numeral exclusion and the `(5,7)` classification.
    Medium because of statement design and case plumbing, not because of new
    mathematics.

#### Explicit non-gaps

- **Strict T1 is not a required gap.** It is the paper-faithful justification
  in [4], but weak averaging suffices because all downstream index comparisons
  are strict after the constant arithmetic.
- **Shen–Chen–Wu is not a gap** on this route.
- **`2m` Lemma 2.7 is not a gap** on this route.
- **The successful non-cyclic-quotient tail absorption of printed Proposition
  E is not a gap** on the normalization-isolation route; it is only needed for
  verbatim formalisation of the printed proof.

### 5.4 Decomposition into proof briefs, priced

Calibration: gt-brief-02 actual 1403 lines, gt-brief-03 actual 2594 lines,
gt-brief-05 actual 1622 lines, and gt-brief-07 actual 3175 lines against a
1300–2300 envelope. The last is the important warning: certificate-heavy and
structural-glue-heavy work in this repository overruns optimistic estimates,
especially when type-level isomorphisms and cardinality/coprime bookkeeping
dominate. The estimates below are for new or substantially new Lean lines,
including statement registration and audit glue, not for docs or specs.

#### Proof brief A — the scoped Proposition-7 equality classification

| component | estimate | principal friction |
|---|---:|---|
| extremal predicate, pair numeral, construction direction (`psi_cyclicZMod_pair_self`, `IsHlmProp7ExtremalAt`, `hlm_prop7_extremal_attains`) | 300–500 | direct-product nesting, coprime factorial arithmetic, conversion between internal zpowers counts and external products |
| arithmetic interfaces (`hlmF_lt_of_lt`, `hlmF_lt_one`, weak averaging, strict Step 3) | 300–500 | telescoping strictness and certificate-grade rational comparisons |
| prime-power case (`mulEquiv_cyclicZMod_pair_self_of_card_eq_prime_sq`, `psiRatio_lt_hlmF_of_primepow_index_eq`) | 200–400 | the order-`q²` external classification endpoint is the unpredictable mathlib-impedance item |
| Case-B descent and successful quotient induction (`psi_quotient_inherits_eq_at`, `hlm_prop7_extremal_of_noncyclic_quotient`) | 450–750 | quotient cardinality/coprimality plumbing, tail absorption, universe and associativity rewrites |
| cyclic-quotient obstruction and master induction (`hlm_prop7_cyclic_quotient_false`, `hlm_prop7_odd_aux`, `hlm_prop7_odd`) | 350–600 | repackaging a contradiction-oriented endgame and integrating the branch split |
| **Brief A total** | **1500–2500 lines** | structural glue dominates; certificates are the secondary cost |

This is cheaper than re-running gt-brief-03 because the Proposition-6
inequality, the semidirect arithmetic, the small-index Sylow machine and the
prime-power coset count already exist; Lemma 2.5 and T4 additionally already
exist for Brief B. It is not a small
brief because the equality induction and direct-product reassembly are new.

#### Proof brief B — Proposition E at `q > 3` by normalization isolation

| component | estimate | principal friction |
|---|---:|---|
| target predicate and construction (`IsHlmAQgt3ExtremalAt`, `hlm_propE_qgt3_extremal_attains`) | 250–450 | four-factor product reassociation and factorial-coprime arithmetic |
| weak averaging and equality interfaces (`hlm_qgt3_averaging_weak`, reuse/generalisation of `psi_quotient_inherits_eq_at`) | 200–350 | adapting strict-violation proofs to weak equality hypotheses |
| positive obstruction branches (`hlm_qgt3_cyclic_quotient_lt`, `hlm_qgt3_prime_index_eq_false`) | 300–550 | extracting positive strict upper bounds from `False`-oriented inequality endgames |
| normalization lift and induction (`sylow_minFac_normal_lift_through_central_quotient`, `hlm_qgt3_minFac_sylow_normal_of_eq`) | 400–700 | characteristic-subgroup plumbing, quotient preimages, exact-division inheritance, strong induction integration |
| direct-product reduction and Proposition-E assembly (`hlm_qgt3_direct_product_reduction`, `hlm_propE_qgt3`) | 200–350 | strict `f` equality forcing and correct instantiation of Proposition 7 at `p = q.nextPrime` |
| Theorem A(2) and Corollary B equality packaging (`hlmTheoremAQGt3EqStatement_proved`, `hlmCorollaryBEqStatement_proved`) | 200–350 | statement design, the `(5,7)` numeral logic, and the cheap but finicky `q = 3` exclusion |
| **Brief B total** | **1300–2200 lines** | normalization glue dominates; heavy external-looking inputs are already present |

#### Combined costing

| route | estimate | comment |
|---|---:|---|
| **Briefs A+B, normalization-isolation route** | **2800–4700 lines** | the recommended decomposition if the work is done |
| planning envelope after the gt-brief-07 overrun calibration | **3200–5200 lines** | use this for scheduling rather than the optimistic lower end |
| same work, but formalising printed Proposition E verbatim | add **400–800 lines** | tail absorption and the successful non-cyclic-quotient induction are not needed for the theorem |
| paper-faithful Proposition 7 imports | not recommended | Lemma 2.7 alone is roughly a medium structural import (on the order of 500–900 lines); Shen–Chen–Wu is a much larger prime-power classification input and is not even source-verified |

The two-brief order is strict: **Proposition 7 first, Proposition E second**.
Proposition E's only use of the equality classification is Eq.1, but that use
is indispensable. There is no honest unconditional full equality classification
at `q > 3` without it.

The normalization reduction can be proved before Proposition 7 as an internal
lemma if desired, but doing so does not change the dependency order of the
public endpoints and does not by itself deliver the payoff. It is therefore a
workstream inside Brief B, not a separate public brief.

### 5.5 External-input verdicts and conditionalisation surface

**Verdicts.**

1. **Shen–Chen–Wu** — source inaccessible in this brief; the cited Theorem
   4.4(1)/Lemma 4.2 statements remain **UNVERIFIED** at source. Verdict:
   **replaceable by an elementary argument (sketched)** for the exact scoped
   consequence needed here, namely strict exclusion of equality for a
   non-cyclic `q^r` group with a cyclic subgroup of index `q` and exponent
   `r ≥ 3`. It is not needed on the recommended route.
2. **The `2m` paper, Lemma 2.7** — source opened locally and the statement
   verified against rendered pages. Verdict: **obtainable and extractable**,
   but **replaceable by an elementary argument** in the scoped proof: properness
   of `C_F(P)` is enough because the existing semidirect endgame is already
   strict. It is not needed on the recommended route.

**Conditionalisation required by the recommended route: none.** Both nominal
external inputs are bypassed; every remaining input is either machine-checked
in the current tree or elementary arithmetic/structural glue. Consequently the
choice “proceed with a conditionalised input” is not the natural one here:
there is no external input worth conditionalising.

If someone instead insisted on a paper-faithful reconstruction without
obtaining Shen–Chen–Wu, the exact conditional hypothesis would have to be a
single explicitly named Prop, for example

```
ShenChenWuPrimePowerSecondMaximumInput :
  ∀ q r : ℕ, q.Prime → 3 ≤ q → 3 ≤ r →
    ∀ G : Type u, [Group G] → [Fintype G] →
      Fintype.card G = q ^ r → ¬ IsCyclic G →
        psi G ≤ (q ^ (2 * r) + q ^ 3 - q ^ 2 + 1) / (q + 1)
```

with the statement understood **only as cited inside [4]**, because the source
was not opened. The `/` here would need a natural-number or rational encoding
fixed by the proof brief; the important point is the exact claimed numerical
bound. Lemma 2.7 of the `2m` paper would not need conditionalisation as an
unverified input — it was opened — but importing it would still cost the
second-largest-value predicate and the external-semidirect construction. Both
paper-faithful imports are dominated by the scoped bypasses.

### 5.6 Evidence, stated separately from the recommendation

The evidence is:

1. **No external blocker remains.** Shen–Chen–Wu is unopened, but irrelevant
   to the scoped proof; the `2m` paper is opened but likewise unnecessary.
2. **The consumption is narrower than first expected.** Proposition 7 is used
   once, at the direct-product opening of Proposition E, and only at an odd
   prime at least `7` in the actual chain. Case A, order 8, the `2^a3^b`
   analyses, and all even endgames are outside scope.
3. **The proof need not be verbatim.** The normalization reduction in §3.9
   removes the printed proof's hardest reassembly branch. This is a genuine
   cost reduction discovered by re-extracting the equality half, not a change
   in the mathematical target.
4. **The reuse surface is unusually strong.** Proposition D at `q > 3`, T4,
   Lemma 2.5 with equality propagation, Proposition 2.2's assembled chain,
   strong Bertrand, AAI with equality-iff-central, the small-index Sylow
   machinery, the coprime-action identities, the prime-power coset count, the
   strict semidirect certificates, and the complete `q = 3` equality proof are
   already machine-checked.
5. **The remaining cost is real and mostly structural.** It is concentrated in
   equality induction, quotient interfaces, direct-product/tail reassembly,
   characteristic-subgroup lifting, extremal-shape packaging, and certificate
   strictness. The normalized-route estimate is 2800–4700 lines, with a
   planning envelope of 3200–5200 after the gt-brief-07 calibration.
6. **The mathematical risk is low but the integration risk is not.** There is
   no known missing theorem after the bypasses and no analytic input. The
   risks are mathlib impedance in the order-`q²` endpoint, type-level product
   reassociation, coprime-factorial bookkeeping, and refactoring strict
   contradiction proofs into positive equality-facing interfaces.
7. **The printed sources have only minor defects in this part.** The `p₁/q₁`
   notation slip and the citation of Proposition 2.2(1) where part (2) is
   required are visible typos; the intended comparison is present and correct.
   No comparison in the scoped route failed after reconstruction.
8. **The payoff is narrow.** In the exact terms required by the brief: none of
   this is consumed by Corollary 2 or by any result of the project paper; it
   would complete the formalised content of [4] and [5], and it would change
   the formal-verification section of the paper only by removing the sentence
   that the `q > 3` and [4] equality classifications are not formalised.

### 5.7 Recommendation

**Recommendation: do not schedule this as the next proof brief on mission
grounds.** The mission payoff is too narrow to justify a 3200–5200-line
planning envelope ahead of work that changes the project paper itself. The
extraction should stand as the costing record.

If the track nevertheless elects HLM completeness as a goal in its own right,
then the correct decision is **proceed unconditionally, in two briefs, in the
order costed above**:

1. first the scoped odd Proposition-7 equality classification;
2. then Proposition E at `q > 3` by the normalization-isolation route, followed
   by Theorem A(2)'s equality half and Corollary B equality.

Do **not** proceed by conditionalising Shen–Chen–Wu or the `2m` maximality
lemma; neither is needed. Do **not** formalise the printed proofs verbatim;
in particular, do not pay for the successful non-cyclic-quotient tail
absorption in Proposition E or for the external-semidirect construction behind
Lemma 2.7. A conditional full Proposition-E assembly is technically possible
and honest under the repository's named-input discipline, but it is not the
recommended course: the input it would conditionalise is exactly the first
brief of the unconditional route, so it buys little except a premature public
endpoint.

The conditional priority judgment is therefore explicit: **defer by default;
if completeness is chosen, use the two-brief unconditional normalization
route.**
