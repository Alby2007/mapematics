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
   strict T1; the equality version is a small but real gap.]`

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
is at least `5`, so the odd-`q` case suffices. This answers the scoping part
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
(or in the consumption `q ≥ 5`), order odd, Case A vacuous, no order-`8`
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
| strict T1 needed for equality averaging | only non-strict `psiC_lower`; strict source proof opened | named arithmetic gap |
| equality averaging | `hlm_step2_averaging` is the strict-violation version, not the equality version | small adaptation gap |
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
satisfied equality `(***)`. The strict opening extraction in §1.3 gives an
element `x` with

```
[G : ⟨x⟩] < (q⁵ + 1)(q + 1)/(q⁵ + q⁴ − q³ + q)
           = (q⁵ + 1)/(q(q³ − q +1)).
```

Since

```
(q + 1) · q(q³ − q + 1) − (q⁵ + 1)
  = q⁴ − q³ + q − 1 > 0,
```

the index is `< q + 1`. The index of a subgroup of a `q`-group is a power of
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
