# The Chen bridge: obligations, interfaces, and the machine-checked map

Brief 48 workstream document. This file is the audit and design artifact for the
bridge between the project's unconditional machinery (Briefs 44/45/47) and the
analytic inputs of a Chen-type theorem. **No analytic estimate is proved here; no
Chen-type theorem is claimed; the conditional/unconditional distinction is
load-bearing throughout.**

**Sources read for this document** (all opened and read during Brief 48, none from
memory or secondary summary alone):

- **[MS2017]** K. Matomäki and X. Shao, *Vinogradov's three primes theorem with
  almost twin primes*, Compositio 153 (2017), 1220–1256; arXiv:1512.03213 —
  re-read fresh: Hypothesis 6.3, Theorem 6.4, and the whole of Appendix A
  (pages 15–16 and 29–33 of the arXiv PDF).
- **[Iwaniec1980]** H. Iwaniec, *A new form of the error term in the linear
  sieve*, Acta Arith. 37 (1980), 307–320 — read from the publisher scan
  (bibliotekanauki.pl, CC-BY), all eight scanned spreads.
- **[FI2010]** J. Friedlander and H. Iwaniec, *Opera de cribro*, AMS Colloquium
  57, 2010, chapter 12 — the AMS edition is paywalled; read through Google
  Books snippet view (the search-index extracts of pages 252–257, including
  Definition 12.1 and equation (12.90)) cross-checked against the verbatim
  restatement of Theorems 12.19/12.20 in [MS2017] Lemma A.1. **This is a
  documented partial access: the snippets establish the definitions and the
  factorization lemma but not every line of the theorems' hypotheses; where a
  fidelity point rests on snippet evidence it is flagged as such.**

## 1. The obligation decomposition

### 1.1 What `ChenWeightedSieveInput` actually bundles

The existing input (`ConditionalChen.lean`, Brief 44) is:

```
∃ z y : ℕ → ℕ,  (∀ x, z x ≤ y x) ∧ (∀ᶠ x, 2x+1 < z x · (y x)³) ∧ (z → ∞) ∧
  ∀ᶠ x, (chenExceptions x (z x) (y x)).card < chenWeightedSum x (z x) (y x)
```

One opaque positivity comparison. In the literature — re-read, not remembered —
this single comparison is the concatenation of every analytic and combinatorial
step of [MS2017] Appendix A. Decomposed, a proof of it must discharge the
following distinct obligations. For each: the moduli, the ranges, the level of
distribution, and exactly where well-factorability enters.

**O1 — The linear sieve lower bound for the main sifted sum (the sieve core).**
The quantity `S(A, z)` with `A` the sequence of values `L₂(n)` weighted by
`ωₙ·1_{L₁(n) prime}` — for the Sophie Germain instance, the values `2p+1` with
`p` prime — at sifting level `z = x^{1/10}` must be lower-bounded by
`X·V(z)·(f(s) − o(1))` minus a remainder. The sieve parameter is
`s = log D / log z` with distribution level `D = x^{1/2−ε}`, hence
`s = 5 − 10ε` ([MS2017] §A.3). **Where well-factorability enters**: the
remainder of the linear sieve in the needed form is not the classical
`Σ_{d<D, d|P(z)} |r(A,d)|` but the Iwaniec form
`Σ_{l<L(ε)} Σ_{d|P(z)} λ±_l(d) r(A,d)` with `λ±_l` well-factorable of level `D`
and `L(ε) = e^{1/ε³}` ([MS2017] Lemma A.1, citing [FI2010] Thms 12.19/12.20;
primary source [Iwaniec1980] Theorem 1). This is the **largest single missing
piece everywhere** — the machine does not exist in this project, and (Brief 46)
the external formalization covers only the classical-remainder form.

**O2 — The distribution input for the sifted sequence (the analytic rock).**
Applying O1 requires control of the remainder terms `r(A, d) = |A_d| − g₁(d)/d·X`.
The exact nature of the condition, verified: `m = 2p+1 ≡ 0 (mod d)` is the
condition `p ≡ −2⁻¹ (mod d)` on the **prime** `p` — for odd squarefree `d`
coprime to the shift determinant, exactly one residue class modulo `d`.
Therefore `|A_d|` counts **primes in an arithmetic progression**,
`π(x; d, a)`-type, and the main term is `π(x)/φ(d)`-shaped — the dimension-1
density `g₁(d)/d` with `g₁` multiplicative, `g₁(p) = p/(p−1)`-shaped at primes
not dividing the determinant ([MS2017] §A.3 exact formula:
`g₁(d) = d·φ(u₁)/φ(u₁d)` for `(d, u₂(u₂v₁−u₁v₂)) = 1`, else `0`).
**Why the tier-1 shortcut cannot apply**: in the Brun machine of Briefs 45/47
the sifted sequence is the integers `n ≤ x`, which are *exactly*
equidistributed in arithmetic progressions — `#{n ≤ x : d|n} = ⌊x/d⌋` with
error `< 1`, no analytic input at all. Here the underlying sequence is indexed
by primes, and its equidistribution across residue classes modulo `d`, *on
average over* `d < x^{1/2−ε}`, weighted by well-factorable coefficients, is
precisely the Bombieri–Vinogradov-type input — deep analytic number theory.
**Moduli**: squarefree `d | P(z)`, so all prime factors below `x^{1/10}`;
**level**: `D = x^{1/2−ε}` (the convolution-weighted level, not the pointwise
level); **uniformity**: the estimate must hold with the well-factorable weight
`λ` of Hypothesis 6.3(1) — both for `λ` itself well-factorable of level
`x^{1/2−ε}` *and* for the convolution forms `1_{p∈[P,P')} ∗ λ'` with `λ'`
well-factorable of level `x^{1/2−ε}/P`, `P ∈ [x^{1/10}, x^{1/3−ε}]` — the
second shape is what the correction sum S2 consumes.

**O3 — The switched correction sums T1, T2 (the type-II content).**
The triple-product correction terms of Chen's weight are not estimated directly
— they are **switched**: for `j ∈ {1,2}`, `Tj` counts values `L₁(n)` (primes,
for our instance) such that `L₂(n) ∈ B_j`, where `B₁`, `B₂` are the
three-prime-factor ranges of Hypothesis 6.3(2) (`B₁`: `p₁ ∈ [x^{1/10},
x^{1/3−ε})`, `p₂ ∈ [x^{1/3−ε}, (L₂(2x)/p₁)^{1/2}]`, `p₃ ≥ x^{1/10}`; `B₂`: both
`p₁, p₂ ≥ x^{1/3−ε}`). The switched sequence is then sieved with sifting level
`x^{1/6}` — note, a *different* level than the main sieve — giving sieve
parameter `s = 3 − 6ε`, and upper-bounded by the linear sieve **upper** bound
`F(3−6ε)` ([MS2017] §A.4). **Where well-factorability enters**: the same
well-factorable remainder form, now applied to the switched sequence. **The
distribution input it consumes**: Hypothesis 6.3(2) — the distribution of the
*almost-prime values* `L₂(n) ∈ B_j` in arithmetic progressions modulo `d | P(x^{1/6})`
— a type-II/bilinear estimate, strictly harder than O2 in kind: it is not a
primes-in-APs statement at all but a bilinear-form distribution statement, plus
Hypothesis 6.3(3) (the non-concentration of `ω` in `B_j`, which for `ω = 1` is
the count (6.3), itself a prime-number-theorem-scale asymptotic).

**O4 — The exception count (the elementary obligation).**
The weighted parenthesis is positive only if `m = P₂` or `p² | m` for some
`x^{1/10} ≤ p < x^{1/3−ε}` ([MS2017] §A.2, verbatim). The exceptions of the
latter type are asserted `O(x^{0.9})` in one sentence with no proof in the
paper. **Moduli**: squares of primes in `[z, y)`; **ranges**: `m` in the sifted
support; **no distribution input whatsoever** — see §4, where this obligation
is verified on paper as elementary and is this brief's one unconditional
theorem target.

**O5 — The finite combinatorics (already machine-checked).**
The weighting device itself (positive weight + no small factors + squarefree
in `[z,y)` ⟹ `P₂`), the assembly comparison (weighted sum exceeding exception
count forces a positive-weight non-exception), the numerology `N < z·y³`.
These are Brief 44's `ChenWeight.lean`/`ConditionalChen.lean`, proved. The
final numerology `f(5) − ½∫F − (3/5)F(3)·(½δ(B₁) + δ(B₂)) > 0` ([MS2017] §A.5,
citing [HR1974] ch. 11) is a computation about the sieve functions — a further
elementary-but-heavy obligation the literature discharges by citation.

### 1.2 The shape of the decomposition

O1 is a *sieve machine* obligation; O2/O3 are *distribution* obligations; O4 is
*finite counting*; O5 is *done*. The decisive structural fact for the
stratification (§3): **O2/O3 do not connect to the weighted sum directly —
they connect only through O1**. The linear sieve machine is the connective
tissue: it is what turns distribution-level information into sieve-output-level
bounds. Its absence is therefore not one missing piece among others — it is the
missing span through which every analytic input must pass.

## 2. The literature comparison — implication analysis

The question, answered by analysis rather than adjectives: what is the exact
relationship between the published [MS2017] Theorem 6.4 and the project's
`ChenWeightedSieveInput`?

### 2.1 The two statements, side by side

**Theorem 6.4** (re-read, verbatim shape): there exist `δ₀, ε, x₀ > 0` such
that for any non-negative `(ωₙ)`, any admissible pair `L = {L₁, L₂}` with
coefficients `1 ≤ uᵢ, vᵢ ≤ x^{o(1)}` satisfying Hypothesis 6.3, and `x ≥ x₀`:

```
∑_{x ≤ n < 2x, L₁(n)∈P, L₂(n)=P₂, q|L₂(n) ⟹ q ≥ x^{1/10}} ωₙ
    ≥ δ₀·𝔖(ℒ)/(log x)² · ∑_{x ≤ n < 2x} ωₙ − O(x^{0.9} max ωₙ)
```

**The input** (verbatim shape, §1.1): existence of parameter functions `z, y`
with the numerology `2x+1 < z·y³` eventually and the eventual strict comparison
`exceptions < weightedSum`, for the *direct* sequence values `2p+1`, `p ≤ x`.

### 2.2 Material differences, enumerated

1. **The quantity compared.** Theorem 6.4 is a statement about the *output*:
   the weighted count of `n` with `L₂(n)` already a rough `P₂`. The input is a
   statement about the *internal mechanism*: Chen's weighted sum compared to
   the squarefull-exception count, before the combinatorial conclusion is
   drawn. The theorem statement nowhere exposes the weighted sum. What the
   theorem's **proof** (Appendix A) establishes is precisely the mechanism
   comparison: `S ≫ 𝔖(ℒ)/(log x)²·Σωₙ` (positive scale `x/(log x)²` for
   `ω = 1`) while the exceptions are `O(x^{0.9})` — the comparison the input
   abstracts. **The input is therefore a faithful abstraction of the proof's
   internal comparison, not of the theorem's statement.**
2. **The domain.** Theorem 6.4 is dyadic (`x ≤ n < 2x`) and — for the Sophie
   Germain instance — is applied through the shifted pair `{n+1, 2n+3}` (the
   shift forced by the stated constraint `1 ≤ vᵢ`; the route document §2.2
   verified `v₁` enters only through the determinant `u₂v₁ − u₁v₂ ≠ 0`). The
   input is stated directly over primes `p ≤ x` in `[1, x]`. The shift is
   mathematically inessential (writing `p = n+1`, the shifted dyadic sum *is*
   over primes in a dyadic range), but it is a real transformation: passing
   between the input's `[1,x]` prime indexing and the theorem's dyadic shifted
   indexing requires the dyadic decomposition and reindexing bookkeeping, not
   zero work.
3. **The quantifier structure.** The input asserts existence of parameter
   *functions* `z(x), y(x)` with eventual properties — weaker than naming the
   literature's explicit `z = x^{1/10}`, `y = x^{1/3−ε}` but existential in
   compensation. The numerology check at the literature's values:
   `z·y³ = x^{1/10}·x^{1−3ε} = x^{1.1−3ε}`, which exceeds `2x+1` eventually
   (exponent `1.1 − 3ε > 1` for `ε < 1/30`, and the published `ε` is small) —
   **the input's numerology constraint is satisfied at the literature's
   parameters**, verified. Also `z ≤ y` (`x^{1/10} ≤ x^{1/3−ε}` eventually) and
   `z → ∞` both hold.
4. **Effectiveness.** Theorem 6.4's constants are ineffective (Siegel-zero
   obstruction — the route document §2.3 records that no explicit twin/SG
   Chen theorem exists in the literature). The input demands only the eventual
   strict inequality — consistent with ineffectivity, since the existential
   `x₀` absorbs it. No quantitative conflict.
5. **Hypothesis 6.3 is not a theorem — it is the input bundle.** Theorem 6.4
   is *conditional* on Hypothesis 6.3. For the integer sequence `ω = 1`, the
   hypothesis parts are themselves the published-but-deep inputs: part (1) is
   Bombieri–Vinogradov in well-factorable form; parts (2)–(3) are the type-II
   distribution statements the classical Chen arguments prove inline. So even
   the conditional comparison "Theorem 6.4 implies the input" inherits the full
   analytic debt — the comparison is about the *architecture*, not about
   reducing the debt.

### 2.3 The verdict

**Different — neither formulation implies the other without additional
hypotheses or transformations, and the precise relationship is this:**

- Theorem 6.4 *as stated* does not formally imply the input: its conclusion
  conceals the weighted-sum-versus-exceptions comparison inside the proof, and
  no statement-level argument recovers it (the output count could in principle
  be positive through a mechanism other than the weight comparison). What does
  imply the input is the **proof mechanism** of Appendix A — the lower bound
  `S ≫ x/(log x)²`-scale of §A.3–A.5 together with the exception count
  `O(x^{0.9})` of §A.2 — plus the shift/dyadic bookkeeping of §2.2 item 2. So
  the correct citation for the input is not "Theorem 6.4" but "the argument of
  [MS2017] Appendix A, instanced".
- The input does not imply Theorem 6.4: it is non-quantitative (no rate, no
  density factor `𝔖(ℒ)`), single-instance, and existential in its parameters —
  strictly less information in every axis except the one that matters for the
  project, namely that it is exactly the comparison the finite combinatorics
  consumes.
- In the axis the project cares about — *what remains to be formalized* — the
  input is **weaker** than the full published argument: it discards the rate,
  the singular series, the generality, and the explicit parameters. This is
  deliberate: the input is the minimal positivity comparison the assembly
  needs, no more.

**Consequence for the stratification**: because the input lives at the
proof-mechanism level, its decomposition must follow the proof's
architecture — the layers of §3 are exactly the layers of Appendix A.

## 3. The stratification design

### 3.1 The decisive architectural fact

Distribution-level hypotheses **cannot** reach the weighted sum in this project
today, because the connective tissue — the linear sieve machine — does not
exist in the project. A Bombieri–Vinogradov theorem, if it were formalized
tomorrow, would plug into nothing: there is no machine-checked artifact that
turns distribution in arithmetic progressions into lower bounds for sifted
sums. Any architecture that places "distribution estimates" adjacent to "the
Chen conclusion" in a diagram without materializing this span is papering over
the central gap. The stratification therefore makes the span a first-class,
named, visible object.

### 3.2 The layers

| Layer | Responsibility | Status in the project |
|---|---|---|
| L0 | Arithmetic sequence, local conditions, basic objects: `sgChenValues`, `sieveProduct`, the residue-class computations, admissibility | **Present** (Brief 44) |
| L1 | Elementary combinatorics and factorisation algebra: the weighting device, the exception counting, convolution rearrangements | **Partially present** (Brief 44 device; this brief adds the exception count and the interface algebra) |
| L2 | Sieve-output-level estimates and weighted Chen obligations: statements about `S(A,z)`, the weighted sum, the exception count comparison | **The re-anchored hypotheses live here** (this brief) |
| L3 | **The bridge between analytic distribution information and sieve outputs — the missing span**: the linear sieve machine with well-factorable remainder | **Absent — named as the gap** |
| L4 | Distribution-level propositions: large sieve, Siegel–Walfisz, well-factorable Bombieri–Vinogradov, type-I/II | **Absent — `Prop` catalogues only, no proofs, ever, in this brief** |

### 3.3 The exact statement shapes

Fixed before any proof is written; every cross-layer implication is either a
proved Lean theorem or a named `Prop` gap — never adjacency.

- **L4 → L3 interface (the consumption shape)**: distribution propositions are
  stated as `Prop`s parameterized by sequence, modulus range, weight system,
  and level — e.g. a well-factorable-BV proposition consumes a coefficient
  boundedness/uniformity shape matching Hypothesis 6.3(1) exactly
  (`(log x)⁻¹⁰`-scale averaged error under well-factorable weights of level
  `x^{1/2−ε}`, including the convolution forms). **No L4 proposition is ever
  hypothesized to imply an L2 conclusion directly.**
- **L3 (the span)**: a single named `Prop` family — the linear sieve with
  well-factorable remainder, in the shape of [MS2017] Lemma A.1 — declared as a
  gap, referenced on both sides: the L2 hypotheses are exactly what the span's
  conclusion would deliver, and the L4 propositions are exactly what its proof
  would consume. The gap is visible because both sides mention it.
- **L2 (the re-anchored hypotheses)**: sieve-output-level statements, each
  named for the literature piece that would discharge it: the main sifted sum
  lower bound (would follow from L3 + O2), the switched sums upper bounds
  (L3 + O3), the exception count (discharged unconditionally at L1 in this
  brief), the non-concentration counts.
- **L1**: the proved algebra — unconditional theorems.
- **The chain**: L2 hypotheses → weighted-sum positivity → Brief 44's existing
  assembly → infinitude conclusion. Every step a theorem; the hypotheses
  inspectable in the final theorem's type.

### 3.4 The acceptance discipline

A file of `Prop` definitions with a prose diagram is a catalogue, not a map.
The test applied to everything this brief builds: reading the dependency
structure of the final conditional theorem, it must be impossible to confuse
the distribution estimates (L4) with the weighted Chen inequality (L2) — the
missing L3 span must appear as an explicit hypothesis or gap declaration in the
dependency chain, not be elided.

## 4. The exception-side observation, verified on paper

### 4.1 The claim and its precise scope

The exceptions of the Chen argument, exactly as machine-checked in the
project's definitions: values `m = 2p+1` (`p` prime, `p ≤ x`) coprime to
`P(z)`, divisible by `q²` for some prime `q ∈ [z, y)`. The literature's
one-sentence assertion: their number is `O(x^{0.9})` at `z = x^{1/10}`,
`y = x^{1/3−ε}` — stated in [MS2017] §A.2 with **no proof**. The verification
below supplies the proof, on paper, with every inequality written out, and —
the substantive part — checks it against the actual exceptional set with its
precise domain.

### 4.2 The count for a fixed modulus

Fix a prime `q ≥ z`. The exceptions divisible by `q²` correspond, through the
injective parametrization `m = 2p+1 ↔ p` (`sgChenValues_card`, machine-checked),
injectively to primes `p ≤ x` with `q² | 2p+1`. Dropping primality enlarges the
count:

```
#{p ≤ x prime : q² | 2p+1} ≤ #{n ≤ x : 2n+1 ≡ 0 (mod q²)}
```

For `q` odd, `2` is invertible modulo `q²`, so the congruence `2n+1 ≡ 0` has
**exactly one** solution class `n ≡ −2⁻¹ (mod q²)`. The number of integers in
`[1, x]` in a single residue class modulo `q²` is at most `⌊x/q²⌋ + 1 ≤ x/q² + 1`.
(The even prime `q = 2` contributes zero exceptions since `2p+1` is odd — the
bound `x/4 + 1` would still apply harmlessly; in the application `z → ∞` so
`q ≥ z ≥ 3` eventually anyway.) **No prime distribution input enters — the
count is over all integers `n`, primality having been dropped.**

### 4.3 The union bound

Summing over primes `q ∈ [z, y)`, and enlarging the prime sum to all integers:

```
#exceptions ≤ Σ_{q prime ∈ [z,y)} (x/q² + 1)
            ≤ x · Σ_{n ≥ z} 1/n²  +  #{q prime ∈ [z,y)}
```

The tail comparison `Σ_{n ≥ z} 1/n² ≤ 1/z² + ∫_z^∞ dt/t² = 1/z² + 1/z ≤ 2/z`
(for `z ≥ 1`), and the prime count `< y` trivially:

```
#exceptions ≤ 2x/z + y
```

### 4.4 At the literature's parameters

`z = x^{1/10}`, `y = x^{1/3−ε}`: the bound is `2x^{9/10} + x^{1/3−ε} =
O(x^{0.9})` — **matching the paper's assertion exactly**, including the
exponent. The literature's one-sentence claim is verified.

### 4.5 The substantive check — the precise exceptional set

The verification is not merely the generic divisibility count; the following
properties of the *actual* exceptional set of the Chen argument are what make
it apply:

1. **The domain is the sifted support** — values coprime to `P(z)`. The count
   above does not use the coprimality restriction at all: it bounds a superset
   (all values `2p+1`, sifted or not). Correct direction — the actual
   exceptions are a subset.
2. **The multiplicity is one.** Each `m` in the support corresponds to exactly
   one prime `p` (injectivity machine-checked). The literature's weighted
   count with `ω = 1` is likewise multiplicity-free. No uniformity-in-weights
   issue arises.
3. **The range of `q` is the literature's exact range** `[z, y) = [x^{1/10},
   x^{1/3−ε})` — no truncation or extension needed. The union bound is finite
   and the parameter conditions used (`z ≥ 1`, primality of `q`) are exactly
   the definition's.
4. **The dyadic-versus-`[1,x]` discrepancy of §2.2 item 2 is immaterial here**:
   the count over `[1,x]` bounds the count over any dyadic subrange.

**Verdict: the obligation O4 is provable unconditionally in this brief**, in
the machine-checkable form `card (chenExceptions x z y) ≤ 2x/z + y` (integer
shapes to be fixed in WS4 — the real-valued form above is the content), with
the asymptotic `O(x^{0.9})` comparison at the literature parameters as the
separate eventual-hypothesis fact the re-anchored chain consumes.

## 5. Literature formulations of well-factorability — the WS2 fidelity basis

Established by reading; the line-by-line translation WS2 will implement.

1. **[Iwaniec1980]** — the primary source, read in full. Theorem 1: the
   remainder in the bilinear form `R^ν(A,M,N) = Σ_{l<exp(8ε^{-3})} Σ_{m<M}
   Σ_{n<N} a^ν_{m,l} b^ν_{n,l} r(A, mn)`, coefficients 1-bounded, depending at
   most on `M, N, ε`, level `D = MN`, and the constraint `mn | P(z)` may be
   imposed. The factorization property (Remark 2, eq. (14)): for `z < D^{1/2}`,
   `d | P(z)` in the support of the Rosser–Iwaniec weights, for **any** `M,N > 1`
   with `MN = D`, one can write `d = d₁d₂` with `d₁ < M`, `d₂ < N` — the
   universal quantification over decompositions of the level is the substance
   of well-factorability. Error quality `E ≪ ε + ε^{-8}e^{K+L}(log D)^{-1/3}`.
   The paper never uses the word "well-factorable" as a defined term — the
   terminology was fixed later; the content is entirely present.
2. **[FI2010] Definition 12.1** (snippet-verified, page 255): an arithmetic
   function `λ(d)` is **well-factorable of level `D ≥ 1`** if for any
   `M, N ≥ 1` with `MN = D` there are functions `α(m), β(n)` with `|α(m)| ≤ 1`,
   `|β(n)| ≤ 1` supported on `m ≤ M`, `n ≤ N` such that
   `λ(d) = Σ_{mn = d} α(m)β(n)` (equation (12.90), snippet-verified). The
   factorization lemma of page 255 ("the same argument as in Lemma 12.16 …
   every set `(D₁,…,D_r)` can be partitioned into two subsets") matches
   Iwaniec's Remark 2. Theorems 12.19/12.20 (pages 255–257) are the upper/lower
   linear sieve with the well-factorable remainder; their content as quoted in
   [MS2017] Lemma A.1 is the operative form: `L(ε) = e^{1/ε³}` coefficient
   systems, each well-factorable of level `D`.
3. **[MS2017]** — the inline definition: `λ : ℕ ∩ [1, R] → [−1, 1]`, and for
   any `S,T ≥ 1` with `ST = R`, `λ = γ ∗ δ` with 1-bounded `γ`, `δ` supported
   on `[1,S]`, `[1,T]` respectively.

**Formulation differences to be documented line-by-line in WS2** (already
visible; the translation must preserve them honestly):

- **(a)** MS explicitly requires `|λ| ≤ 1` pointwise on the whole of `[1,R]`;
  FI Definition 12.1 as snippet-verified does not visibly impose it.
  **Corrected in Brief 48a (see §8): the original analysis here — that the
  bound "does not follow from the convolution form" — was mathematically
  incorrect as reasoning.** The quantification over *all* decompositions
  includes the degenerate split `M = D`, `N = 1`; there `β` is supported on
  `[1, 1]`, the convolution collapses to `λ(d) = α(d)·β(1)`, and the pointwise
  bound follows in both formulations as written. The large-convolution
  scenario this item originally invoked (squarefree `d` with `2^{ω(d)}`
  factorizations) is real for a *given* convolution but is never realized by a
  well-factorable system, precisely because the same `λ` must also factor at
  the degenerate split. The operative difference is therefore **zero**: the
  MS form is redundant emphasis, machine-checked as
  `msWellFactorable_iff_wellFactorable`. The design decision stands
  unchanged — FI form primitive, MS strengthening a marked predicate — but
  for the corrected reason: fidelity to MS's verbatim text, not strict
  strength. The strict-support tension (strict support plus admitted
  degenerate splits would be vacuous) never arises in any source: Iwaniec
  pairs strict support with strict factors `M, N > 1`; MS/FI pair non-strict
  support with non-strict factors — the resolution is documented in §8.2.
- **(b)** Support conventions: MS `λ` lives on `[1,R]` inclusive; Iwaniec's
  remainder uses strict `m < M`, `n < N`; FI snippets show `m ≤ M`, `n ≤ N`.
  Off-by-one in the level — must be exact in Lean.
- **(c)** The number of coefficient systems: Iwaniec `exp(8ε^{-3})` vs MS/FI
  `e^{1/ε³}` — same shape, different constant in the exponent; neither is
  load-bearing for the interface but both are recorded.
- **(d)** Level versus order: in all three sources the level `D` (size of the
  factorized moduli) is the only parameter of well-factorability in the
  2-factor form; the remainder carries additionally the finite count `L(ε)` of
  coefficient systems and, in Iwaniec's original, the split `D = MN` itself.
  No source in the read set uses an "order" parameter for the binary form;
  should any `k`-fold generalization ever enter, the order is a separate
  parameter and must never be conflated with the level — the Lean naming
  enforces this by construction.

## 6. WS1 checkpoint

- [x] Obligation decomposition written: O1–O5, each with moduli, ranges,
      levels, and the exact entry point of well-factorability.
- [x] Literature comparison as implication analysis: verdict **different**,
      with the precise mechanism-level relationship documented — not adjectives.
- [x] The input's numerology verified consistent at the literature's parameters.
- [x] Stratification fixed: L0–L4 with exact statement shapes and the
      acceptance discipline.
- [x] Exception observation verified on paper at the precise exceptional set:
      **provable unconditionally**; target shape fixed.
- [x] Well-factorable formulations read in all three sources; the differences
      enumerated for WS2's line-by-line translation.

The design is fixed. Lean work may begin.

## 7. WS3 — the analytic obligations, separated (machine-checked `Prop` catalogue)

`lean/PsiQ2/SophieGermain/LowerBound/AnalyticObligations.lean` — **`Prop`
definitions only; no proof of any of them exists or was attempted.** Each is
stated at the granularity of its literature consumption, with the Sophie
Germain instance fixed exactly (shifted pair `L₁(n) = n+1`, `L₂(n) = 2n+3`,
`ω ≡ 1`, determinant `−1` hence odd moduli, `u₁ = 1`).

### 7.1 The catalogue

| Obligation | Lean name | Granularity checkpoints |
|---|---|---|
| Large sieve (additive form) | `largeSieve_obligation` | ∀ coefficient sequences in length-`N` windows; constant `(N+Q²)`; uniform in everything |
| Siegel–Walfisz | `siegelWalfisz_obligation` | **pointwise** in `q`, but only `q ≤ (log x)^A`; `li(x)/φ(q)` main term; `exp(−c√log x)` saving; ineffective constants |
| Type-I | `typeI_obligation` | trivial second coefficient; level `x^{1/2−ε}`; uniform in `α` inside `∀ x`; `(log x)⁻¹⁰` scale |
| Type-II | `typeII_obligation` | both coefficients nontrivial; edge localization `x^δ ≤ M, N`; same level/scale/uniformity |
| **Well-factorable BV (critical)** | `wellFactorableBV_obligation` | Hypothesis 6.3(1) verbatim: both coefficient shapes (pure WF of level `x^{1/2−ε}` **and** convolutions `1_{p∈[P,P')} ∗ λ'` at the exact ranges `2P ≥ P' ≥ P ∈ [x^{1/10}, x^{1/3−ε}]`); `λ` quantified **inside** `∀x`; absolute value of the **whole** weighted sum (cancellation across moduli is the content); moduli odd squarefree, no sieve-product restriction |
| Almost-prime distribution | `almostPrimeDistribution_obligation` | Hypothesis 6.3(2) verbatim: switched counts `r ∣ L₁(n)`, `L₂(n) ∈ Bⱼ` with the exact `B₁, B₂` definitions; density `φ_{L₂}(r) = φ(2r)` at the instance |
| Non-concentration | `nonConcentration_obligation` | Hypothesis 6.3(3) verbatim: `(1+c)` shape with explicit `∀ c > 0`; instance simplification `φ(2) = 1`, `Σω = x` recorded with its algebra |

### 7.2 Quantifier-structure audits (the spec's acceptance condition)

The two non-interchangeability requirements are machine-visible in the
statements:

1. **Averaged vs pointwise.** `siegelWalfisz_obligation` is pointwise in `q`
   but capped at `(log x)^A`; `wellFactorableBV_obligation` is averaged with
   well-factorable weights to level `x^{1/2−ε}`. Neither implies the other;
   the statements differ in both the modulus range and the weight structure,
   exactly as the literature requires.
2. **Weighted-remainder vs generic average.** `wellFactorableBV_obligation`'s
   absolute value encloses the entire weighted sum — cancellation across
   moduli is essential. A sum-of-absolute-values remainder would be a
   strictly stronger statement and is *not* what is declared; the type-I
   obligation (`typeI_obligation`) shows what the one-sided collapse looks
   like, making the distinction inspectable in the dependency structure.

### 7.3 Independence documentation

- **Provable independently**: `largeSieve_obligation` (pure harmonic analysis,
  no arithmetic input); `siegelWalfisz_obligation` (L-function zero-free
  regions; shares no proof dependency with the large sieve).
- **Dependent assemblies**: `typeI_obligation` in the literature reduces to
  classical averaged distribution (BV-strength); `typeII_obligation` consumes
  the large sieve plus cancellation input; `wellFactorableBV_obligation` and
  `almostPrimeDistribution_obligation` are assembled *from* type-I/type-II
  pieces plus the two engines — they depend on all four.
- `nonConcentration_obligation` is independent of the distribution
  obligations — a PNT-scale asymptotic for the `Bⱼ` ranges.

None of these is consumed at L2 directly: every one passes through the missing
L3 span, which the WS4 map names explicitly.

### 7.4 What was NOT done

No implementation of any of the five spec components was started; no proof of
any distribution estimate, large-sieve, Siegel–Walfisz, or type-II bound
appears anywhere in the brief. The file compiles with zero errors and zero
warnings at the pin — the catalogue is machine-checked as a set of
well-formed statements, which is the entire deliverable.


## 7. Final state — what was built (Workstream 4 completion record, 2026-05-17)

This section records the machine-checked end state of the brief against the
design of §§1–5, the stalls and deviations, and the cost retrospective.

### 7.1 The modules and their layers

Seven new modules under `lean/PsiQ2/SophieGermain/LowerBound/`, all compiling
at zero errors and zero warnings at the project pin. Nothing else in the
library was modified; the old `ChenWeightedSieveInput` architecture is
bit-identical.

| module | layer | lines | content |
|---|---|---|---|
| `WellFactorable.lean` | L1 | ~385 | the interface definitions (FI2010 Def 12.1 shape; MS2017 strengthening; the machine-checked trivial direction MS⟹FI) and the rearrangement algebra |
| `AnalyticObligations.lean` | L4 | ~394 | the seven analytic obligations as Lean propositions — no proofs, per the hard constraint |
| `ChenDecomposition.lean` | L1 | ~322 | the exact identity `2S = 2·S1 − S2 − T1 − 2T2` with all corrections in switched form |
| `ChenExceptionBound.lean` | L1 | 212 | **the one unconditional theorem** |
| `ChenSieveOutputChain.lean` | L2→chain | 193 | the transparent hypotheses and the machine-checked refinement |
| `ChenConsistency.lean` | audit | 180 | the consistency audit, machine-checked where elementary |
| `ChenMap.lean` | the map | 176 | the defining deliverable |

### 7.2 WS2 outcomes against the design

The interface was built as designed in §5, with two corrections made
mid-stream that the design-forward method caught before they became content:

1. **The triangle inequality goes the wrong way for bilinear control.** The
   initial sketch expanded the factorized weighted remainder by triangle
   inequality into a bilinear *bound* — but the correct mechanism, and the
   actual content of the bilinear method, is that the factorized weighted
   remainder **is itself exactly a bilinear sum** (no approximation), so
   control applies directly with cancellation in the remainder intact. The
   machine-checked `weightedRemainder_le_of_bilinear_control` is strictly
   stronger than the triangle version would have been.
2. **A vacuous interface shape was caught and removed.** An intermediate
   `WellFactorableDistributionControl` of the form `∃ bound, 0 < bound ∧ …`
   was trivially satisfiable — exactly the fake-content shape the brief
   forbids. It was replaced by the parametric `BilinearRemainderControlled`
   with the bound explicit, matching MS2017 Hypothesis 6.3(1)'s quantifier
   structure.

### 7.3 WS3 outcomes

The obligation catalogue stands as designed: seven propositions, verbatim
quantifier structure from the re-extracted Hypothesis 6.3 text (error
tolerance `(Σω)/(log x)^10`; well-factorable level `x^{1/2−ε}`;
`P ∈ [x^{1/10}, x^{1/3−ε}]`, `2P ≥ P' ≥ P`; the instance density
`φ_{L₂}(r) = φ(2r)`; coprimality `(r, u₂(u₂v₁−u₁v₂)) = 1` with `μ(r)²`
weights). The `msInB1`/`msInB2` decidable-filter synthesis needed
`Classical.propDecidable` as a local instance — recorded here as the one
technical footnote.

### 7.4 WS4.1–4.2 outcomes — the decomposition algebra and the exception bound

The decomposition algebra is machine-checked exactly as §1.1 derived it on
paper. One design correction: the triple corrections are *defined* directly
as biUnions over the sifted support (mathematically identical to the
cube-filter forms), eliminating a painful cube-membership proof obligations
— the membership characterizations are then theorems rather than definitions.

The exception bound is the brief's one unconditional theorem, and it came out
**strictly sharper than the paper shape**: the exact floor-division count
`Nat.Ioc_filter_dvd_card_eq_div` replaces the literature's `x/q² + 1` slack,
so no prime-count term survives at all —

```
chenExceptions_card_le : 2 ≤ z →
  (chenExceptions x z y).card ≤ (2x+1)/(z−1)   [in ℝ]
```

At `z = x^{1/10}` this is `≈ 2x^{0.9}` — the literature's `O(x^{0.9})` — with
every inequality machine-checked: injective parametrization `m = 2p+1 ↔ p`,
union bound over primes in `[z, y)`, enlargement to all integers (the correct
direction), finite telescoping via mathlib's `sum_Ioc_inv_sq_le_sub`. The
theorem preserves the precise domain and exceptional set of the Chen argument
— `chenExceptions x z y` itself, not a generic divisibility count — which the
spec made the substantive requirement. The stall-or-revert fallback the spec
provided was never needed.

### 7.5 WS4.3 outcomes — the re-anchored chain

The transparent sieve-output input stands as the design intended: four L2
estimates on the sifted counts themselves at the scale `x/(log x)²`, each
named for its literature piece, plus the margin comparison and the
exception-dominance numerology. The machine-checked relationship to the old
architecture came out in the clean direction:

```
chenWeightedSieveInput_of_sieveOutput :
  ChenSieveOutputInput → ChenWeightedSieveInput
```

— the transparent hypotheses are a **strict refinement**: same parameters,
same numerology, but the positivity comparison is now *derived* through the
decomposition algebra and the proved exception bound rather than asserted.
The converse does not hold — the old input cannot be decomposed — and this is
a documented non-equivalence, exactly as the spec permits. The infinitude
conclusion chains through `exists_prime_almostPrime_two_mul_add_one_of_chenInput`
unchanged: the old combinatorics was reused verbatim, as the spec required.

### 7.6 WS4.4 outcomes — the consistency audit

The audit ran as an acceptance test, not a nicety. Machine-checked:

- the exponent polytope `∃ α β : ℚ, 0 < α ∧ α < 1 ∧ α ≤ β ∧ 1 < α + 3β` is
  nonempty — **with the literature's own parameters as witness** (`α = 1/10`,
  `β = 1/3 − 1/60`), the spec's first test case passed;
- the literature numerology strictness at `ε < 1/30`;
- the margin constant constraint is satisfiable;
- the necessity direction: at nonpositive margin the dominance constraint is
  vacuous for *every* parameter choice — so the margin hypothesis is
  load-bearing for exception dominance, not decorative.

The canonical failure shape (`Q ≤ x^{1/2−ε}` vs `Q ≥ x^{1/2+δ}`) does not
occur in the pure parameter cluster. The one open item is named and standing:
`chen_exception_dominance_open_item` — the concrete-parameter asymptotic
verification of exception dominance requires chaining `log²x = o(x^{1/10})`-scale
real asymptotics into the eventually-inequality, deferred as orthogonal work.
It is an explicit blocker in the map per spec clause (e) — **not** a vacuity
risk, since the exponent arithmetic shows no arithmetic obstruction and the
asymptotic direction is the classical correct one. The machine-checked
reduction `dominance_of_open_item` shows exactly what remains to be exhibited.

### 7.7 WS4.5 outcomes — the map against its acceptance table

`ChenMap.lean` meets every row of the acceptance table with machine-checked
evidence; the table in its module header is the authoritative record. The
structural test passes: reading the type of
`exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap`, the distribution
estimates (L4) reach the conclusion only through `hgap hdist` — the gap
applied to its designated input — and the weighted Chen inequality is
downstream of the sieve-output layer alone
(`exists_prime_almostPrime_two_mul_add_one_of_L2` references nothing upstream
of L2). The missing bridge is visible in the actual dependencies, as the spec
demanded.

One honest design note: `chenL3MissingSpan` is a *named gap*, not a machine
decomposition — the spec's acceptance standard explicitly allows "proved
implication **or explicitly named gap**" for the remainder-to-sieve-output
junction, and no implication is provable in this project because the linear
sieve machine itself is absent. What the map adds beyond prose is that the
gap is *typed*: its domain is exactly the L4 bundle and its codomain exactly
the L2 input, so any future filler of the span has a machine-checkable
target signature.

### 7.8 Stalls and deviations, complete list

1. The triangle-inequality design error (§7.2.1) — caught pre-formalization.
2. The vacuous interface shape (§7.2.2) — caught pre-commit.
3. Heredoc breakage recurred on large Unicode-heavy blocks — mitigated by
   writing all large content with the write tool; no corrupted content ever
   reached the library.
4. The nat-cast shape trap (`(z − 1 : ℝ)` parsing as real subtraction) cost
   two compile iterations in WS4.2 — resolved by explicit cast conversion.
5. `filter_upwards` cannot prove `False` directly — the consistency audit's
   impossibility theorem needed the `.exists` restructure.
6. The exception-dominance asymptotic verification deferred per spec clause
   (e) — the only spec-sanctioned incompleteness, named and standing.

### 7.9 Cost retrospective

The brief cost seven Lean modules totalling roughly 1,860 lines — smaller
than Brief 45's machine, because the brief's mathematics is mostly finite
algebra and the one analytic-shaped theorem (the exception bound) is
elementary. The dominant cost was, predictably, cast-shape hygiene in the
real-valued layers — the same mechanical pain point as Briefs 45–47. The
design-forward method again produced no dead-end API explorations: the WS1
paper verification of the exception bound transferred to Lean with the exact
predicted shape, and the one genuine design error (the triangle inequality)
was caught on paper before any Lean was written. The map architecture —
gap-as-typed-junction — cost little once the stratification was fixed in WS1,
confirming that the brief's real work was the WS1 reading.

## 8. The degenerate-decomposition resolution (Brief 48a WS1, 2026-12-21)

The review finding: `WellFactorable` as formalized quantifies over *all* real
`M, N ≥ 1` with `M·N = D` — including the degenerate split `M = D, N = 1`. At
that split the witnesses are pinned: `β` supported below `N = 1` (inclusive,
non-strict support) forces `β(n) = 0` for all `n ≥ 2`, so the convolution
collapses to `λ(d) = α(d)·β(1)` for every `d ≥ 1` — whence `|λ(d)| ≤ 1`
pointwise and `λ(d) = 0` for `d > D` **follow from the primitive definition as
formalized**. This section resolves what the literature actually intends, by
re-reading the primary sources. Exact quotations; nothing from memory.

### 8.1 MS2017 — full text, definitive

The inline definition (page 15 of the paper, immediately before Hypothesis
6.3), verbatim:

> "We will need the notion of a well-factorable function of level `R` by which
> we mean a function `λ : ℕ ∩ [1, R] → [−1, 1]` such that, for any
> **`S, T ≥ 1`** with `ST = R`, we can write `λ = γ ∗ δ` with 1-bounded
> functions `γ` and `δ` supported respectively on `[1, S]` and `[1, T]`."

As written: non-strict quantification (`S, T ≥ 1` — the split `T = 1` is
admitted), non-strict support (closed intervals). At `T = 1` the pinning is
exact and the pointwise bound `|λ| ≤ 1` — which MS builds into the function's
type — is **automatic**: `λ(d) = γ(d)·δ(1)` with both factors 1-bounded. Its
explicit inclusion is therefore redundant emphasis, not an independent
requirement.

*Use-site audit* (spec item 3): the concept is used in Hypothesis 6.3(1)–(2)
and throughout Appendix A. One use-site (page 32, the `S₂` estimation) writes
"any well-factorable **bounded** function `λ`" — the extra qualifier is
consistent with emphasis, and nothing anywhere in the paper's use is
*inconsistent* with automaticity: no argument ever invokes a well-factorable
function violating the pointwise bound, and no proof step would fail if the
bound were struck from the definition as redundant. The hypothesis the
project's obligations quote is unaffected either way — it quantifies over
well-factorable `λ` universally, so a definitional weakening or strengthening
of the predicate passes through the same quantifier.

### 8.2 Iwaniec 1980 — full text, scanned and re-read

Theorem 1 (journal page 309), verbatim:

> "**Theorem 1.** Let `0 < ε < 1/3`, **`M > 1, N > 1`**, `D = MN`. If (1) and
> (2) hold then for all `2 ≤ z ≤ D^{1/2}` we have …"

with the remainder (equation (9)) summed over **`m < M`, `n < N`** — strict
support — coefficients 1-bounded. The paper never defines the term
"well-factorable" as a named concept (the terminology was fixed later, as
recorded in §5); the strictnesses here belong to the **sieve machine's
internal remainder form**, not to a definition of the coefficient property.

This resolves the strict-support tension the spec flags. The tension —
strict support plus an admitted degenerate split would force `β` supported
below `1`, hence vacuity — **never arises in any source**: Iwaniec pairs
strict support with strict factors (`M, N > 1`, degenerate excluded, coherent);
the definitional sources (MS2017, FI2010) pair non-strict support with
non-strict factors (`S, T ≥ 1` / `M, N ≥ 1`, degenerate admitted, pinning
coherent). No source pairs strict support with admitted degenerate splits.
The strict/non-strict difference at non-degenerate splits is an off-by-one in
the level, immaterial to the machine.

### 8.3 FI2010 Definition 12.1 — snippet-standard access

Direct access to the chapter is blocked (the AMS site serves a JavaScript
wall; the Google Books API was rate-limited at audit time). The evidence
stands at the standard Brief 48 established: snippet-verified quotation —
well-factorable of level `D ≥ 1` if for any **`M, N ≥ 1`** with `MN = D` there
are functions `α(m), β(n)` with `|α(m)| ≤ 1`, `|β(n)| ≤ 1` supported on
**`m ≤ M`, `n ≤ N`** with `λ(d) = Σ_{mn=d} α(m)β(n)` (equation (12.90)) — no
pointwise bound on `λ` imposed. Non-strict quantification, non-strict support:
as written, degenerate splits admitted — and unnecessary to exclude, since
the pinning makes them harmless. The absence of the pointwise bound is
*consistent* with automaticity; whether deliberate, the snippet standard
cannot say, and this caveat is recorded honestly.

### 8.4 The verdict: (A)

**Degenerate splits are admitted in the literature as written.** The verdict
rests on MS2017 — full-text, unambiguous, and decisive because it is the
source the chain actually consumes (the obligations quote Hypothesis 6.3
verbatim) — with FI2010 consistent at snippet standard and nothing anywhere
contradicting. Iwaniec's strictness is not counter-evidence: it concerns a
different object (the sieve theorem's remainder parameters), in a paper that
never defines the coefficient property. Consequently **the pointwise bound is
redundant everywhere including in MS**, and this report says so plainly. Had
the FI access standard been the only evidence the verdict would default to
(C); it is not — MS2017 alone settles the question for every use the project
makes, and the design consequence is identical under either reading: the
definitions stay as they are, and the redundancy is machine-checked and
documented.

Design consequence for WS2: **no definitional amendment**. `WellFactorable`
stands as formalized (it is faithful to the sources as written); the pinning
theorem is machine-checked; the MS strengthening is proved equivalent to the
primitive and kept as a marked predicate — the obligations quote MS verbatim,
so fidelity to the source text requires retaining it — with the redundancy
explicitly documented in both the Lean comments and this document.

### 8.5 Correction record (dated addendum, 2026-12-21)

The review catch: Brief 48's `WellFactorable.lean` file comment asserted that
the converse direction "is false in general" — that the pointwise bound does
not follow from the primitive definition — and item (a) of this document's
formulation-differences analysis reasoned the same way via the `2^{ω(d)}`
factorization count. **Both were mathematically incorrect as reasoning.** No
theorem was ever unsound — the mistake lived entirely in comments and
documentation, the deliverables of this track — but the relationship between
the primitive and strengthened predicates was misdescribed, and the design
decision's stated rationale (a strictly stronger MS form) was wrong.

The resolution is this section: the literature re-read (MS2017 full text,
Iwaniec 1980 scan, FI2010 at snippet standard), the verdict **(A)** —
degenerate splits admitted in the literature as written, the pointwise bound
redundant everywhere including MS — and the machine-checked mathematics:
`wellFactorable_degenerate_collapse`, `wellFactorable_pointwise_le_one`,
`wellFactorable_support`, `msWellFactorable_iff_wellFactorable`. Item (a)
above is corrected in place, with the correction visible rather than silent —
the track's standard practice. The error is instructive and is recorded as
such: the universal quantification over decompositions is strong enough to
constrain the pointwise behavior of the system itself, and the degenerate
case of a universal quantifier must always be checked before reasoning about
what the quantifier does not imply.

## 9. Brief 49 addendum: the exception-dominance blocker, closed (dated 2026-12-21)

The one item the consistency audit (§6 of this document, Brief 48) deferred
as an explicit blocker — the exception-dominance comparison at concrete
parameters — is **closed, unconditionally**, in `ChenDominance.lean`. What
was proved, exactly:

- `chen_exception_dominance_witnessed : chen_exception_dominance_open_item` —
  the specification is inhabited. The witness is the literature-scale
  parameter in the exact floor form `z(x) = ⌊(x:ℝ)^{1/10}⌋₊`,
  `y(x) = ⌊(x:ℝ)^{19/60}⌋₊` (`ε = 1/60`, the polytope witness of the
  consistency audit).
- The comparison is proved by **explicit inequality chaining**, not
  asymptotic machinery: the power-log ingredient is the pointwise
  `log x ≤ 30·x^{1/30}` (from `log u ≤ u − 1` at `u = x^{1/30}`, one line of
  mathematics), squared to `(log x)² ≤ 900·x^{1/15}` and chained against
  `x^{1/10} = x^{1/15}·x^{1/30}`. The threshold is visible in the proof:
  `(2700/c + 2)^{30}` for the dominance comparison at constant `c`, `48^{20}`
  for the numerology — extractible in principle, deliberately unoptimised.
  The audit's own prediction that mathlib's `isLittleO` facts would be the
  input was *not* how it closed; the explicit elementary chain was both
  sufficient and cleaner, and this correction is recorded here, visibly.
- The chain uses the exact `chenExceptions` bound — `chenExceptions_card_le`
  feeding the dominance comparison at `(2x+1)/(z−1)`, never a substitute set —
  and is consumed at the actual consumption site:
  `dominance_of_open_item` instantiates the `exception_dominance` field, and
  `chenWeightedSum_gt_exceptions_at_witness` assembles a full
  `ChenSieveOutputInput` whose **every** numerology field (parameter
  ordering, numerology `z·y³ > 2x+1` at `y = x^{19/60}`, growth,
  exception-dominance) is discharged by theorem — the hypotheses that remain
  are exactly the four analytic sieve-output estimates and the margin.
- Joint compatibility machine-checked: `z(x) ≤ y(x)` pointwise,
  `z(x) → ∞`, `2 ≤ z(x)` eventually, `2x + 1 < z(x)·y(x)³` eventually — the
  constraint system is non-vacuous at the exhibited parameters, not merely
  consistent in isolation.

**What changes in the map**: nothing about the conditional status of the
chain — the L4 distribution inputs and the L3 missing span are exactly where
they were. What sharpens is the parameter cluster: it is now entirely
unconditional, so the chain's conditional content is *only* the analytic
input, visibly. The map's row is updated in `map_exception_dominance_closed`;
this addendum is the correction-visible record, per the track's practice.
