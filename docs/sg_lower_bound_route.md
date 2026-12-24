# The lower-bound route: from sieve survivors to almost-primes

Status: **rolling register** — the route analysis of sections 1–5 is the
Brief 44 document, written incrementally across its workstreams; the bridge
notes 4.5a onwards are appended at each subsequent brief and track what later
briefs changed. This document answers one question: *what is the shortest
mathematically credible
route from the existing Sophie Germain upper-bound infrastructure to a Chen-type
almost-prime theorem?* No lower-bound theorem is proved here or in the brief that
produces this document.

## 1. The mathematical target, stated exactly

Three increasingly difficult results, distinguished carefully:

| Tier | Statement (exact) | Mathematical status | What a Lean formalization would contribute |
| --- | --- | --- | --- |
| 1. Positive sifted count | There exist c > 0 and a collection of sieving conditions on n and 2n + 1 such that the number of n ≤ x surviving them is at least c·x/(log x)² for all large x — with no conclusion about prime or almost-prime values, only about the surviving set. | Not a named theorem in the literature in this crude form; a direct consequence of any lower-bound sieve applied to the problem (see §tier-costing). Essentially trivial once a Brun-type lower sieve for the dimension-1 setting is in hand, because integers are exactly equidistributed in arithmetic progressions. | The first positive lower-bound statement of the project: machine-checked lower sieve machinery, with everything elementary. A plausible near-term brief. |
| 2. Almost-prime infinitude | There are infinitely many primes p such that 2p + 1 has at most two prime factors counted with multiplicity (i.e. 2p + 1 = P₂). | **Theorem** — a consequence of the published weighted Chen theorem for admissible pairs of linear forms: Matomäki–Shao, Theorem 6.4 of [MS2017], applied to the pair {n + 1, 2n + 3} with constant weights (verification in §2 below). The underlying method is Chen's [Chen1973], with the classical self-contained accounts [HR1974] ch. 11, [Halberstam1975], [Nathanson1996] ch. 10. | A landmark formalization: nothing of remotely this depth in sieve theory has been machine-checked. The research question is entirely what the proof costs to formalize, not whether the result is true. |
| 3. Sophie Germain infinitude | There are infinitely many primes p such that 2p + 1 is also prime. | **Open** — and known to be beyond reach of sieve methods alone by the parity barrier (§barrier, Workstream 3). | Not a formalization target. |

The tier table's honest reading: tier 2 is a theorem of the published literature, tier 3 is
open, and tier 1 is a stepping stone whose cost is in a different class from tier 2 (§tier-costing).

## 2. Workstream 1: the central literature question — tier 2

The question: is "infinitely many primes p with 2p + 1 = P₂" a known theorem, and if so,
with what citation? Answer: **yes, with care** — but the care matters, and the details
verified below are the load-bearing ones.

### 2.1 What was opened and read

Per the source rules, every citation here was opened and read at the relevant theorem.
Web encyclopaedia entries were used for orientation only and carry no weight below.

- **[Chen1973]** J. R. Chen, *On the representation of a larger even integer as the sum of a
  prime and the product of at most two primes*, Sci. Sinica 16 (1973), 157–176. The original
  paper; Theorem I is the Goldbach instance, Theorem II the twin instance. (Not directly
  accessible in full text here; its statements are as reproduced in the primary secondary
  source [Halberstam1975], which was read in full, and in [Nathanson1996] §10.1.)
- **[Halberstam1975]** H. Halberstam, *A proof of Chen's theorem*, Astérisque 24–25 (1975),
  281–293. Read in full (Numdam open scan). Statement verified at p. 281: with a = ±1 and
  h even, the count of primes p with 0 < ap + h < x and ap + h = P₂ is at least
  0.689·∏_{p>2}(1 − (p−1)⁻²)·∏_{2<p|h}((p−1)/(p−2))·x/(log x)². The proof was read through
  its five sections (weighted sieve; lower-bound sieve contribution 2.653·(singular series
  factors)·x/log²x; the switched sum Y₀ treated by the Selberg upper sieve; transition to
  primitive characters; contour integration; the large sieve).
- **[HR1974]** H. Halberstam and H.-E. Richert, *Sieve Methods*, Academic Press 1974 (LMS
  Monographs 4; Dover reprint 2011). Table of contents verified: ch. 8 the linear sieve;
  ch. 9 a weighted sieve, the linear case (§9.2 application to prime twins and Goldbach;
  §9.5/§9.6 almost-primes representable by irreducible polynomials F(n) resp. F(p));
  ch. 10 weighted sieves in general; ch. 11 Chen's theorem (the numerology of the weighted
  count is here — cited by [MS2017] for exactly that).
- **[Nathanson1996]** M. B. Nathanson, *Additive Number Theory: The Classical Bases*, GTM
  164, Springer 1996. Structure verified: ch. 9 (pp. 231–270) the linear sieve, ending in the
  Jurkat–Richert theorem (Thm 9.7) and the differential-difference equations for F, f;
  ch. 10 (pp. 271–298) Chen's theorem **for the Goldbach instance** — Theorem 10.1:
  r(N) ≫ 𝔖(N)·N/(log N)² with the Goldbach singular series. Section 10.7 is "A bilinear form
  inequality", used in §10.6 for the upper bound of the switched sieve sum S(B, P, y).
  The two stated ingredients of the chapter are the Jurkat–Richert theorem and the
  Bombieri–Vinogradov theorem.
- **[MS2017]** K. Matomäki and X. Shao, *Vinogradov's three primes theorem with almost twin
  primes*, Compositio Mathematica 153 (2017), no. 6, 1220–1256; arXiv:1512.03213. Read at:
  Theorem 6.4 (the weighted Chen theorem for admissible pairs), Hypothesis 6.3, and the whole
  of Appendix A (the proof, "essentially Chen's sieving device written in general terms"),
  including the final numerology check citing [HR1974] ch. 11. Theorem numbering as in the
  published version; verified in the arXiv PDF, where Theorem 6.4 sits in §6.
- **[BJS2025]** M. Bordignon, D. R. Johnston, V. Starichkova, *An explicit version of Chen's
  theorem and the linear sieve*, arXiv:2207.09452 (to appear in Int. J. Number Theory).
  Abstract verified: every even integer larger than exp(exp(32.7)) is a sum of a prime and a
  product of at most two primes — the **Goldbach** instance, explicit and effective; the
  proof follows Nathanson's framework with care for Siegel zeros, and includes an explicit
  linear sieve. **No explicit twin or Sophie Germain instance was found anywhere in the
  literature** — see §2.4.
- **[Richert1969]** H.-E. Richert, *Selberg's sieve with weights*, Mathematika 16 (1969),
  1–22. The pre-Chen weighted sieve; gives, for irreducible degree-g polynomials, infinitely
  many almost-prime values with factor count growing in g — superseded for linear forms by
  Chen's P₂. (Bibliographic data verified; the paper itself is paywalled and was not read.
  It is cited here only as background, not for any load-bearing claim.)
- **[Iwaniec1980]** H. Iwaniec, *A new form of the error term in the linear sieve*, Acta
  Arith. 37 (1980), 307–320. The well-factorable form of the linear sieve remainder —
  the form in which [MS2017] Lemma A.1 states the sieve, citing [FI2010] Theorems 12.19/12.20.
- **[FI2010]** J. Friedlander and H. Iwaniec, *Opera de cribro*, AMS Colloquium 57, 2010.
  Cited by [MS2017] for the linear sieve with well-factorable error (Thms 12.19/12.20) and by
  the wider literature for the type-II input ([IK2004] Thm 17.4 is Iwaniec–Kowalski).

### 2.2 The theorem that covers the Sophie Germain instance

**[MS2017], Theorem 6.4** — read at the statement. There exist positive constants δ₀, ε, x₀
such that: for any non-negative weight sequence (ωₙ), any admissible pair ℒ = {L₁, L₂} of
linear forms Lᵢ(n) = uᵢn + vᵢ with 1 ≤ uᵢ, vᵢ ≤ x^{o(1)} satisfying Hypothesis 6.3,

  ∑_{x ≤ n < 2x, L₁(n) prime, L₂(n) = P₂, primes q | L₂(n) ⇒ q ≥ x^{1/10}} ωₙ
      ≥ δ₀·𝔖(ℒ)/(log x)² · ∑_{x ≤ n < 2x} ωₙ − O(x^{0.9} max ωₙ).

**The instance.** Apply with ωₙ = 1 and the pair L₁(n) = n + 1, L₂(n) = 2n + 3:

- Admissibility, verified: for q = 2, take n even — then n + 1 ≡ 1 and 2n + 3 ≡ 1 (mod 2);
  for odd q, the classes n ≡ −1 and n ≡ −3·2⁻¹ (mod q) are at most two of q ≥ 3 classes, so
  some class avoids both. The pair is admissible.
- Coefficients: u₁ = v₁ = 1, u₂ = 2, v₂ = 3 — all in [1, x^{o(1)}] as required.
- The conclusion: positive-density-in-the-sieve-sense n with n + 1 prime and
  2n + 3 = 2(n + 1) + 1 a P₂ whose prime factors are all ≥ x^{1/10}. Writing p = n + 1:
  **infinitely many primes p with 2p + 1 a P₂, all of whose prime factors exceed p^{1/10}
  (asymptotically)** — exactly the folklore "Chen theorem for Sophie Germain primes",
  with the factor scale the secondary sources report.

Two honest caveats, both verified rather than assumed:

1. **Why the shift is needed.** The natural pair {n, 2n + 1} has v₁ = 0, violating the
   stated constraint 1 ≤ vᵢ of Theorem 6.4. (Indeed even the classical twin pair {n, n + 2}
   has v₁ = 0, so the constraint excludes the motivating case as literally written — strong
   evidence it is a technical convenience of the weighted generalization, not a mathematical
   necessity. Appendix A's proof was checked: v₁ enters only through the determinant
   u₂v₁ − u₁v₂ ≠ 0, not through any positivity requirement.) The shifted pair {n + 1, 2n + 3}
   satisfies every stated hypothesis exactly, so no repair is needed — but any formalization
   should note that the literature applies the theorem through this shift.
2. **Hypothesis 6.3 is not a citation — it is a bundle.** For ωₙ = 1, Hypothesis 6.3(1) is
   the well-distribution of primes in arithmetic progressions with well-factorable weights of
   level x^{1/2−ε} — the Bombieri–Vinogradov theorem in Iwaniec's well-factorable form, a
   published theorem (embedded in the classical proofs; [Iwaniec1980] for the sieve side).
   Hypothesis 6.3(2)–(3) concern the distribution of almost-prime values 2n + 3 ∈ Bⱼ in
   arithmetic progressions and their exact counts; for the integer sequence these are proved
   inline in the classical Chen arguments (see §dependency-graph) through type-II/bilinear
   information and the large sieve — not by citing Bombieri–Vinogradov alone. The precise
   reduction is Workstream 3's business; what matters here is that tier 2 does not rest on
   any unproved hypothesis in the integer case.

### 2.3 Earlier and parallel literature

- The original [Chen1973] treats the Goldbach (Theorem I) and twin (Theorem II) instances
  only. [Halberstam1975], read in full, states the theorem for a = ±1, h even — under which
  the Sophie Germain form 2p + 1 falls in neither case (a = 2, h = 1 fail both constraints).
  **No pre-2017 peer-reviewed source was found that states the exact Sophie Germain instance;
  the result is a folklore consequence of the method, first covered by a published general
  theorem in [MS2017].** The survey should be precise about this: the theorem is real, but
  the citation chain is indirect.
- The modern continuation for polynomial values at prime arguments (Irving's double sieve;
  Kao's survey arXiv:1606.03505) confirms the community's understanding that "Chen showed
  f(p) is infinitely often a P₂-number for degree 1" — a loose but accurate-in-spirit summary
  of exactly the gap the shift in §2.2 repairs.
- Beyond P₂: **nothing**. For the twin instance and for any binary linear form pair, P₂ is
  the best factor count known unconditionally; the parity barrier (§barrier) is the reason.
  Two Zenodo preprints (December 2026) claim P₃/P₄-type results for 2p + 1 with roughness
  conditions (all prime factors large) — they describe themselves as "written proof,
  AI-reviewed, not formalized in Lean; no human peer review". **Per the source rules they are
  flagged here as unreviewed and carry no weight**; their roughness direction (more factors,
  all large) is anyway orthogonal to the factor-count direction.
- Explicit versions: [BJS2025] and the GRH-conditional improvement (Bordignon–Starichkova,
  Ramanujan J. 2024, exp(exp(15.85))) are both **Goldbach-only**. No explicit twin or
  Sophie Germain Chen theorem exists in the literature — the Siegel-zero obstruction that
  makes the classical proofs ineffective is unresolved in those instances. This matters to
  the project only as context: an infinitude theorem needs no constants, but the absence of
  explicit versions is a warning about how ineffective the inputs are.

### 2.4 Tier table conclusion for Workstream 1

Tier 2 is a theorem of the published literature, with the citation chain and the exact
instance-verification of §2.2. The research question for this project is entirely what the
proof costs to formalize — and that question is the subject of the dependency graph and the
missing-input list below.

## 3. Workstream 2: reuse audit of the existing project

A formal inventory of what the upper-bound project contributes to the lower-bound
direction. The direction of the inequalities matters throughout; nothing here is
assumed to transfer without a reason. The eight required questions, answered
explicitly.

### 3.1 Local admissibility and the exact local factors at 2 and 3

**Question**: do the same local densities g(q) appear in the linear sieve for the
sequence {2p + 1 : p prime}, and in what form?

**Answer: no — the density function is a different, simpler one, and the exact
local factors at 2 and 3 do not transfer as results.** The upper-bound project
sifts the product n(2n + 1): two residue classes modulo each odd prime
(`sgBadResidues`, the pair {0, −2⁻¹} in `Admissibility.lean`), a dimension-2
sieve density, and the Selberg denominator analysis depends on the exact local
factors of the dimension-2 density sgH at the primes 2 and 3. The Chen sieve for
the almost-prime problem sifts only the values 2p + 1: exactly **one** residue
class modulo each odd prime q (the class p ≡ −2⁻¹ mod q making q | 2p + 1), a
dimension-1 — linear — sieve. Its density function g satisfies g(q) = q/(q − 1)
-type behaviour at primes not dividing the determinant, and the prime 2 never
enters the sieve at all (2p + 1 is odd). What genuinely transfers is the
underlying computation layer: `ZMod` residue arithmetic, the inversion of 2
modulo odd primes, the exact root-counting technique of `CRT.lean`
(root counts multiplicative over squarefree moduli), and the admissibility
verification method. These are the facts a formalization would re-prove in a
day; the polished exact-factor theorems themselves have no target in the
lower-bound sieve.

### 3.2 The coprime-to-6 and arithmetic-progression estimates

**Answer: specific to upper-bound remainder control; no direct ingredient.** The
cop6 machinery (`sgCop6Upto`, the chains 6j + 1 / 6j + 5, the linear-coefficient
sum estimates for Σ τ(m)/m over coprime-to-6 m) exists to lower-bound the
Selberg denominator of the upper-bound sieve. A lower-bound sieve has no such
denominator: its analytic work is upper bounds for remainder sums and the
asymptotics of the sieve functions F(s), f(s). The chain-decomposition
*technique* (splitting a sum over coprime-to-6 integers into explicit arithmetic
progressions) is a reusable method for elementary local computations, but the
proved estimates themselves answer questions the lower-bound direction never
asks.

### 3.3 The radical-block decomposition and the family bound

**Answer: none, plainly.** The family bound
(`truncatedSelbergDenominator_ge_family` and its closed form) is a lower bound
for a *denominator* inside an upper-bound sieve: it makes the upper bound on
πSG(x) smaller. A lower-bound sieve argument contains no object for it to bound.
The radical-block decomposition (n = 2^a 3^b m with rad costing nothing) is a
structural trick specific to that denominator's multiplicative weight sgH. No
use in the lower-bound direction was found, and the honest inventory records
none.

### 3.4 The explicit denominator bounds and covers

**Answer: benchmark only, no reuse, plainly.** Chen-type infinitude results are
purely asymptotic: big-O suffices everywhere, no explicit constant is ever
needed, and indeed the classical proofs are ineffective (Siegel zeros) — no
explicit constant exists to compete with. The project's hardest-won machinery —
the explicit piecewise covers, the cutover numerics, the ceiling optimizations —
answers a question (explicit upper bounds for all x) that the lower-bound
direction does not pose. It remains valuable as the project's identity and as a
benchmark of what machine-checked explicit sieve work looks like, but a
lower-bound brief should expect to reuse none of it.

### 3.5 The arithmetic-function infrastructure — the genuine reuse

**Answer: this is the load-bearing reusable asset.** A weighted-sieve
formalization needs, and the project already has, machine-checked:

- the `primeFactorsList` API and Ω-counting with multiplicity, including the
  exact almost-prime predicate `IsAlmostPrime k n` (see §3.8);
- `Nat.prime_of_mem_primeFactorsList`, `Nat.dvd_of_mem_primeFactorsList`,
  `Nat.prod_primeFactorsList` — the membership/divisibility/product triangle
  used in every almost-prime manipulation;
- divisor-count facts: `tau_div_eq_prod_factorization`, divisor antidiagonal
  decompositions (`disjoint_divisorsAntidiagonal_of_ne` and the box-covering
  lemmas) — the shape of argument that elementary convolutions in sieve error
  manipulation take;
- multiplicative arithmetic functions: sgH as a completely multiplicative
  `ArithmeticFunction ℝ`, including the prime-power evaluations — the exact
  machinery in which sieve density functions g(d) are defined and manipulated;
- squarefree divisor sums and the CRT multiplicativity of root counts
  (`CRT.lean`) — the local counting structure of sieve densities;
- elementary `ZMod` arithmetic for small primes, inversion of fixed integers
  modulo prime moduli, `decide`-scale finite verification;
- finset-based sifted-sum manipulation: filtering intervals by coprimality and
  congruence conditions, cardinality bounds for filtered finite sets — the
  project's entire established style, which the literature skeleton's
  `Finset`-based definitions match directly.

### 3.6 Finite combinatorial verification and the engineering

**Answer: transfers directly, essentially unchanged.** `check.sh`'s
forbidden-artifact scan, the statement fingerprints, the dependency-closure
analysis, the axiom audit — all are mathematics-agnostic infrastructure. The
finite combinatorial verification capability (kernel-checked computation on
small cases, used for residue-class counts) is exactly what the weighting
argument's finite identities need. One engineering caveat, fixed in this brief:
the forbidden-artifact scan covered only one directory level; see Workstream 4.

### 3.7 The conditional-hypothesis pattern

**Answer: confirmed — it is the right pattern, with one scaling note.**
`SGDyadic` in `ConditionalDensity.lean` is a plain `def … : Prop` with every use
explicit in the hypothesis position and confined to files named `Conditional*`.
It is never assumed, never an axiom, and the axiom audit sees nothing nonstandard.
Black-boxing Bombieri–Vinogradov and the linear-sieve bounds as named `Prop`
definitions in the same style is exactly the right mechanism: the conditional
theorems then carry their analytic debt visibly in their type signatures. The
scaling note: the inputs the lower-bound route needs are more complex than
`SGDyadic` — they are statements about sequences, levels, and sieve functions
with parameters — so the `Prop` definitions will be longer and must be written
with extreme care against the literature statements (a malformed black box is
worse than none). The pattern itself scales without modification.

### 3.8 The existing almost-prime and survivor definitions

**Answer: `IsAlmostPrime` matches the literature exactly and is reusable as-is;
`sgSurvivor` does not match the Chen sieve and must not be reused for it.**
`IsAlmostPrime k n` is `n ≠ 0 ∧ n.primeFactorsList.length ≤ k` — precisely the
literature's P_k (at most k prime factors counted with multiplicity). The
`P₂` of the Chen theorem is `IsAlmostPrime 2`. By contrast, `sgSurvivor x z n`
sifts the product n(2n + 1) — both forms at once, two classes per odd prime —
which is the upper-bound Sophie Germain sieve, not the Chen sieve: the Chen
argument sifts the sequence of values 2p + 1 (p prime) over odd primes alone,
one class per prime, and its survivor structure is a different object. The
survivor-almost-prime lemma (`survivor_almostPrime`) is structurally related to
but much cruder than Chen's weighting device; the weighting inequality of the
Chen argument (Workstream 4) is a new formalization, not an adaptation of it.

## 4. Workstream 3: the dependency skeleton, the parity barrier, and the exact missing input

The core of the brief. The skeleton below follows the **real dependency chain of one
specific proof**: the classical Chen argument as written by Halberstam [Halberstam1975]
(read in full for this audit), cross-checked against Nathanson's self-contained account
[Nathanson1996] ch. 9–10 for the Goldbach instance and against the modern repackaging in
[MS2017] Appendix A, whose hypotheses bundle the same inputs. Where the three accounts
differ in arrangement, the difference is noted; where they agree, the node is solid.

### 4.1 The dependency graph

Nodes are numbered in dependency order; each is annotated with what it is, what it depends
on, and its formalization status. Status abbreviations: **ML** = in mathlib at the pinned
revision (tested by actual import in a scratch file — see §4.4); **PNT+** = in the
PrimeNumberTheoremAnd project or its satellite repositories; **PROJ** = in this project;
**INPROG** = formalization underway in the Lean ecosystem; **NONE** = in no proof assistant
anywhere, as far as this audit could determine; **ELEM** = not present but elementary,
within the project's demonstrated capability.

**Layer A — finite combinatorics and elementary local facts (no analytic input)**

- **A1. Chen's weighting device.** The weighted count: sum over m coprime to P(x^{1/10})
  of a_m·(1 − ½·[indicator sums over factorizations]). The key lemma is pure finite
  combinatorics: the weight is positive only when m has at most two prime factors (the
  O(x^{0.9}) exceptional squarefull cases being negligible). Depends on: nothing.
  Status: **ELEM** — exactly the kind of statement this project proves completely now;
  it is the Workstream 4 deliverable.
- **A2. The sieve decomposition.** Rewriting the weighted count as
  S = S₁ − ½S₂ − ½T₁ − T₂ with the sifted sums S(A, z), S(A_p, z) and the triple-product
  sums. Depends on: A1, notation. Status: **ELEM** — finite rearrangement.
- **A3. Buchstab's identity and sieve bookkeeping.** S(A, z) recursion, the convolution
  structure of the remainder. Depends on: nothing beyond finite sums. Status: **ELEM**.
- **A4. Local densities and the singular series.** The multiplicative density function
  g(d), the product V(z) = ∏(1 − g(p)/p), the singular series of the pair of forms, the
  admissibility condition. Depends on: elementary arithmetic. Status: partially **PROJ**
  (root-counting CRT machinery, ZMod local computations — but for the dimension-2 density,
  see §3.1); the dimension-1 versions are **ELEM**.

**Layer B — the sieve machine (combinatorial-analytic, self-contained)**

- **B1. The linear sieve of dimension κ = 1.** Jurkat–Richert or Rosser–Iwaniec: for a
  sequence with the dimension-1 density hypothesis and a remainder-level hypothesis,
  X·V(z)·(f(s) − o(1)) − remainder ≤ S(A, z) ≤ X·V(z)·(F(s) + o(1)) + remainder, with
  s = log D/log z. Internally: the sieve functions F(s), f(s) as the continuous solutions
  of the differential–delay system (sF(s) = 2e^γ for 1 ≤ s ≤ 3, sf(s) = 0 for s ≤ 2,
  (sF)' = f(s − 1), (sf)' = F(s − 1) beyond); the combinatorial sieve construction
  (iterated Buchstab); the approximate identity for the leading terms; the analysis of
  convergence. Depends on: Layer A bookkeeping, real analysis of moderate depth.
  Status: **NONE** — in no proof assistant anywhere; mathlib has no sieve theory of any
  kind beyond the project's own upper-bound Selberg framework (verified by grep and by
  the absence of any candidate module; the only "sieve" in mathlib is the unrelated
  Grothendieck-topology notion). **PROJ** note: the project's Selberg upper sieve is the
  Λ²-method — a different machine, inherently upper-bound, not a stepping stone to the
  linear sieve except in the most general sieve-theoretic vocabulary.
- **B2. The well-factorable remainder refinement** (Iwaniec [Iwaniec1980]). The remainder
  in B1 as a sum over well-factorable coefficient functions of level D — the form in which
  the distribution inputs can be applied at level 1/2 with the exponents the Chen
  numerology needs. Depends on: B1. Status: **NONE**; the modern statements are
  [FI2010] Theorems 12.19/12.20.

**Layer C — the analytic inputs (the deep rock)**

- **C1. Bombieri–Vinogradov, in the well-factorable form.** For each A: summed over
  q ≤ x^{1/2}/(log x)^{A+3}, the maximal deviation of primes in progressions is
  O_A(x/(log x)^A). The real proof chain: Vaughan's identity Λ = Λ♯ + Λ♭ + Λ≤U;
  type I sums by Abel summation (elementary); type II sums reduced to character sums and
  bounded through the large sieve mean-value estimate; Siegel–Walfisz for small moduli.
  The well-factorable refinement is a structural feature of the same proof. Depends on:
  C3, C4, plus complex-analytic infrastructure. Status: **INPROG** — the Lean ecosystem
  effort (Mellendijk's lean-bombieri-vinogradov, the BV chapter of the PNT+ blueprint)
  has Vaughan's identity formalized (`Lambda_decomp`), the small-primes and type I
  pieces essentially done, type II reduction to character sums in progress — **and even
  in its target state it takes Siegel–Walfisz and the large sieve inequality as axioms**
  (its Assumptions 2 and 3, read directly). In mathlib proper: nothing of BV (verified).
- **C2. Type-II distribution of the switched almost-prime sequences.** The input the
  triple-product sums need after the role-reversal: distribution in arithmetic
  progressions of integers n with 2n + 3 a product of two or three primes in specified
  dyadic ranges, with well-factorable weights. In the classical proof this is not a
  citation but a re-entry into the same large-sieve machinery as C1 — Halberstam's
  sections 3–5, read in full: the switched sum Y₀ is treated by the Selberg upper sieve,
  the error becomes a bilinear character sum, factored as F(s,χ)G(s,χ), and bounded by
  contour integration and the large sieve; Nathanson's §10.7 bilinear form inequality is
  the same ingredient in his arrangement. Depends on: C3, C4. Status: **NONE** as a
  standalone input; partially inside the **INPROG** type-II work of the BV effort.
- **C3. The large sieve inequality.** The mean-value estimate for character sums,
  in the multiplicative form summed over primitive characters to moduli q ≤ Q.
  Depends on: analytic machinery (duality/exponential sums or the Montgomery–Vaughan
  approach). Status: **NONE** — no proof assistant has it; mathlib has nothing of the
  kind (verified); even the in-progress BV formalization takes it as an axiom.
- **C4. Siegel–Walfisz.** ψ(x; q, a) = x/φ(q) + O_A(x/(log x)^A) uniformly for
  q ≤ (log x)^C — the quantitative uniform prime number theorem in progressions for small
  moduli, with the ineffective constant. Its proof needs the zero-free region for
  Dirichlet L-functions and the Siegel zero analysis. Depends on: Dirichlet L-function
  theory at quantitative depth. Status: **NONE** — mathlib has the *qualitative* PNT in
  arithmetic progressions (`Nat.isEquivalent_card_prime_modEq`, verified by compilation)
  and the nonvanishing/continuation theory of Dirichlet L-functions, but no zero-free
  regions, no zero-density machinery, no quantitative error terms in any uniformity.
  Even the in-progress BV formalization takes Siegel–Walfisz as an axiom.
- **C5. Supporting complex analysis.** Contour integration and Perron-type formulas
  (present in mathlib and sharpened in PNT+), primitive character theory and Gauss sums
  (partially in mathlib: `DirichletCharacter`, orthogonality, some Gauss sum machinery),
  Dirichlet L-functions with continuation and nonvanishing (**ML**, qualitative).
  Status: partially **ML**/**PNT+** — the deepest quantitative layer absent.

**Layer D — the assembly**

- **D1. The numerology.** f(5) − ½∫_{1/10}^{1/3} F(5 − 10t) dt/t − (3/10)F(3)·(double
  integrals) > 0 — the strict positivity that makes the weighted count positive at level
  1/2, with the exponent choices x^{1/10}, x^{1/3−ε}, x^{1/6}. Depends on: B1's functions
  and rigorous real numerics. Status: **ELEM** in principle — the kind of rigorous
  numeric verification this project's engineering handles — but meaningless until B1 exists.
- **D2. The final assembly.** Positive weighted count ⇒ infinitely many primes p with
  2p + 1 = P₂. Depends on: everything. Status: the conditional version is the natural
  first target for the project's black-box style (Workstream 4, §5).

### 4.2 The parity barrier, written properly

Why no upper-or-lower sieve of the present kind can ever prove tier 3, and where exactly
Chen's argument sits relative to the barrier.

**The barrier.** A sieve of the present kind inputs only Type I information: the
distribution of the sequence in arithmetic progressions, on average over moduli. The
parity barrier is the theorem — or precisely calibrated heuristic, with extremal examples
due to Selberg — that Type I information alone cannot distinguish integers with an even
number of prime factors from integers with an odd number. Formally: there exist sequences
satisfying the same dimension-1 density hypothesis and the same level-of-distribution
bounds as the primes, supported entirely on integers with Ω(n) even (resp. odd). Any
estimate proved from the Type I inputs alone holds for those sequences as well; therefore
no such estimate can force the presence of primes — numbers with exactly one prime
factor — because a sequence entirely without primes meets the same hypotheses. The
sieve functions F(s), f(s) of the linear sieve are *optimal* under Type I information:
the extremal sequences attain them. This is why the linear sieve lower bound f(s) is
positive only for s > 2 yet never isolates primes.

**What Chen escapes, and at what cost.** Chen's argument does not violate the barrier —
it buys its way around it. The weighting device counts values 2p + 1 with weights that
are positive for P₂ but also positive for primes: the weighted sum includes both and
cannot tell them apart. What escapes the barrier is not the sieve but the *conclusion*:
by accepting P₂ instead of prime, the argument only needs the weighted count to be
positive, and the positivity is a numerical accident of level 1/2 — the inequality
f(5) − ½∫F − (correction terms) > 0 of D1. At any lower level of distribution the same
computation fails; this is why the level-1/2 input (Bombieri–Vinogradov) is not
incidental but essential, and why improving P₂ to P₁ — primes — would require input
orthogonal to Type I theory entirely (bilinear forms over the primes themselves,
exponential sums, or structure no sieve supplies). Tier 3 is not a matter of more effort
along this route: it is a different kind of mathematics. The one-way nature of the escape
should be stated plainly: **the method proves almost-prime infinitude and simultaneously
proves that it cannot prove prime infinitude.**

### 4.3 The transfer analysis: the sequence {2p + 1 : p prime ≤ x}

The published literature does not carry out the Sophie Germain instance in classical
language (§2.3): [MS2017] Theorem 6.4 covers it through the modern general machine. The
transfer of the classical proof to these forms must therefore be verified step by step.
What follows is the verification, with every step that needed checking flagged.

1. **The sifted sequence.** For the twin instance the classical sequence is
   {p + 2 : p prime}; for Sophie Germain it is {2p + 1 : p prime}, equivalently the values
   of L₂(n) = 2n + 3 at n + 1 prime in the shifted parameterization of §2.2. The sifting
   primes are the odd primes. Checked: no step of the classical proof uses the additive
   (shift) structure of p + 2 as opposed to the linear form 2p + 1 — the proof needs only
   the distribution properties and the density function, both of which are form-independent
   inputs. **Flagged:** this is the kind of sentence that must be re-verified line by line
   in any formalization, not trusted as prose.
2. **The density function.** For odd prime q: q | 2p + 1 for exactly one residue class of
   p mod q (the class −2⁻¹, since 2 is invertible mod q). Hence g(q)/(q) behaves as
   1/(q − 1) on average — sieve dimension κ = 1, exactly as in the twin case.
   Checked: dimension confirmed; the prime 2 never divides any value 2p + 1, so the sieve
   product runs over odd primes — same as the twin case, where the prime 2 is likewise
   absent for odd p.
3. **Differences from the twin instance, enumerated.** (i) The leading coefficient 2 means
   the sifted values lie in [1, 2x + 1] — a constant-factor rescaling, asymptotically
   invisible. (ii) The singular series constant differs in form but not in kind: for the
   twin instance the singular series involves ∏_{p>2}(1 − (p−1)⁻²); the Sophie Germain
   pair {n, 2n+1} produces the same twin prime constant — this is the well-known coincidence
   behind the Hardy–Littlewood heuristics for the two problems agreeing. **Flagged:**
   the equality of the two singular series is a local-factor computation that must be
   carried out, not asserted — the local factors differ at the level of individual primes
   and agree only in the product. (iii) The class structure modulo 2 differs in detail:
   for twins one restricts to odd p trivially; for SG the value 2p + 1 is odd for every p.
   No step of the proof distinguishes these details.
4. **The distribution inputs.** Primes in arithmetic progressions enter identically (the
   prime variable is prime in both instances); the almost-prime distribution input C2
   involves the values 2p + 1's factorizations — the same convolution structure as the
   twin case with constants shifted. **Flagged:** the switching step uses the size ranges
   of the prime factors; the rescaling by the factor 2 perturbs end-point inequalities and
   must be re-checked, though it is asymptotically immaterial.
5. **Conclusion of the transfer.** No step of the classical proof fails to transfer; the
   instance is covered in the published literature by [MS2017] Theorem 6.4 through the
   shifted pair (verified in §2.2), so the transfer need not be reconstructed from scratch
   for correctness — but it must be reconstructed for formalization, because [MS2017]'s
   proof is written in the modern weighted generality and a formalization will follow the
   concrete classical chain instead.

### 4.4 Formalization status across systems — verification log

Per the spec: tested by actual import where mathlib is concerned, never by memory.

**This project (PROJ).** No lower-bound sieve content of any kind — verified: the entire
SophieGermain track is upper-bound Selberg machinery plus elementary structure; the
`AlmostPrime.lean` file explicitly disclaims any lower-bound assertion in its header.

**mathlib at the pinned revision (ML).** Import tests run in scratch files against the
project's pinned mathlib (rev fc4f59e5, Lean v4.36.0), compiled successfully:
- `Nat.isEquivalent_primeCounting` — the prime number theorem π(x) ~ x/log x. **Present.**
- `Nat.isEquivalent_card_prime_modEq` — the PNT in arithmetic progressions,
  qualitative, no uniformity, no error terms. **Present.**
- `ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop` — the von Mangoldt
  form of the same. **Present.**
- `Nat.IsAlmostPrime` / `Nat.IsAtMostAlmostPrime` — almost-prime predicates on
  `ArithmeticFunction.cardFactors` Ω. **Present** (note: mathlib's `IsAlmostPrime k n` is
  *exactly* k factors; the at-most variant matches the literature's P_k and this project's
  own `IsAlmostPrime`).
- Dirichlet characters, orthogonality, L-series with continuation and nonvanishing:
  present qualitatively (`Mathlib.NumberTheory.LSeries.*`, `DirichletCharacter.*`).
- **Absent, verified by grep and module scan**: anything named or shaped like a sieve
  (Selberg/Brun/linear/combinatorial) in the number-theoretic sense — the only "sieve"
  modules in mathlib are Grothendieck-topology sieves; the large sieve; zero-free regions
  or zero-density estimates; Siegel–Walfisz or any uniform quantitative PNT-in-APs;
  Bombieri–Vinogradov; Vaughan's identity as a named tool.

**PrimeNumberTheoremAnd (PNT+).** Inspected via its blueprint and repository: PNT with
the classical error term by three approaches (~200k lines); PNT in APs; explicit estimates
(FKS/BKLNW/Dusart); an Iwaniec–Kowalski chapter in progress; the Bombieri–Vinogradov
chapter pointing to the satellite effort. **The BV satellite** (Mellendijk,
`lean-bombieri-vinogradov`): Vaughan's identity formalized (`Lambda_decomp`); type I sums
essentially complete; type II sums reduced to character sums with large-sieve estimates in
progress; the main theorem not yet assembled; **Siegel–Walfisz and the large sieve
inequality are axioms even in the project's target state** (its Assumptions 2 and 3, read
directly from the blueprint).

**Other proof assistants.** Isabelle/HOL: the prime number theorem in two independent
formalizations (Avigad–Donnelly–Gray–Raff 2004/2007, elementary Selberg proof;
Eberl–Paulson 2018 AFP, analytic proof) plus Mertens' theorems with explicit constants and
a substantial Dirichlet-series library — and no sieve theory of any kind. HOL Light:
Harrison's analytic PNT (2009) and Dirichlet's theorem (2010). Metamath: Carneiro's
elementary PNT. Coq: nothing beyond older elementary results. **No proof assistant, in
any system, has the linear sieve, any Brun-type sieve, the large sieve, Siegel–Walfisz,
or a completed Bombieri–Vinogradov.**

### 4.5 The exact missing input list

Ordered by the dependency graph, leafward first. Effort estimates are calibrated against
the landmarks of §4.4: the elementary PNT cost a landmark multi-person-year effort in 2004;
the analytic PNT in mathlib now rides on library infrastructure; the classical-error-term
PNT program is ~200k lines of expert Lean; the BV effort is multiple expert-years in and
unfinished. No softening: these are the honest numbers.

1. **The linear sieve, dimension 1, with well-factorable remainder** (B1 + B2). In no
   system. Roughly forty dense pages in Nathanson's self-contained account plus Iwaniec's
   refinement; the content is combinatorial-analytic — long but not deep in the way C3/C4
   are. Estimate: a focused multi-month expert effort, plausibly 15–30k lines of Lean;
   the largest single piece of work that is missing *everywhere* yet requires nothing
   analytically new. This is the natural center of gravity of the route.
2. **The large sieve inequality** (C3). In no system; axiomatic even in the BV project.
   Requires exponential-sum or duality machinery absent from mathlib. Estimate: an
   expert-scale effort in its own right, comparable to a chapter of the PNT+ program.
3. **Siegel–Walfisz** (C4). In no system; axiomatic even in the BV project. Requires
   quantitative zero-free regions for Dirichlet L-functions and the Siegel-zero analysis —
   a serious extension of the existing mathlib L-function theory into quantitative
   territory. Estimate: expert-scale, plausibly larger than the large sieve.
4. **Bombieri–Vinogradov in well-factorable form** (C1). Externally in progress modulo
   C3/C4; the well-factorable refinement is additional work beyond the main theorem even
   when that lands. Estimate: the ecosystem may deliver base BV within a small number of
   years; counting on it is a planning decision, not a fact. The well-factorable form is
   not part of the satellite project's stated target.
5. **Type-II distribution of the switched sequences** (C2). Partially inside the BV type-II
   formalization; the specific almost-prime instances are additional transfer work.
   Estimate: months-scale once C1/C3 exist, trivial before.
6. **The weighting-device combinatorics, the decomposition, the densities, the numerology**
   (A1–A4, D1). Nowhere but elementary; this brief's Workstream 4 begins them.
   Estimate: weeks-scale with the project's existing capability — the only items on this
   list in that class.

**The honest total.** The shortest mathematically credible route from here to a
machine-checked Chen-type theorem passes through: one large self-contained combinatorial
formalization (the linear sieve, missing everywhere), plus two deep analytic inputs that
even the current expert ecosystem treats as axioms (the large sieve, Siegel–Walfisz),
plus the completion of in-progress expert work outside this project (Bombieri–Vinogradov).
Measured against the landmarks, this is a **multi-year, landmark-scale program — of the
same order as the prime number theorem's own formalization history, and larger than
everything this project has done to date combined**. The conditional architecture
(Workstream 4) exists precisely so that the parts of the route this project can walk now
are walked, with the analytic debt explicit in the theorem signatures.

### 4.5a Assessment note (2026-12-21, Brief 46)

The linear-sieve layer (missing input 1 of the list above) now exists externally at full
1971 strength and was audited in `docs/sg_extern_linear_sieve.md` — kernel-verified,
faithful to the primary source, but classical-remainder-only. Every other entry of the
list is unchanged; the analytic inputs remain the rock. This note is a pointer only —
the assessments above stand until a future brief revises them deliberately.

### 4.5b Refinement note (2026-12-21, Brief 47)

The exponent-16 caveat of the Brief-45 endpoint is retired: Brief 47 machine-checked
the explicit prime-reciprocal input at leading constant exactly 1 and recovered the
classical Brun rate `c·x·(log log x)²/(log x)²` unconditionally
(`sg_brun_lower_bound_exp_two`; `docs/sg_mertens_refinement.md`). This changes nothing
about the tier-2 route — the refinement is input-internal to the tier-1 sieve and the
distribution estimates remain the rock — but the tier-1 endpoint now stands at its
classical strength. Pointer note only.

### 4.5c Bridge note (2026-12-21, Brief 48)

The monolithic `ChenWeightedSieveInput` of the conditional tier-2 chain is now
decomposed into a machine-checked map (`docs/sg_chen_bridge.md`;
`lean/PsiQ2/SophieGermain/LowerBound/ChenMap.lean`): the weighted sum connected to
named sieve quantities by exact finite algebra, the exception count bounded
unconditionally, the distribution obligations catalogued verbatim, the missing
linear-sieve span named as a typed gap through which alone the distribution layer can
reach the conclusion. Nothing about the tier-2 costing changes — the map makes visible
exactly where the cost lives, which is what the assessments above already said. The
chain remains conditional; no Chen-type theorem is claimed. Pointer note only.

### 4.5d Bridge note (2026-12-21, Brief 49)

Two additions to the picture, neither a sieve result. First, the consistency audit's
one deferred blocker — exception dominance at concrete parameters — is closed
unconditionally in `ChenDominance.lean`: the literature-scale parameters are
exhibited and the comparison proved by explicit inequality chaining with extractible
thresholds; the chain's parameter cluster is now hypothesis-free, isolating the
analytic input as the chain's only conditional content, visibly. Second, the missing
linear-sieve span is now specified at instantiation granularity in
`docs/sg_l3_transformation.md`: four separate chains documented against the
literature, the delay-differential-equation costs separated and priced, the reuse
matrix of the Brief-46 external machine resolved cell by cell (most of it survives
mathematically; the remainder-dependent inch is what Iwaniec 1980 exists to
replace), and the three-path fork costed — the decision is the reviewer's. Nothing
about the tier costing changes: the analytic inputs remain the rock, and the
specification's own verdict is that the sieve machine is finite infrastructure
whose correct role is readiness. Pointer note only.

### 4.6 Tier costing

The reviewer-supplied hypothesis, checked: **confirmed.** Tier 1 over the integers needs
only a Brun-type lower-bound sieve with trivial arithmetic-progression distribution —
integers are exactly equidistributed in progressions, so no Bombieri–Vinogradov or any
other deep distribution input enters at any point. Brun's pure sieve is elementary
combinatorics (inclusion–exclusion over truncated divisor sums with error control) of the
same genus as — and simpler than — the Selberg upper-bound machinery this project has
already formalized. The sieve dimension for the cheapest tier-1 statement (survivors of
conditions on 2n + 1 alone) is 1; the density hypotheses are elementary local facts of
the kind the project proves in a day. **Cost class: one combinatorial sieve
formalization — a plausible single brief (a candidate Brief 45), maybe two.** The honest
caveat: what tier 1 delivers is only a positive survivor count — no almost-prime content
beyond the trivial survivor structure — and its value is as the foundation stone on which
the linear sieve briefs build.

Tier 2 costs the full missing-input list of §4.5: the multi-year landmark program. Tier 3
is not costable because it is open — §4.2 is the precise statement of why no sieve route
reaches it.

**Proposed brief sequence** (each with scope and stop rules; ordering by dependency):

- **Brief A — Brun's lower sieve and the tier-1 endpoint.** **Done, as Brief 45** —
  see `docs/sg_brun_sieve.md`: the dimension-2 machine was built instead of the
  dimension-1 sketch here (the local-density reuse argument of §4.3), the tier-1
  positive survivor count is machine-checked unconditionally
  (`sg_brun_lower_bound`), and the cost retrospective in §8 of that document
  confirms the calibration below. Original scope text: Brun's pure sieve for
  dimension 1 over integers; the tier-1 positive survivor count as a machine-checked
  theorem. Stop rule: if Brun's sieve itself is not complete within the brief, the
  combinatorial lemmas land anyway as infrastructure; no analytic input is ever permitted
  to enter as a hypothesis for this tier.
- **Brief B — the linear sieve core.** Scope: the sieve functions F, f and the
  Jurkat–Richert theorem for dimension 1, as a self-contained combinatorial-analytic
  formalization. Stop rule: the remainder-level hypothesis is stated abstractly; no
  instance of it needs to be discharged.
- **Brief C — the weighting device assembly, conditionally.** Scope: A1–A4 and D1 against
  the black-boxed distribution inputs, yielding the Chen theorem in conditional form:
  *if* well-factorable level-1/2 distribution holds for the two sequences, *then* the
  Sophie Germain almost-prime infinitude. This brief is within reach once B lands — it
  is the payoff architecture of the Workstream 4 foundation.
- **Briefs D+ — the analytic debt.** Siegel–Walfisz, the large sieve, Bombieri–Vinogradov,
  the type-II instances: a multi-year program to be scheduled only when the ecosystem's
  state justifies it, possibly never in this project's frame — the conditional theorem of
  Brief C remains a permanent, honest deliverable regardless.

## 5. Where the mathematics stops, and the Workstream 4 foundation that landed

### 5.1 The plain statement, without softening

The shortest mathematically credible route from this project's infrastructure to a
Chen-type almost-prime theorem for Sophie Germain primes runs through a formalization of
the linear sieve **and** a Bombieri–Vinogradov-type distribution estimate — and
Bombieri–Vinogradov is a landmark-scale formalization effort that no proof assistant has
completed and that the one ongoing Lean attempt itself premises on Siegel–Walfisz and the
large sieve inequality as unproved assumptions (§4.4). There is no shortcut. The explicit
upper-bound machinery that constitutes this project's deepest investment — the covers, the
family bound, the remainder polynomials — does not transfer to the asymptotic lower-bound
problem at all (§3.4): it is benchmark material and engineering heritage, not reuse. The
weighted Chen theorem for the pair {n + 1, 2n + 3} is a theorem of the published
literature (§2.2), so nothing here is a research result; the only question any of this
answers is what the proof costs to machine-check, and the honest answer is: the weighting
device and the local arithmetic cost weeks, the sieve machinery costs months to a year,
and the analytic distribution inputs cost years — if they are within reach of the current
ecosystem at all, which is unverified. Tier 3 — the actual Sophie Germain conjecture — is
not merely unformalized but mathematically open, and the parity barrier (§4.2) is the
precise reason no sieve machinery of the kind formalizable along this route can ever
reach it: sieve methods with only Type I information cannot distinguish primes from
products of two primes, and Chen's device escapes the barrier only far enough to count
almost-primes, never to isolate primes.

### 5.2 What Workstream 4 actually landed in Lean

The gate was satisfied (the boundary map of §§1–4 was written first), and the foundation
was built under `lean/PsiQ2/SophieGermain/LowerBound/`, every definition and statement
citing the section it implements. What is machine-checked, with no analytic input and no
scaffolding anywhere:

1. **The sieve bookkeeping** (`Basic.lean`, §4.1 nodes A2–A3): the sieve product `P(z)`
   as a finite product, the coprimality expansion, the sifted sequence `sgChenValues x`
   of the values `2p + 1` with its injectivity count, the sifted-sum notation, and the
   identification of the literature's `P₂` with the project's existing `IsAlmostPrime 2`
   exactly as the reuse audit prescribed (§3.8).
2. **The combinatorial heart of Chen's theorem** (`ChenWeight.lean`, §4.1 node A1): the
   weighting device with both correction sums, defined exactly as in the literature, and
   the master theorem `chenWeight2_pos_length_le_two` — *positive weight, in the presence
   of the numerology `N < z·y³`, the coprimality to `P(z)`, and the squarefree-in-`[z,y)`
   condition, forces `Ω(m) ≤ 2`* — proved in full, together with the two witness
   constructions and the `w ≤ 1` bound. This is the finite fact at the exact center of
   Chen's argument, now machine-checked.
3. **The dimension-1 local density** (`LocalDensity.lean`, §4.3): the prime 2 never
   divides a sifted value; exactly one residue class per odd prime `q` makes
   `q ∣ 2n + 1` (sieve dimension `κ = 1`); the linear-uniqueness lemma behind it; and the
   admissibility of the shifted pair `{n + 1, 2n + 3}` of the literature application
   (§2.2) — all elementary, all proved.
4. **The isolation of the analytic boundary** (`ConditionalChen.lean`, §4.1 layer C):
   the black-boxed input `ChenWeightedSieveInput` as a named `Prop` in the `SGDyadic`
   pattern, and the chaining theorem
   `exists_prime_almostPrime_two_mul_add_one_of_chenInput` — *from the input, infinitely
   many primes `p` with `2p + 1` a `P₂`* — proved with no analytic machinery. The
   machine-checked chain is complete except exactly where the missing inputs of §4.5
   enter, and the `Prop` names that spot.

The infrastructure fix the brief mandated: the `check.sh` forbidden-artifact scan now
covers `PsiQ2/*/*/*.lean` (tested against a planted artifact), without which this
directory would have escaped the scan.

### 5.3 What was deliberately not done

No `sorry`, no new axiom, no forced theorem. The conditional chain was within reach and
was proved; nothing beyond it was attempted. No existing statement was altered; the
almost-prime predicate was reused, not generalized, exactly as the audit directed. The
Zenodo 2026 preprints (§1) played no role anywhere in the verification or the
formalization.

### 4.5f Bridge note (2026-12-21, Brief 51)

Brief 51 was an audit — nothing proved, no Chen-type claim moved. It fixed the
direct primitive-character transfer route from the additive large sieve to the
character form (no duality, no Cauchy–Schwarz, lossless constant), classified
the distribution chain's reach — Hypothesis 6.3 lies within classical
large-sieve/Siegel–Walfisz territory with no spectral input, but Siegel–Walfisz
itself is zero-free-region mathematics whose ineffectivity would end explicit
thresholds at any completed endpoint — and registered the exact interface as
`Prop` obligations (`PsiQ2/SophieGermain/LowerBound/CharacterObligations.lean`).
See `docs/sg_character_large_sieve.md`. No obligation of §4.5 changes status.
Pointer note only.

### 4.5e Bridge note (2026-12-21, Brief 50)

Brief 50 machine-checked the additive large sieve inequality
(`docs/sg_large_sieve.md`; `PsiQ2/Analytic/`) at the relaxed constant `πN + Q²`,
unconditionally, and discharged the *amended* large-sieve obligation
(`largeSieveUniform_obligation`). The canonical `largeSieve_obligation` is
unchanged and unproved. No other obligation of §4.5 moves; nothing in the
chain consumed the large sieve as a hypothesis, so the chain remains exactly
as conditional as before and no Chen-type theorem is claimed. Pointer note only.

### 4.5g Bridge note (2026-12-21, Brief 52)

Brief 52 machine-checked the character large sieve
(`docs/sg_character_large_sieve.md`; `PsiQ2/SophieGermain/LowerBound/CharacterTransfer.lean`):
`characterLargeSieve_holds` discharges the frozen Brief-51 obligation verbatim
at the relaxed constant `πN + Q²` (primary form `Q² + 2π⌊N/2⌋` alongside),
`additiveToCharacterTransfer_holds` proves the transfer as an explicit
implication, and `conductorReorganization_holds` discharges the
conductor-split bookkeeping. All three are unconditional inequalities about
finite character sums; none is a distribution estimate, nothing about primes
in arithmetic progressions is proved, and Siegel–Walfisz is untouched. The
bilinear distribution obligation and the canonical `largeSieve_obligation`
remain open exactly as registered. Pointer note only.

### 4.5h Bridge note (2026-12-21, Brief 53)

Brief 53 opened the bilinear machinery and machine-checked the coprime
reduction end to end (`PsiQ2/SophieGermain/LowerBound/CoprimeReduction.lean`):
the variance identity in exact classical form
(`variance_identity_coprime_classes`), the imprimitive expansion
(`characterSum_changeLevel_expansion`) and the per-character divisor-weight
inequality. The coprime large sieve itself is **not** proved — the fracture
ladder of `docs/sg_character_large_sieve.md` §9.6 was invoked at the
arithmetic inputs (C3), which remain the dominant cost and the next brief's
center of gravity. All exact finite algebra about character sums; nothing
distributional, nothing about primes in progressions; Siegel–Walfisz
untouched. Pointer note only.

### 4.5i Bridge note (2026-12-21, Brief 54)

Brief 54 machine-checked the divisor-arithmetic inputs of the coprime large
sieve (`PsiQ2/SophieGermain/LowerBound/DivisorArithmetic.lean`): every row of
the consumption table at exact strength — `Σ r/φ(r) ≤ eR` (L1),
`Σ 1/φ(r) ≤ e(1+log R)` (L2), totient supermultiplicativity (L3),
`Σ τ(m)² ≤ N(1+log N)⁴` (L4), the dyadic absorption constants ≤ 22 (L5),
`Σ τ(m)/φ(m) ≤ e(1+log X)³` (L6), τ-submultiplicativity (L7) — all
elementary, explicit, unconditional. The coprime large sieve part 1 itself is
**not** proved: the WS3 entry condition now holds and the dyadic-absorption
assembly is the immediate next workstream. Nothing distributional, nothing
about primes in progressions; Siegel–Walfisz untouched. Pointer note only.

### 4.5j Bridge note (2026-12-22, Brief 55)

Brief 55 attempted the coprime large sieve part 1 assembly and closed in its
spec's fracture state: **unproved, no Lean written, obstruction documented**
(`docs/sg_character_large_sieve.md` §12). The documented obstruction is
structural, not a constant-care issue: any arrangement through per-level
divisor expansions carries an intrinsic logarithm (the divisor-chain sum is
genuinely `~τ(e)·Y·log Y`), while the theorem itself is numerically confirmed
at the exact `Q(Q+N)` shape. The variance identity, conductor reorganization,
imprimitive expansion, divisor arithmetic L1–L7, and the character sieve all
remain proved; nothing distributional is touched; the Brun survivor lower
bound remains the project's only unconditional lower-bound result. The next
step is literature extraction of the classical proof, not further
reconstruction. Pointer note only.

### 4.5k Bridge note (2026-12-22, Brief 56)

Brief 56 was the literature-extraction and audit brief: read the classical
proof of the coprime large sieve part 1 and re-fix the target
(`docs/sg_character_large_sieve.md` §13). **Nothing distributional was
proved.** The extraction's central fact: no sieve-based classical proof text
exists in any accessible source — Montgomery–Vaughan Vol. 2, Vaughan's
notes, Koukoulopoulos, the BDH literature all prove the additive and
primitive-character sieves but never the general-sequence coprime variance
form — because the statement is elementary: Harper's `q`-weighted part 1 is
provable in five lines of Cauchy–Schwarz with constant 1, verified
algebraically and numerically (§13.9). The Brief-55 fracture was thereby an
artifact of the character/dilation proof path, and the Brief-53/54 machinery
is orphaned for this target (sunk cost, honestly recorded). The re-fixed
target `coprimeVarianceLargeSieve_obligation` — Harper's verbatim
`q`-weighted statement, explicit constant 1, bracket `Q·(Q+N)` — is
registered as a compile-only `Prop` in
`PsiQ2/SophieGermain/LowerBound/CoprimeVarianceObligation.lean`, **unproved**;
the arrangement plan is costed at 400–800 lines of finite algebra glue. The
genuine sieve content lives in part 2, out of scope. The Brun survivor lower
bound remains the project's only unconditional lower-bound result. Pointer
note only.


### 4.5l Bridge note (2026-12-22, Brief 57)

Brief 57 discharged the frozen `coprimeVarianceLargeSieve_obligation`:
`coprimeVarianceLargeSieve_holds` is machine-checked in
`PsiQ2/SophieGermain/LowerBound/CoprimeVarianceProof.lean` — the
`q`-weighted coprime-class variance of an arbitrary coefficient sequence is
at most `Q·(Q+N)` times the squared mass, constant exactly 1, proved
**exactly as the frozen statement was written**. Read the honesty frame
before using it: this is an *elementary* inequality — finite Cauchy–Schwarz,
the coprime-class partition, finite arithmetic; **no sieve machinery enters
its proof** — it is not a distribution estimate, not a Bombieri–Vinogradov
result, nothing about primes in arithmetic progressions, no new lower bound
for prime pairs, and no Sophie Germain infinitude consequence. Part 2 (the
equidistribution-conditional improvement, where the genuine sieve content
lives) and the type-II estimate remain open; Siegel–Walfisz untouched; the
Brun survivor lower bound remains the project's only unconditional
lower-bound result. Pointer note only.

### 4.5m Bridge note (2026-12-22, Brief 58)

Brief 58 extracted the deep half of the coprime sieve track — Harper's
Theorem 7.2 part 2 and Proposition 7.4 — as literature audit only: **no
proof attempted, nothing machine-checked, nothing distributional advanced**.
The findings (`docs/sg_character_large_sieve.md` §14): the classical proof of
part 2 exists in no accessible source — the mechanism lives only inside
primes-specific applications, and the general-sequence literature proves
asymptotics under infinitary axioms, a different object. Exactly one step is
missing, named: the small-conductor dilation arrangement for general
sequences. Everything else is extracted line by line (the additive template
6.9/6.10, Proposition 7.4 complete) or machine-checked (essentially all of
Briefs 51–54 now has consumption sites, including **Theorem 22's first**:
the u-part deviation of Proposition 7.4). The frozen
`bilinearDistribution_obligation` is faithful to the literature but not
consumable through any written proof — a finding, not a defect. The
re-scoping options are with the reviewer (§14.11.3). The Brun survivor
lower bound remains the project's only unconditional lower-bound result.
Pointer note only.

### 4.5n Bridge note (2026-12-22, Brief 59)

Brief 59 made the frame decision for the type-II distribution input — audit
only, no Lean file touched. **Decision: adopt the K-frame** — Koukoulopoulos'
Theorem 26.6 bilinear machinery (whose sole non-elementary input, the
primitive character large sieve, the project already machine-checks) plus
convolution factorization, which defuses the Brief-55/58 dilation
obstruction exactly; input pinned in restriction-aware well-factorable form
matching the modern Chen literature (Matomäki–Shao Hypothesis 6.3 shape).
The Harper reconstruction was found structurally obstructed (the dilation
pieces are population-invisible to coprime-class input), the additive route
killed in bounded attempt. Nothing distributional is proved; the Brun
survivor lower bound remains the project's only unconditional lower-bound
result. Details: `docs/sg_character_large_sieve.md` §15. Pointer note only.

### 4.5o Bridge note (2026-12-22, Brief 60)

Brief 60 typed the K-frame interface — compile-only, no proofs: the
prime-convolved weight class, the 26.6 type-II target, and the
restriction-aware small-conductor obligation in exact literature shapes.
Dependency map: everything elementary-or-discharged except the genuine
small-conductor analytic input. Assembly audit: the four chains thread
exactly; two safe-direction mismatches; membership obligations listed.
Costing: 26.6 core 1500–3000 lines, Perron dominant; first-theorem
candidate `typeIICharacterSum_obligation`. Nothing distributional proved;
the Brun survivor lower bound remains the only unconditional lower-bound
result. Details: `docs/sg_character_large_sieve.md` §16. Pointer note only.


### 4.5p Bridge note (2026-12-22, Brief 61)

Brief 61 machine-checked the Theorem 26.6 proof: the type-II
character-sum estimate in the form the arrangement gives,
`typeIICharacterSum_holds_QsqrtM` with bracket `√(MN) + Q√M + Q√N + Q²`
and explicit constant 150, its sole non-elementary input the
machine-checked character large sieve. The frozen
`typeIICharacterSum_obligation` is **not** discharged: its bracket
`√(MN) + √(MQ) + √(NQ) + Q²` is strictly stronger than what the proof
gives and very probably false as written; the source (book p. 283) reads
with `Q` outside the radicals. A general-sequence inequality, not a
distribution estimate, no prime content. Nothing distributional is
proved; the Brun survivor lower bound remains the only unconditional
lower-bound result. Details: `docs/sg_character_large_sieve.md` §17.
Pointer note only.


### 4.5q Bridge note (2026-12-22, Brief 62)

Brief 62 corrected the type-II registration following the large-sieve
precedent: `typeIICharacterSumCorrected_obligation` alongside the frozen
one, discharged as `typeIICharacterSumCorrected_holds` at the same
explicit constant 150; the frozen obligation superseded, not discharged,
very probably false on the reviewer's numerical evidence, the erratum in
`docs/corrections.md`. The consumption re-audit at the true bracket found
every site surviving — the §15.5.1 conductor-multiplicity argument
unchanged (convergent weights either way), the 26.4+26.6 supply side
verbatim intact (confirmed at book pages 284–286). Nothing distributional
is proved; the Brun survivor lower bound remains the only unconditional
lower-bound result. Details: `docs/sg_character_large_sieve.md` §18.
Pointer note only.

### 4.5r Bridge note (2026-12-22, Brief 63)

Brief 63 machine-checked Vaughan's identity, the coprimality factorization
and the dyadic decomposition of `Λ♭` as exact algebra, and then Corollary
26.7 at the explicit constant 1800 from the general-sequence type-II engine,
one block at a time. The identity says nothing about the distribution of
primes, and Corollary 26.7 is an inequality about `Λ♭`, not a distribution
estimate. The type-I estimates for the short pieces and the small-conductor
input remain open. Nothing distributional is proved; the Brun survivor lower
bound remains the only unconditional lower-bound result. Details:
`docs/sg_character_large_sieve.md` §19. Pointer note only.

### 4.5s Bridge note (2026-12-23, Brief 64)

Brief 64 machine-checked the type-I half of the K-frame: Koukoulopoulos'
Theorem 26.2 and Corollary 26.3 and the trivial bound for `Λ≤U`, with explicit
constants, giving the discrepancy of the short pieces of Vaughan's identity
in progressions. Elementary and unconditional, for any coefficients of the
stated size; no prime-distribution content. The registered `typeI_obligation`
is a different object and stays open. The assembly of Bombieri–Vinogradov and
the small-conductor input remain open. Nothing distributional is proved; the
Brun survivor lower bound remains the only unconditional lower-bound result.
Details: `docs/sg_character_large_sieve.md` §20. Pointer note only.

### 4.5t Bridge note (2026-12-23, Brief 65)

Brief 65 assembled Bombieri–Vinogradov for `Λ`, in the `Δ_Λ` form with
`B = A + 3`, **conditional on the small-conductor input**:
`bombieriVinogradov_of_smallConductorInput` assumes exactly
`smallConductorInput_obligation` (Theorem 26.4), which is not discharged. The
explicit reduction `sum_maxDiscrepancy_mangoldtSeq_le` is unconditional.
`wellFactorableBV_obligation`, `typeI_obligation` and the Chen-chain input
are unchanged: they concern the Sophie Germain instance sequence, with other
weights and levels. Nothing here is evidence toward the Sophie Germain
conjecture. The Brun survivor lower bound remains the only unconditional
lower-bound result. Details: `docs/sg_character_large_sieve.md` §21. Pointer
note only.

### 4.5u Bridge note (2026-12-23, Brief 66)

Brief 66 reduced the small-conductor input to Corollary 13.4 (Möbius sums in
progressions, book page 135), registered as `corollary13_4_obligation`.
`smallConductorInput_of_corollary13_4` writes out the exercise the book
leaves for Theorem 26.4, and `bombieriVinogradov_of_corollary13_4` makes the
Bombieri–Vinogradov theorem for `Λ` conditional on Corollary 13.4 alone.
Corollary 13.4 is not proved; its literature proof runs through
Siegel–Walfisz and is ineffective. `smallConductorInput_obligation` is
reduced, not discharged. `wellFactorableBV_obligation`, `typeI_obligation`,
`siegelWalfisz_obligation` and the Chen-chain input are unchanged. Nothing
here is evidence toward the Sophie Germain conjecture. The Brun survivor
lower bound remains the only unconditional lower-bound result. Details:
`docs/sg_character_large_sieve.md` §22. Pointer note only.

### 4.5v Bridge note (2026-12-23, Brief 67)

Brief 67 formalised the book's proof of Corollary 13.4 (book page 135) from
Theorem 13.2 (book page 134) and Siegel–Walfisz (Theorem 12.1, book page
118). Theorem 13.2 is registered, at `κ ∈ {0, −1}` and `k = 1`, as
`theorem13_2_obligation`; Siegel–Walfisz is the existing
`siegelWalfisz_obligation`, which the printed Theorem 12.1 implies.
`corollary13_4_of_theorem13_2` proves the frozen `corollary13_4_obligation`
from the two, and `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz` makes
the Bombieri–Vinogradov theorem for `Λ` conditional on them alone. Neither
is proved. Siegel–Walfisz is ineffective, and it is the only hypothesis
about primes; Theorem 13.2's proof in the book is analytic.
`corollary13_4_obligation` and `smallConductorInput_obligation` are reduced,
not discharged. `wellFactorableBV_obligation`, `typeI_obligation` and the
Chen-chain input are unchanged. Nothing here is evidence toward the Sophie
Germain conjecture. The Brun survivor lower bound remains the only
unconditional lower-bound result. Details:
`docs/sg_character_large_sieve.md` §23. Pointer note only.

### 4.5w Bridge note (2026-12-23, Brief 69)

Brief 69 machine-checked Koukoulopoulos' §14.1 (`Λ_f`, `τ_f` and their
identities) and Exercise 14.8 (book page 155) with the constant linear in
`M`. From these it proved the case `κ = 0` of `theorem13_2_obligation` with no
hypothesis (`theorem13_2_kappa_zero`). All of it is unconditional and
elementary, and none of it says anything about the distribution of primes by
itself. `theorem13_2_obligation` stays open: its case `κ = −1` is Brief 70's
work. The Bombieri–Vinogradov theorem for `Λ` is still conditional on
`theorem13_2_obligation` and `siegelWalfisz_obligation`.
`wellFactorableBV_obligation`, `typeI_obligation` and the Chen-chain input
are unchanged. Nothing here is evidence toward the Sophie Germain
conjecture, and the Brun survivor lower bound remains the only unconditional
lower-bound result. Details: `docs/sg_character_large_sieve.md` §26.
Pointer note only.

### 4.5x Bridge note (2026-12-23, Brief 70)

Brief 70 proved the Prime Number Theorem with log-power error
(`pntLogPowerError`) from `siegelWalfisz_obligation`, the Möbius bound
`Σ_{n⩽x} μ(n) ≪ x/(log x)^A` from it by an elementary induction, and the case
`κ = −1` of `theorem13_2_obligation` through Exercise 14.9's `f = μ ∗ g`.
So `theorem13_2_obligation` is reduced to Siegel–Walfisz, not proved, and the
Bombieri–Vinogradov theorem for `Λ` is machine-checked conditional on
`siegelWalfisz_obligation` alone, which is not proved here and is
ineffective. `wellFactorableBV_obligation`, `typeI_obligation` and the
Chen-chain input are unchanged; the Bombieri–Vinogradov theorem for `Λ` is
not the weighted, well-factorable input a Chen-type theorem for `2p + 1`
needs. Nothing here is evidence toward the Sophie Germain conjecture, and the
Brun survivor lower bound remains the only unconditional lower-bound result.
Details: `docs/sg_character_large_sieve.md` §27. Pointer note only.

### 4.5y Bridge note (2026-12-23, Brief 71)

Brief 71 proved Bombieri–Vinogradov for the Chen sequence `2p + 1` at level
`x^{1/2−ε}` from `siegelWalfisz_obligation`, its divisor-weighted form, and
from it `wellFactorableBV_obligation`, `typeI_obligation` and
`typeII_obligation`. These are reduced, not proved, and stay frozen. The Chen
chain is re-anchored at Siegel–Walfisz: its endpoint assumes
`siegelWalfisz_obligation`, `almostPrimeDistribution_obligation`,
`nonConcentration_obligation` and `chenL3MissingSpan`. No positive
Chen-weighted count is proved; the positivity lives inside
`chenL3MissingSpan`. The plan toward it is `docs/chen_positivity_plan.md`.
Nothing here is evidence toward the Sophie Germain conjecture, and the Brun
survivor lower bound remains the only unconditional lower-bound result.
Details: `docs/sg_character_large_sieve.md` §28. Pointer note only.

### 4.5z Bridge note (2026-12-23, Brief 72)

Brief 72 proved the lower-bound fundamental lemma (GSM 203 Theorem 19.1 at
`κ = 1`, `J = 0`; unconditional) and, from it and Brief 71's remainder bound,
that conditional on `siegelWalfisz_obligation` a positive proportion
`c x/(log x)²` of the primes `p ∈ (x, 2x]` have `2p + 1` free of prime factors
up to `x^{50/399}`; hence infinitely many primes `p` have `Ω(2p + 1) ⩽ 7`. This
is the project's first lower bound for primes rather than sieve survivors; it
is a known result of the type of GSM 203 Corollary 18.13, far weaker than
Chen's theorem, and not about Sophie Germain primes. `nonConcentration_obligation`
is proved outright (the registered instance is degenerate). Siegel–Walfisz is
not proved and is ineffective. The Brun survivor lower bound remains the only
unconditional lower-bound result. Details: `docs/sg_character_large_sieve.md`
§29. Pointer note only.

### 4.5aa Bridge note (2026-12-23, Brief 73)

Brief 73 machine-checked Chen's constant comparison for `2p + 1` at
`ε = 1/1000`: `M(1/1000) ⩾ 1/100`, where `M` is the combination of linear-sieve
function values of [MS2017] Appendix A (normalised by `2e^γ`), with the
sieve functions given by closed forms checked against their delay-differential
system. It is unconditional, but by itself it does not make Chen's weighted
sum positive: the linear sieve and the switched sums are still needed. No
obligation changes status. Nothing here is evidence toward the Sophie Germain
conjecture, and the Brun survivor lower bound remains the only unconditional
lower-bound result. Details: `docs/sg_character_large_sieve.md` §30. Pointer
note only.

### 4.5ab Bridge note (2026-12-23, Brief 74)

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

Brief 74 registered the linear sieve as one named obligation,
`linearSieve_obligation`, faithful to GSM 203 p. 202, and did not prove it.
With it and `siegelWalfisz_obligation`, the main term `S₁` and the
small-prime correction `S₂` of Chen's sum for `2p + 1` are bounded with the
constants of Brief 73's margin (`chenMain_lower`, `chenSmall_upper`,
`chenMainSmall_combined`). No positive Chen-weighted count is proved; the
switched sums and the assembly remain. The extraction shows that the
registered switched-sums obligation (odd moduli) does not suffice, because the
prime 2 is sifted in the switched sequence; Brief 75 must register a form that
does. Nothing here is evidence toward the Sophie Germain conjecture, and the
Brun survivor lower bound remains the only unconditional lower-bound result.
Details: `docs/sg_character_large_sieve.md` §31. Pointer note only.

### 4.5ac Bridge note (2026-12-23, Brief 75)

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

Brief 75 registered the switched distribution in the form the switched sieve
consumes, `switchedDistribution_obligation`, and did not prove it. With it,
`linearSieve_obligation` and `siegelWalfisz_obligation`, Chen's argument for
`2p + 1` is machine-checked end to end on the dyadic window:
`exists_prime_almostPrime_two_mul_add_one_of_linearSieve` gives infinitely many
primes `p` with `2p + 1` a `P₂`. The switched densities enter as explicit upper
bounds (`switchedMass_le`, from Siegel–Walfisz alone), and the margin with them
is still at least `1/100`. None of the three hypotheses is proved here; Brief 76
is to derive the switched distribution from Siegel–Walfisz. This is the analogue
of Chen's theorem for `2p + 1`, a known result formalised, not new. It is not
about Sophie Germain primes, nothing here is evidence toward the Sophie Germain
conjecture, and the Brun survivor lower bound remains the only unconditional
lower-bound result. Details: `docs/sg_character_large_sieve.md` §32. Pointer
note only.

### 4.5ad Bridge note (2026-12-23, Brief 76)

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

Brief 76 derived the switched distribution from Siegel–Walfisz
(`switchedDistribution_of_siegelWalfisz`): the switched weights factor exactly
as a bilinear convolution of a bounded sequence on `p₁p₂ ∈ [x^{2/5}, 7x^{2/3}]`
with the primes `p₃`, and a Bombieri–Vinogradov bound for such window
convolutions (unconditional, `ConvolutionBV.lean`) takes its small conductors
from Siegel–Walfisz and its large conductors from the corrected type-II
estimate. So Chen's argument for `2p + 1` is machine-checked end to end
conditional on two classical theorems, the linear sieve and Siegel–Walfisz,
neither proved here
(`exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz`).
Siegel–Walfisz is ineffective. This is the analogue of Chen's theorem for
`2p + 1`, a known result formalised, not new. It is not about Sophie Germain
primes, nothing here is evidence toward the Sophie Germain conjecture, and the
Brun survivor lower bound remains the only unconditional lower-bound result.
Details: `docs/sg_character_large_sieve.md` §33. Pointer note only.

### 4.5ar Bridge note (2026-12-24, Brief 90)

Brief 90 builds Stage A (`docs/siegel_walfisz_plan.md`): from `ψ` to `θ` to `π`, and
`siegelWalfisz_proved : siegelWalfisz_obligation` (§47 of `docs/sg_character_large_sieve.md`).
With it the Chen-type endpoint for `2p + 1` holds with no premises
(`exists_prime_almostPrime_two_mul_add_one`). Unconditional, ineffective (Siegel's theorem), a
formalisation of known mathematics; it is not about Sophie Germain primes, the conjecture
remains open, and the parity barrier is untouched. The Siegel–Walfisz programme is closed.
Pointer note only.

### 4.5aq Bridge note (2026-12-24, Brief 89)

Brief 89 builds Stage S of the proof of `siegelWalfisz_obligation`
(`docs/siegel_walfisz_plan.md`): Goldfeld's inequality and Siegel's theorem
(`siegel_theorem12_9`, `siegel_theorem12_10`, `siegel_exData`), with an ineffective constant,
and the plan's A1, the Siegel–Walfisz theorem for `ψ` (`siegelWalfisz_psi`) (§46 of
`docs/sg_character_large_sieve.md`). All unconditional; the obligation, in its `π(x; q, a)`
form, stays open. Pointer note only.

### 4.5ap Bridge note (2026-12-24, Brief 88)

Brief 88 builds Stage E of the proof of `siegelWalfisz_obligation`
(`docs/siegel_walfisz_plan.md`): (B4′) on the rectangle, the contour shift for `ψ(x, χ)` (E3,
`psiChi_estimate`, `psiChi_estimate_sqrt`) and Theorem 12.4 (E4, `theorem12_4`) with the
exceptional term `ε(a)x^{β₁}/(β₁φ(q))` (§45 of `docs/sg_character_large_sieve.md`). All
unconditional, the exceptional zero kept; the obligation stays open. Pointer note only.

### 4.5ao Bridge note (2026-12-24, Brief 87)

Brief 87 builds Stage Z of the proof of `siegelWalfisz_obligation`
(`docs/siegel_walfisz_plan.md`): the zero-free region of Theorem 12.3 with at most one
exceptional zero (`theorem12_3`, `exceptionalZero_option`), Landau's Theorem 12.5 and Page's
Corollary 12.7 (§44 of `docs/sg_character_large_sieve.md`). All unconditional; the obligation
stays open. Pointer note only.

### 4.5an Bridge note (2026-12-24, Brief 86)

Brief 86 completes Stage B of the proof of `siegelWalfisz_obligation`
(`docs/siegel_walfisz_plan.md`): Landau's lemma in the abstract, and for `L(s, χ)` the zero
count B3, the log-derivative formula B4 and Lemma 12.2 (B5), uniform in the modulus
(§43 of `docs/sg_character_large_sieve.md`). All unconditional; the obligation stays open.
Pointer note only.

### 4.5am Bridge note (2026-12-24, Brief 85)

Brief 85 continues the proof of `siegelWalfisz_obligation` with the first half of Stage B
(`docs/siegel_walfisz_plan.md`): `L(s, χ)` identified with its partial-summation continuation
on `Re s > 0`, polynomial bounds uniform in the modulus, and the lower bound and
log-derivative bounds on `Re s > 1` (§42 of `docs/sg_character_large_sieve.md`). It also
records a paper derivation for Stage E. All unconditional; the obligation stays open.
Pointer note only.

### 4.5al Bridge note (2026-12-24, Brief 84)

Brief 84 begins the proof of `siegelWalfisz_obligation`, the only open input of the Chen
route (`docs/ENDPOINTS.md`). The source is extracted at the page (§41.1 of
`docs/sg_character_large_sieve.md`), the blueprint is `docs/siegel_walfisz_plan.md`, and its
first stage is machine-checked and unconditional: Perron's formula for Dirichlet series
(`perronDirichlet`), the residue lemma for rectangles (`rectBoundary_residue`), and Perron's
formula for `ψ(x, χ)` (`perronPsiChi`). Nothing about primes follows from these by
themselves; the obligation stays open. Pointer note only.

### 4.5ak Bridge note (2026-12-24, Brief 83)

Brief 83 tidies the records after the linear sieve and surveys the last input of the
Chen route. The only open obligation on that route is `siegelWalfisz_obligation`
(§3.1 of `docs/STATUS.md`; the endpoint map is `docs/ENDPOINTS.md`). The survey
(`docs/siegel_walfisz_survey.md`) lays out GSM 203's proof of Theorem 12.1 (zero-free
region with one exceptional zero, the explicit formula, Siegel's theorem) and proposes
the briefs SW1–SW6. `gaussSumNormPrimitive_obligation`, off the route, is proved from
mathlib. Pointer note only.

### 4.5aj Bridge note (2026-12-23, Brief 82)

Brief 82 is the assembly of the linear sieve. `linearSieve_obligation` is
machine-checked as registered, with no premises (`linearSieve_proved`,
`LinearSieveProof.lean`): the small primes are removed so that Axiom 2 gives the
`(1 + ε)` dimension condition, Brief 77's reduction and Brief 81's main terms bound
the sifted sum at the level `y^u/4^{⌊w⌋₊}`, and Brief 80's identification gives the
constants `2e^γ·sieveF0`, `2e^γ·sieveSmallF0`. With it,
`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` makes Chen's argument for
`2p + 1` conditional on the Siegel–Walfisz theorem alone, which is not proved here and
is ineffective. The result is known; this is a formalisation. Nothing here is about
Sophie Germain primes. Details: §39. Pointer note only.

### 4.5ai Bridge note (2026-12-23, Brief 81)

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

Brief 81 is the fifth stage of the proof of the linear sieve. The main terms of
Rosser's sieve are machine-checked, unconditionally (`LinearSieveMain.lean`):
`G⁺ = V(z) + Σ_{n odd} T_n` and `G⁻ = V(z) − Σ_{n even} T_n`, the recursion for
`T_n`, partial summation (Nathanson's Lemma 9.8, with the hypothesis `Φ(w) ⩾ 0`),
the induction `T_n ⩽ V(z)(f_n(s) + ετ_n e²h(s))` for `ε ⩽ 1/150`, and
`G⁺ ⩽ V(z)(𝔽(s) + 29600ε)`, `G⁻ ⩾ V(z)(𝕗(s) − 29600ε)`. The dimension condition is a
hypothesis of each theorem. No obligation changed status:
`linearSieve_obligation` and `siegelWalfisz_obligation` stay open, and the `P₂`
endpoint for `2p + 1` is still conditional on both. Nothing here is new, and
nothing here is about Sophie Germain primes. Details: §38. Pointer note only.

### 4.5ah Bridge note (2026-12-23, Brief 80)

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

Brief 80 is the fourth stage of the proof of the linear sieve. The constant of
the integral system is machine-checked, unconditionally, to be `A = 2e^γ`,
through the integral `q(s) = ∫_0^∞ e^{−sx}e^{−Ein(x)} dx`, its value
`q(1) = e^{−γ}` (via mathlib's integral for `γ`) and an adjoint that is constant
on `[2, ∞)` (`LinearSieveConst.lean`). With it, the series functions equal
`2e^γ` times Brief 73's closed forms on `[1, 5]` and `[2, 6]`, which closes the
Brief 74 identification gap for those ranges. No obligation changed status:
`linearSieve_obligation` and `siegelWalfisz_obligation` stay open, and the `P₂`
endpoint for `2p + 1` is still conditional on both. Nothing here is new, and
nothing here is about Sophie Germain primes. Details: §37. Pointer note only.

### 4.5ag Bridge note (2026-12-23, Brief 79)

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

Brief 79 is the third stage of the proof of the linear sieve. The series
`𝔽 = 1 + Σ_{n odd} f_n` and `𝕗 = 1 − Σ_{n even} f_n` of Bordignon–Johnston–
Starichkova are machine-checked, unconditionally, to converge, to be
continuous, to satisfy the integral system with `A = 3𝔽(3)`, to tend to `1`
faster than `s^{−2}`, and to have `𝕗(2) = 0` (`LinearSieveFF.lean`). No
obligation changed status: `linearSieve_obligation` and
`siegelWalfisz_obligation` stay open, and the `P₂` endpoint for `2p + 1` is
still conditional on both. Nothing here is new, and nothing here is about
Sophie Germain primes. Details: §36. Pointer note only.

### 4.5af Bridge note (2026-12-23, Brief 78)

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

Brief 78 is the second stage of the proof of the linear sieve. For `h` and `H`
of Bordignon–Johnston–Starichkova, the bounds `h(s − 1) ⩽ (4e/3)h(s)` and
`H(s) ⩽ 0.9607·s·h(s)` are machine-checked, unconditionally, by exact rational
enclosures (`LinearSieveFn.lean`). So are the support, the recursion and the
geometric decay `f_n ⩽ 2e²·0.9607^{n−1}·h` of the functions `f_n`. The
blueprint check found that the single Stage-D ratio needs `ε ⩽ 1/150`, not
`1/100`; §34.2 and `docs/linear_sieve_plan.md` are corrected. No obligation
changed status: `linearSieve_obligation` and `siegelWalfisz_obligation` stay
open, and the `P₂` endpoint for `2p + 1` is still conditional on both. Nothing
here is new, and nothing here is about Sophie Germain primes. Details: §35.
Pointer note only.

### 4.5ae Bridge note (2026-12-23, Brief 77)

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

Brief 77 began the proof of the linear sieve. The named source (Motohashi's
TIFR lectures) could not be downloaded, so the sources are arXiv papers:
Kumchev–Tolev §4.2, Lichtman Lemma 4.3, and the explicit linear sieve of
Bordignon–Johnston–Starichkova. Rosser's weights at `β = 2`, their sandwich
property and the reduction of the sifted sum to the weighted main terms `G±`
are machine-checked, unconditionally (`RosserWeights.lean`). The blueprint for
the rest is §34.2 of `docs/sg_character_large_sieve.md`, and the brief sequence
is `docs/linear_sieve_plan.md`. No obligation changed status:
`linearSieve_obligation` and `siegelWalfisz_obligation` stay open, and the
`P₂` endpoint for `2p + 1` is still conditional on both. Nothing here is new,
and nothing here is about Sophie Germain primes. Details: §34. Pointer note
only.
