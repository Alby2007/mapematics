# The lower-bound route: from sieve survivors to almost-primes

Status: **draft in progress** — written incrementally across Brief 44 workstreams.
This document answers one question: *what is the shortest mathematically credible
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
