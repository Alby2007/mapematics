# Math Atlas: Brief 31

**Beyond counting: the structure of sieve survivors, and a precise map of the gap to Chen**

## Framing

Brief 30 finished the classical upper bound π_SG(x) ≪ x/(log x)². This brief
does **not** attempt a lower-bound sieve. It has two parts:

- **A.** Map exactly what the strongest unconditional results give (Chen's
  theorem and its almost-prime conclusions), and what extra information would
  turn an almost-prime statement into a prime-pair statement. This part is
  mostly a written chapter, with a few small formal statements.
- **B.** Extract **structural** information about the survivors of our sieve,
  not just their number: where their prime factors lie, and how many survivors
  have each factorisation shape. This part is formal, and builds on the
  Brief 29–30 machinery.

Rules from Brief 29 still apply. Conjectures appear only as named `Prop`s in
`Conditional*` files. Nothing is described as progress towards the Sophie
Germain conjecture. Every literature claim carries a citation, and anything
uncertain is flagged as uncertain.

## T0. Housekeeping (own commit)

- Commit unchanged:
  - `review/independent_scoring/brief-30-scoring-results.md`;
  - `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`;
  - `specs/math-atlas-brief-31.md`.
- Freeze `FINGERPRINT_brief30.txt` at tag `brief-30`.
- **Attribution follow-up.** The adapted file came from
  `lean/Migrated/subfish-zhou/goldbach-lean/…` in the upstream repository.
  Check whether that file (at the recorded commit) carries any copyright,
  author or licence header. If it does, reproduce it in the header of
  `SelbergOptimal.lean` and in `THIRD_PARTY_NOTICES.md`. Either way, name the
  original author and repository (`subfish-zhou/goldbach-lean`) in the notices,
  and record whether that original repository's licence could be confirmed. If
  it cannot be confirmed as Apache-2.0-compatible, say so plainly in the report.
  The reviewer may then ask for a from-scratch rewrite.

## Part A. The gap between upper and lower bounds

### A1. Formal: almost primes and survivors (`SophieGermain/AlmostPrime.lean`)

- `IsAlmostPrime (k n : ℕ) : Prop := n ≠ 0 ∧ n.primeFactorsList.length ≤ k`
  (Ω(n) ≤ k).
- `sgSurvivor x z n : Prop`: n ≤ x and no prime p ≤ z divides n(2n + 1).
- **`survivor_almostPrime`**: if z ≥ x^{1/s} (stated with natural numbers,
  for example z^s ≥ x), every survivor n has Ω(n) < s, and Ω(2n + 1) ≤ s for
  x ≥ x₀(s). So survivors at level x^{1/s} are automatically pairs of almost
  primes.
- **`card_survivors_le`**: the sifted count at z = R = ⌊x^{1/9}⌋ is at most
  C·x/(log x)², from Brief 30's machinery. So pairs (n, 2n + 1) of almost primes
  whose prime factors all exceed x^{1/9} number O(x/(log x)²).

### A2. Written: `docs/sophie_germain_gap.md`

A chapter for a mathematician, in these sections:

1. **What is known.** Chen's theorem and the form of it that applies to 2p + 1
   (infinitely many primes p with 2p + 1 having at most two prime factors).
   Give the precise statement and a citation (Chen 1973; Halberstam–Richert,
   *Sieve Methods*, ch. 11; or another standard source you can cite). If the
   2p + 1 variant is not stated explicitly in a source you can cite, say so.
2. **The ingredients of Chen's proof**, in outline: a lower-bound sieve (the
   Jurkat–Richert/Rosser sieve), level of distribution 1/2 (Bombieri–Vinogradov),
   and Chen's switching principle for the term that counts 2p + 1 with three
   prime factors. Say which of these our library has (upper Λ² sieve,
   Chebyshev, CRT counting) and which it lacks.
3. **The parity barrier.** State Selberg's parity principle in a form you can
   cite (Friedlander–Iwaniec, *Opera de Cribro*). Explain why sieve axioms with
   any level of distribution cannot separate integers with an even number of
   prime factors from those with an odd number, and why that blocks "P₂ → P₁".
4. **What extra information would suffice.** Bilinear (type I/II) estimates of
   the kind behind Friedlander–Iwaniec's x² + y⁴ theorem and Heath-Brown's
   x³ + 2y³ theorem, which break parity for special sequences. Say why no such
   estimate is known for {n(2n + 1)}, and what one would have to look like.
   Mark clearly which statements are standard and which are the author's
   reading.
5. **Where our project stands**: a one-paragraph summary, with no claims of
   progress.

## Part B. The structure of survivors (formal)

### B1. Sieving an arithmetic progression (`SophieGermain/SieveAP.lean`)

Generalise `sgBoundingSieve` to the set {n ≤ x : n ≡ a (mod ℓ)} for a prime
ℓ > z, with the residue class a chosen so that ℓ ∣ 2n + 1 (a = (ℓ − 1)/2).
Because ℓ is coprime to every d ∣ P(z), the CRT root counts are unchanged.
The total mass becomes about x/ℓ, and the remainder is still at most 2^{ω(d)}
(plus 1 for the progression). Prove:

- **`piSG_AP_le`**: the number of n ≤ x with n prime, ℓ ∣ 2n + 1, and
  n(2n + 1) free of primes ≤ z (apart from ℓ) is at most
  z + 1 + (x/ℓ + 1)/D(z, R) + R⁸.

### B2. Upper Mertens (`SophieGermain/MertensUpper.lean`)

Only the upper half is needed: Σ_{p ≤ y} 1/p ≤ A·log log y + B for y ≥ 3, with
explicit A and B. This follows from Brief 29's Abel identity
`primeReciprocalSum_eq_pi_div_add_integral` and mathlib's Chebyshev upper bound
π(t) ≤ c·t/log t. Also prove the interval version: Σ_{y₁ < p ≤ y₂} 1/p is
bounded by A·log(log y₂/log y₁) + B′/log y₁, or any explicit bound of that
shape you can prove.

### B3. Survivors by the location of a prime factor (`SophieGermain/SurvivorStructure.lean`)

Main target: for fixed 0 < α < β ≤ 1/2 and all large x,

#{n ≤ x : n prime, 2n + 1 has a prime factor in (x^α, x^β]} ≤ K(α, β)·x/(log x)²,

with K(α, β) explicit and of the shape C·(log(β/α) + 1). Proof: sum `piSG_AP_le`
over primes ℓ ∈ (x^α, x^β], with z = R = ⌊x^{γ}⌋ for a fixed small γ < α (for
example γ = α/10). Then the z + 1 + R⁸ terms total at most x^β·x^{9γ}, which is
o(x/(log x)²) if β + 9γ < 1. The main terms give (x/D)·Σ 1/ℓ, which B2 controls.
State exactly what you prove (constants, ranges, the definition of "large x").

Corollary, stated as a theorem: for primes n ≤ x, the number for which 2n + 1
is divisible by a prime in (x^α, x^β] is O_α,β(x/(log x)²). The same order as
π_SG(x) is consistent with sieve heuristics; that interpretation belongs in the
docs.

### B4. Data (`scripts/brief31_survivors.*`, no Lean)

For x = 10⁷, 10⁸, 10⁹ (as far as runs in an hour) and z = x^{1/4} and x^{1/9},
classify the survivors n by (Ω(n), Ω(2n + 1)). Report the share of each shape,
the share where both are prime, and the empirical distribution of the smallest
prime factor of 2n + 1 among prime n, on the log scale u = log p/log x. Plot or
tabulate against Buchstab- or Dickman-type predictions only if you can state the
prediction precisely; otherwise report raw data.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-29 stay identical; add brief-30.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. New declarations alongside old ones.
5. No external code without a recorded licence check (Brief 30 rule).

## Out of scope

- Any lower-bound sieve, the fundamental lemma, Chen's theorem itself,
  Bombieri–Vinogradov.
- Claims of progress towards the Sophie Germain conjecture.
- The papers (the reviewer updates them); any mathlib PR.

## Audit

`#check` and `#print axioms` for every new endpoint; `#print IsAlmostPrime`,
`sgSurvivor`; fingerprints for all baselines; a list of every citation in A2
with its source.

## Report

T0, A1, A2, B1 to B4 status, explicit constants, audit output, commit hashes,
tag `brief-31` on the final pushed commit.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
