# Math Atlas: Brief 29

**A Sophie Germain track: what can honestly be proved**

## Framing (read first)

The infinitude of Sophie Germain primes (p and 2p + 1 both prime) is open, and
nobody expects it to fall to this project. This brief opens a separate track
anyway, in a new folder `lean/PsiQ2/SophieGermain/`. It has three purposes:

1. Record **exactly** how our group theory connects to Sophie Germain primes,
   with every hypothesis explicit.
2. Prove, unconditionally, the **upper-bound half** of what sieves can say:
   Sophie Germain primes are rare enough that the sum of their reciprocals
   converges. This is a known theorem (Brun's method, sharpened by Selberg), but
   as far as the reviewer knows it is not in mathlib. Mathlib already has the
   Selberg Λ² sieve framework (`Mathlib/NumberTheory/SelbergSieve.lean`) and
   two-sided Chebyshev bounds (`Mathlib/NumberTheory/Chebyshev.lean`), so this is
   within reach.
3. Document precisely why sieves stop there (the parity problem), so that nothing
   later in the track mistakes an assumption for progress.

**Hard rule for this track:** conjectures appear only as named `Prop`
definitions, used as explicit hypotheses in files whose names start with
`Conditional`. No axioms, no `sorry` outside Blueprint. Nothing is described as
progress towards the conjecture unless it is unconditional and actually bears on
it.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-28-scoring-results.md`;
- `paper/Sharp bound sums of element orders odd order.md`;
- `paper/Sharp bound sums of element orders odd order.docx`;
- `specs/math-atlas-brief-29.md`.

Freeze `FINGERPRINT_brief28.txt` at tag `brief-28`.

## T1. Statements and the connection (`SophieGermain/Conjecture.lean`, `SophieGermain/NTConnection.lean`)

- `def IsSophieGermain (p : ℕ) : Prop := p.Prime ∧ (2*p+1).Prime`,
  `def SGInfinite : Prop := {p | IsSophieGermain p}.Infinite`, and the counting
  function `piSG x`.
- Re-export Brief 27's `infinite_sophieGermain_of_forall_NT` as
  `sgInfinite_of_forall_NT`.
- **Weakest version of the congruence argument.** Prove
  `sgInfinite_of_NT_infinitely_often_in_class`: if NT(q) holds for infinitely
  many primes q with 3 ∣ 2q + 1 and 4q + 1 composite, then SGInfinite. In
  particular q ≡ 1 (mod 15) suffices, and so does any class modulo 3r that makes
  r ∣ 4q + 1. The q + 2 clause also dies, since 3 ∣ q + 2. Also state, as a
  remark in the docs, why NT for infinitely many *arbitrary* q is not enough.
- **Converse direction, conditional.** Define the dyadic density hypothesis

  `SGDyadic : Prop := ∃ c > 0, ∀ᶠ x in atTop, piSG (2x) − piSG x ≥ c · x / (log x)^2`

  in `SophieGermain/ConditionalDensity.lean`. Prove `SGDyadic → ∀ᶠ q, NT q`
  (in fact eventually the interval clause). The Hardy–Littlewood asymptotic
  piSG x ~ C x/(log x)² implies SGDyadic; state that as a remark, not as a Lean
  hypothesis. This pins NT between two Sophie Germain statements: implied by a
  density statement, and implying infinitude.

## T2. Local admissibility (`SophieGermain/Admissibility.lean`)

- For every prime r, some residue n mod r has r ∤ n(2n + 1). Exactly one class
  is excluded for r = 2 and two for odd r.
- The singular-series factors: the local density ν(r) of n(2n + 1) ≡ 0 (mod r)
  is 1/2 for r = 2 and 2/r for odd r. Prove that
  ∏_{r>2} (1 − 1/(r − 1)²) converges to a positive limit. Numerical value only
  in the docs (≈ 0.6601…, so C_SG = 2 × that ≈ 1.3203).

## T3. The flagship: an unconditional upper bound and Brun-type convergence

**Target theorems:**

- `piSG_le : ∃ C, ∀ᶠ x in atTop, piSG x ≤ C · x / (log x)^2` (Selberg route);
  or the weaker
  `piSG_le_loglog : ∃ C, ∀ᶠ x in atTop, piSG x ≤ C · x (log log x)^2 / (log x)^2`
  (Brun pure-sieve route).
- `summable_inv_sophieGermain : Summable (fun p : {p // IsSophieGermain p} => (1:ℝ)/p)`,
  from either bound by partial summation (the loglog version is enough).

**Suggested route (Selberg, using mathlib's framework).** Sieve the set
{n ≤ x} weighted by 1, by the primes p ≤ z, removing n with
p ∣ n(2n + 1). Then ν(2) = 1/2 and ν(p) = 2/p for odd p. Mathlib already proves
that Λ² weights give an upper-bound sieve, splits off the main and error sums,
and diagonalises the main sum. What remains:

1. **Optimal weights.** Choose the standard Selberg weights at level D. This
   gives main sum = X/S(D), with S(D) = Σ_{l ∣ P(z), l ≤ √D} g(l) and
   g multiplicative with g(p) = ν(p)/(1 − ν(p)).
2. **Lower bound for S(D).** For odd squarefree l, g(l) ≥ 2^{ω(l)}/l. Show
   Σ_{l ≤ y, l odd squarefree} 2^{ω(l)}/l ≥ c (log y)² for large y, an
   elementary divisor-sum estimate. This gives main sum ≪ x/(log x)² with
   D = x^{1/2}/(log x)^A or any fixed power.
3. **Error sum.** |rem(d)| ≤ 2^{ω(d)} and the Λ² coefficients satisfy
   |λ_d| ≤ 3^{ω(d)}, so the error sum is ≤ Σ_{d ≤ D} 3^{ω(d)}·2^{ω(d)}·(…),
   which is ≪ D(log D)^B. This is negligible for D = x^{1/2}.
4. **Assemble**: piSG x ≤ (sifted count) + π(z) + (small), take z = D^{1/2}.
5. **Partial summation** to get summability.

**Alternative (Brun's pure sieve).** Bonferroni truncation of inclusion–exclusion
at even depth. This needs Σ_{p≤z} 1/p ≤ log log z + O(1) and
∏_{2<p≤z}(1 − 2/p) ≪ (log z)^{−2}, which come from Mertens-type estimates
derivable from Chebyshev's bounds and Legendre's formula. Either route is
acceptable; say which you took and why.

**Milestones, each worth committing on its own:**

- **(M1)** Mertens-type estimates (Σ log p/p = log x + O(1), Σ 1/p = log log x + O(1)).
  Check mathlib first; `SumPrimeReciprocals.lean` only has divergence.
- **(M2)** The sieve set-up for n(2n + 1) inside mathlib's `SelbergSieve`
  structure.
- **(M3)** The optimal-weight main-term bound.
- **(M4)** The error-term bound.
- **(M5)** `piSG_le` or `piSG_le_loglog`.
- **(M6)** `summable_inv_sophieGermain`.

If the full chain does not land, ship the milestones that do, with exact
statements.

## T4. The parity barrier and the literature (`docs/sophie_germain_notebook.md`)

A notebook, written for a mathematician, that classifies **every** Sophie
Germain statement in the repository as one of: unconditional (Lean), conditional
(Lean, with the hypothesis named), heuristic, or computational. Include:

- why upper-bound sieves give the right order x/(log x)² but no lower bound (the
  parity problem, Selberg's examples), in a few paragraphs;
- Chen-type results as literature context only, with citations: infinitely many
  primes p with 2p + 1 having at most two prime factors;
- the Bateman–Horn/Hardy–Littlewood prediction C_SG·x/(log x)², and exactly
  which unproved distribution input a proof of infinitude would need;
- how this track relates to the group theory. Since Brief 28 the main theorem
  needs IC, not NT, so the group theory no longer depends on Sophie Germain
  primes except in the finer Theorem 11.

## T5. Data (C or Rust, no Lean)

piSG(x) for x = 10^k, k ≤ 10 (or as far as runs in under an hour), against
C_SG·∫₂ˣ dt/(log t)², with the ratio. Also the largest gap between consecutive
Sophie Germain primes up to that bound, relative to the prime (for the interval
(q, 2q) question).

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-27 stay identical; add brief-28.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. New declarations alongside old ones.

## Out of scope

- Any attempt to prove SGInfinite, Chen's theorem, or a lower bound for piSG.
- Bombieri–Vinogradov, the large sieve beyond what (M4) needs, or anything
  requiring zero-density estimates.
- The paper; any mathlib PR (the sieve work may later be suitable; Alby decides).

## Audit

`#check` and `#print axioms` for every new endpoint; `#print` of `SGInfinite`,
`SGDyadic`, `piSG`; a grep showing every use of `SGDyadic` sits in a
`Conditional*` file; fingerprints for all baselines.

## Report

T0 to T5 status, which milestones of T3 landed (with statements), the route
chosen, audit output, commit hashes, tag `brief-29` on the final pushed commit.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
