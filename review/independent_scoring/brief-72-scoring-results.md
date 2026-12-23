# Brief 72: independent scoring results

Scored 2026-12-23 against `holdout/brief-72-expectations.md`, from a fresh fetch at `master` = `85f7850`. Builder: Claude Code. Tags: `brief-71` = `a9f9dce`, pushed; `brief-72` exists only on the builder's machine.

## Checks

- History is linear from `a9f9dce`.
- The spec, the Brief 71 scoring file and the paper `.docx` (version 33) were committed byte-for-byte unchanged.
- Lean changes:
  - four new files: `NonConcentration.lean` (70 lines), `MertensTwoSided.lean` (746), `FundamentalLemma.lean` (972) and `ChenPositiveCount.lean` (458);
  - an audit list;
  - the axiom audit, the fingerprint, one line in `check.sh`, and the baseline (14 lines added; one status changed, `nonConcentration_obligation` reduced → proved).
- LF line endings, no forbidden tokens, no apostrophe-suffixed names.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18612 jobs).
- `check.sh` exits 0 on the reviewer's fresh clone: 3792 fingerprint entries, all earlier ones unchanged, and 0 broken links.
- **Statements** (`#check` and `#print`):
  - `chenType_positiveCount_of_siegelWalfisz : siegelWalfisz_obligation → ∃ c > 0, ∀ᶠ x, c·x/(log x)² ≤ #{p ∈ (x, 2x] : p prime, (2p + 1, primorial(⌊x^{50/399}⌋)) = 1}`;
  - `exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz : siegelWalfisz_obligation → ∀ P₀, ∃ p > P₀, p prime ∧ Ω(2p + 1) ≤ 7`;
  - `zLevel x = ⌊x^{50/399}⌋`, checked with `#print`.
- **The fundamental lemma** (`fundamental_lemma_lower`), read in the source:
  - its hypotheses are purely sieve-theoretic (a set of primes ≤ y, a density in [0, 1), the dimension condition, and the exact counting identity with remainders on the support family);
  - it sifts **all** of P, so the small primes below the internal threshold w are sifted too, which the Ω bound needs;
  - w = exp(10⁴·22e^{32}) is a fixed constant and only delays "eventually".
- `#print axioms` gives the standard three.
- **Audit.** Both endpoints have premises exactly `[siegelWalfisz_obligation]`, with nothing unjustified. `nonConcentration_obligation_holds` has no premises. The three-hypothesis Chen endpoint has premises `[almostPrimeDistribution_obligation, chenL3MissingSpan, siegelWalfisz_obligation]`.
- **Records.**
  - The README describes the result as "a known result, far weaker than Chen's theorem, and the project's first lower bound for primes rather than sieve survivors".
  - STATUS keeps the Brun survivor bound as the only unconditional lower bound.
  - The degenerate non-concentration registration is recorded in corrections.

## Note for the next T0

After the freeze, `README.md` has an uncommitted builder edit in the working tree: the "Current status" now says Brief 72, and the fingerprint range reads 60–72. It is accurate. The next brief's T0 should commit it as a records fix, separately from the reviewer files.

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 / WS0 (instance fits) | done | Done; Brief 71's X, density and remainder fit unchanged |
| WS1 nonConcentration proved | ~95% | Done, correctly framed as degenerate |
| WS2 Mertens two-sided | ~85% | **Done**, with explicit constants |
| WS3 fundamental lemma | ~55% | **Done** (lower bound, κ = 1, constant 1/5, α = 299/500) |
| WS4 positive count and Ω ≤ 7 | ~45% | **Done, k = 7**, in one brief with no handover |
| Records honest | ~95% | Confirmed |

## Failure modes

None triggered.

## Verdict

Full marks, and better than predicted. The boundary is crossed. The project has a machine-checked **positive count of primes**: c·x/(log x)² primes p ∈ (x, 2x] with 2p + 1 free of prime factors up to x^{50/399}, hence infinitely many p with Ω(2p + 1) ≤ 7. The only hypothesis is Siegel–Walfisz, and the whole chain from distribution to count is formalised.

It is a known result, far weaker than Chen's theorem, and conditional. The remaining Chen arc is the margin, the linear sieve (or its registration), and the switched sums.
