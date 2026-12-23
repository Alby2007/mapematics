# Math Atlas: Brief 77

The linear sieve, part 1: the source, the blueprint, and Rosser's weights

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Chen's argument for 2p + 1 is machine-checked conditional on two classical theorems (Brief 76):

```
exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz (hLS) (hSW)
```

The reviewer's hypothesis-fidelity audit (`review/independent_scoring/hypothesis-fidelity-audit.md`) found both registrations faithful and true. The next target is **`linearSieve_obligation` itself**. It is elementary: there are no L-functions, only combinatorics, Mertens-type estimates and the analysis of the sieve functions F and f. But it is long. This is the first brief of a sequence, probably four to six.

**This brief does three things:**
1. **Fixes the source.** The proof must follow an opened source. The reviewer has identified one that is freely available and complete: Y. Motohashi, *Lectures on Sieve Methods and Prime Number Theory*, Tata Institute of Fundamental Research Lectures 72 (1983), at https://mathweb.tifr.res.in/sites/default/files/publications/ln/tifr72.pdf. Chapter 2 covers Rosser's identity and the fundamental lemma, and chapter 3 the linear sieve.
2. **Writes a complete blueprint:** every lemma from Rosser's weights to `linearSieve_obligation`, in the project's notation, with the sequence of briefs and sizes.
3. **Builds the first stage, which is unconditional:**
   - Rosser's upper and lower sieve weights λ± at β = 2;
   - their sandwich property Σ_{d∣n} λ⁻(d) ≤ [n coprime to P] ≤ Σ_{d∣n} λ⁺(d);
   - |λ±| ≤ 1 and support below D;
   - the resulting inequalities X·G⁻ − R ≤ S ≤ X·G⁺ + R for the project's `siftedSum`, `divSum` and `sieveRemainder`, with G± = Σ λ±(d)·∏_{p∣d} δ(p).

**The honesty frame:**
- No obligation changes status in this brief.
- The sandwich and the reduction to G± are classical and unconditional.
- The analytic heart, bounding G± by V(z)(F(s) ± o(1)), comes in later briefs.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- `review/independent_scoring/hypothesis-fidelity-audit.md`, §1: the registered statement, and reductions 1–6 from a published linear sieve to it.
- `LinearSieve.lean` (the obligation, `siftedSum`, `divSum`, `sieveRemainder`, `sieveV`), and §31 of `docs/sg_character_large_sieve.md`.
- What already exists and the plan should reuse:
  - `FundamentalLemma.lean` (Brief 72);
  - `MertensTwoSided.lean` and `MertensPowerRange.lean` (two-sided prime-reciprocal sums, prime sums over power ranges);
  - `ChenMargin.lean` (`sieveF0`, `sieveSmallF0`, the delay-differential identities, continuity);
  - the Brun truncation combinatorics of the survivor bound (Theorem 15), which may share structure with Rosser's truncation.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-76` tag** (at `0edc392`), and verify `master` and the tags `brief-65` to `brief-76` with `git ls-remote`. Create `brief-77` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (two commits)

1. **Reviewer files (one commit, unchanged):**
   - `specs/math-atlas-brief-77.md`;
   - `review/independent_scoring/brief-76-scoring-results.md`;
   - `review/independent_scoring/hypothesis-fidelity-audit.md`;
   - the paper `.md` and `.docx` (version 39: Theorem 39 and the paragraph citing Kumchev–Tolev, reference [14]).
2. **Records pointer (its own commit).** Add to §31.2 of `docs/sg_character_large_sieve.md` a short paragraph stating:
   - that the reviewer's audit (that file) compared `linearSieve_obligation` with Iwaniec's linear sieve as stated by Kumchev and Tolev (Serdica Math. J. 31 (2005), §4.2) and with Lemma 14 of arXiv 1811.03008, and found it implied;
   - that reductions 3–5 of the audit are paper arguments, not formalised;
   - that `siegelWalfisz_obligation` was compared with Montgomery–Vaughan Corollary 11.21 and found implied.

## WS0. The source (own commit, before any Lean)

Download and open Motohashi's lectures. In a new §34.1 of the notes, record verbatim, with pages:

1. **Rosser's identity** and the definition of the Rosser weights λ± at β = 2. Give the truncation conditions on d = p₁ ⋯ p_r with p₁ > ⋯ > p_r, for odd and even m, and the level D.
2. **The sandwich property and its proof:** the identity expressing Σ_{d∣n} λ±(d) − [n coprime to P] as a signed sum of nonnegative terms.
3. **The main linear sieve theorem of chapter 3:** its exact hypotheses (the dimension condition and its constant, the sifting set, the level), its conclusion (error term, ranges of s), and its remainder. Then check, as in the audit's §1, that it implies `linearSieve_obligation`. Use the audit's reductions where they are needed, and note any further reduction the source's form requires.
4. **The structure of chapter 3's proof,** listed as a chain of lemmas with page numbers:
   - the main-term identity G± = V(z) ± Σ_n T_n or its analogue;
   - the inductive bounds on the T_n;
   - the passage from sums over primes to integrals;
   - the definition of F and f used there (series, iterated integrals, or the delay-differential system);
   - the convergence argument;
   - the role of the fundamental lemma.

Supplementary sources may be used to understand, but only opened ones may be cited: Kumchev–Tolev §4.2 (arXiv math/0412220); arXiv 2207.09452 and 2007.08774 (which follow Nathanson's ch. 9 structure and record which steps they take from it); and Lichtman, arXiv 2109.02851, §§2–4.

**Stop rules:**
- If the TIFR file cannot be downloaded or opened, stop and report; do not proceed from memory.
- If Motohashi's chapter 3 does not prove a linear sieve that implies the registration (for example, a different error-term form that cannot be converted, or a dimension condition incompatible with the registered one), stop after WS0 and report exactly what it proves.

## WS1. The blueprint (own commit, before any Lean beyond WS2)

Write §34.2 of the notes: a complete blueprint from Rosser's weights to `linearSieve_obligation`. It must include:

1. **Every lemma,** stated in the project's notation (`siftedSum`, `sieveV`, δ, P, y, u, X), with its source page and a one-line proof idea.
2. **The dependency graph,** and which nodes already exist in the library (cite the declarations).
3. **The analytic heart, resolved on paper.** The registration needs F and f only on [1, 5] and [2, 6]. Determine whether the proof needs F and f (or the f_n) beyond that range: for instance, through ∫_s^∞ or through series in n with decaying terms. State how the project will handle it:
   - closed forms on bounded ranges, extended;
   - the general delay-differential solution on [1, ∞) with its monotonicity and limits; or
   - truncation with an explicit tail bound.

   Be explicit about convergence: which bounds give geometric decay, and with what constants.
4. **The dimension condition.** How the registered (1 + C/log y₁) form enters: directly, as in Kumchev–Tolev's (4.15), or through a (1 + ε) form with excluded small primes, as in Nathanson-style statements. If the latter, how the excluded primes are absorbed, with level D/Q.
5. **The proposed sequence of briefs (78 onward),** each with its deliverable, size estimate and risk. Aim for briefs of 1500–3000 lines, each ending at a frozen, meaningful theorem.
6. **Risks.** Name the steps most likely to stall in Lean, and how each could be split.

## WS2. Rosser's weights and the sandwich (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/RosserWeights.lean`. Earlier files are frozen.

1. **Definitions,** following WS0 item 1 exactly. For a finite set of primes P and a level D > 0, define λ⁺ and λ⁻ on the divisors d of ∏P. They are μ(d) on the admissible d (by Rosser's truncation at β = 2) and 0 otherwise. Choose a representation that makes the induction in item 2 natural, such as d as a strictly decreasing list of primes. Prove its equivalence with the subset or product view used by `divSum` and `sieveRemainder`.
2. **The sandwich,** for every n ≥ 1:

   Σ_{d∣(n, ∏P)} λ⁻(d) ≤ [no p ∈ P divides n] ≤ Σ_{d∣(n, ∏P)} λ⁺(d),

   with the proof of WS0 item 2. Also prove |λ±(d)| ≤ 1, and λ±(d) = 0 unless d < D.
3. **The reduction.** For nonnegative weights a on [1, N] and any X and δ:

   S ≤ X·G⁺ + Σ_{d∣∏P, d<D} |r_d| and S ≥ X·G⁻ − Σ_{d∣∏P, d<D} |r_d|,

   with S = `siftedSum`, r_d = `sieveRemainder` at the subset of d, and G± = Σ_d λ±(d)·∏_{p∣d} δ(p). State it so that the remainder sum is visibly bounded by the registered Axiom 3 sum, which runs over subsets with product ≤ y^u.
4. **Sanity facts.**
   - **The trivial case:** if D ≤ min P, only d = 1 survives.
   - **A numerical check, as evidence only:** a short script in `scripts/` computing λ± and checking the sandwich for every n ≤ 10⁴ with P the primes below 30 and D ∈ {50, 200, 1000}, with the results recorded in §34.3. It exists to catch an off-by-one in the truncation conditions.

## WS3. Audit, records and freeze

**Audit.** Add the headlines (the sandwich pair, the bounds on λ, the support, the reduction pair), all with no premises. Regenerate the baseline deliberately; no existing line changes.

**Records.**
- §34 of the notes.
- `docs/STATUS.md`: an honest status line; no obligation status changes.
- A new `docs/linear_sieve_plan.md` holding the WS1 brief sequence.
- The notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
- One README sentence: the proof of the linear sieve has begun; Rosser's weights and their sandwich property are machine-checked, unconditionally; the obligation remains open.

**Freeze.**
- `FINGERPRINT_brief77.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-77`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0's stop rules** are hard stops.
- **WS1 is required before the freeze, even if WS2 stalls:** the blueprint is the main deliverable of this brief. If WS2 stalls, freeze with WS1 and whatever of WS2 compiles.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-77-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository except the downloaded source, kept out of the repository. Never read `.env`.
- Literature claims need opened sources; cite pages.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.
- The script in WS2 is evidence only.

## Out of scope

- The main-term analysis G± versus V(z)F(s).
- The functions F and f beyond what WS1 decides on paper.
- Any change to `linearSieve_obligation`.
- The paper (the reviewer updates it).

## Report

- WS0: the theorem Motohashi proves, verbatim with pages, and whether it implies the registration (with any extra reduction).
- WS1: a summary of the blueprint, the resolution of the analytic heart, and the proposed brief sequence with sizes.
- WS2: the statements of the sandwich and the reduction, and the sanity-check results.
- The obligation-baseline diff.
- Line count.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
