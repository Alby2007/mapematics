# Math Atlas: Brief 45

Brun's lower sieve: the project's first positive lower bound

This is a **theorem-proving brief** — the first since the upper-bound track closed, and the first in the project whose endpoint is a positive lower-bound result. The target is tier 1 of `docs/sg_lower_bound_route.md`: a machine-checked lower bound, growing with `x`, for the number of `n ≤ x` surviving the Sophie Germain congruence sieve on `n(2n + 1)`. No analytic input enters as a hypothesis at any point — that is what makes this tier cheap, and the brief is failed if anything is black-boxed.

Two design decisions are fixed at the outset, from the review discussion:

1. **Dimension 2 is the target.** The sieve is the actual Sophie Germain sieve on `n(2n + 1)`, matching the existing `sgSurvivor` exactly — not the dimension-1 surrogate on `2n + 1` alone that the route document sketched. The reason is reuse: the dimension-2 local density facts (two bad residue classes per odd prime, CRT multiplicativity) are already proved in the project. Dimension 1 is the documented fallback if dimension 2 hits a wall; the fallback must be justified in the report if taken, not chosen silently.
2. **The loss is part of the theorem.** Brun's pure sieve sifts at `z ≈ exp(c·log x / log log x)` and the survivor lower bound carries the `(log log x)²` loss against the truth-scale `x / (log x)²` — the loss the linear sieve later removes. The final theorem must state the rate actually proved, with the sieve level `z(x)` explicit in the statement. No calling it `x / (log x)²`, no hiding the sieve level in the `z` variable.

## Step 0. Push Brief 44 (do this first, own step, no code changes)

Brief 44 is complete and reviewed, but `master` is 6 commits ahead of `origin` and the tag `brief-44` exists only locally. The reviewer has instructed both be pushed.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the six Brief 44 commits (`1dc68cd` … `cec13c6`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-44` (the tag, pointing at `cec13c6cee809fa4ce38a098bc08e20e75cd3fa4`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-44` that the remote matches. Report both hashes. If any push is rejected, stop and report. Do not rebase, amend or force anything.

For this brief's own tag `brief-45`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-45.md` unchanged.

## Workstream 1. Brun's pure sieve against the literature, and the cross-system audit (own commit)

Two verification tasks, both documented in `docs/sg_brun_sieve.md` (new file, created in this workstream).

**The mathematics.** Open and read the standard accounts of Brun's pure (combinatorial) sieve and extract, with theorem numbers and pages: Cojocaru–Murty, *An Introduction to Sieve Methods and their Applications* (the elementary chapters); Halberstam–Richert, *Sieve Methods*; Nathanson GTM 164 insofar as it treats Brun separately from the linear sieve; any other standard monograph found useful. Verify each of the following against the literature, correcting the review-supplied sketch wherever the literature differs:

- The per-element truncation fact: for squarefree `m` with `j` prime factors, `Σ_{d|m, ω(d)≤r} μ(d) = Σ_{i=0}^{min(r,j)} (−1)ⁱC(j,i)`, which is `1` when `j = 0`, `0` when `1 ≤ j ≤ r`, and `(−1)ʳC(j−1, r)` when `j > r`. Hence truncating at **odd** `r` gives a pointwise lower bound for the coprime indicator, and at even `r` an upper bound. (The trivial cases check out: `r = 1` is `S ≥ |A| − Σ|A_p|`, `r = 0` is `S ≤ |A|` — but verify the general statement in print, not just by algebra.)
- The main-term tail analysis: how the classical proof bounds `Σ_{d|P(z), ω(d)>r} ρ(d)/d`, what parameter relation between `r` and `log log z` it needs, and whether it uses Rankin's trick or the direct induction.
- The remainder control: the standard count of truncated divisors and the resulting constraint `r·log z < log x` in whatever form the literature states it.
- The final parameter choice: the classical sieve level and the shape of the lower bound proved — confirm the `(log log)`-scale loss is genuinely what the pure sieve delivers, and record exactly what statement the monographs label "Brun's theorem".
- Whether the dimension-2 instance (two residue classes per odd prime, one at the prime 2) is a standard example or must be reconstructed by transfer from the dimension-1 or dimension-`κ` general form. If transfer is needed, flag every step.

**The cross-system audit.** The reviewer noted this would be the first lower-bound sieve in any proof assistant *if the landscape is as it appears*. Verify, do not assert: search mathlib (by compilation test, never memory — the pinned revision already surprised us once with PNT-in-APs), the Isabelle AFP, HOL Light, Coq contributions, Mizar, and metamath for any formalized lower-bound sieve result of any kind (Brun, Selberg lower, linear sieve, beta sieve — the Selberg *upper* framework does not count). Record search terms, dates, and what each system does have in the sieve direction. The committed text must describe findings factually ("as of [date], we found no X in Y") — the words "first", "novel", "new" as priority claims remain banned.

**Source rules** are unchanged from Brief 44: peer-reviewed papers or established monographs with theorem numbers and pages carry weight; unreviewed or AI-reviewed preprints may be mentioned but never carry weight; encyclopaedia entries orient but never count; every citation opened and read at the relevant theorem.

## Workstream 2. Reuse audit and mathlib inventory (own commit)

The pre-audit picture is unusually favorable, and the audit's job is to verify it exactly, component by component, in `docs/sg_brun_sieve.md`:

1. `sgNu` (in `Sieve.lean`) — the multiplicative local density, `1/2` at `p = 2`, `2/p` at odd primes. Confirm this is exactly the `ρ(d)/d` the Brun machine needs, or state the conversion.
2. The CRT root-count machinery (`CRT.lean`: `natCard_sgZModRoots_eq_prod_rootCount_of_squarefree`, `sgZModRootCount_prime`, `prod_sgZModRootCount_primeFactors_le_two_pow_card`) — the exact distribution input: the count of `n ≤ x` with `d ∣ n(2n+1)` is `x·ρ(d)/d` plus an error bounded by the number of residue classes. Determine the exact form of this counting lemma the project already has versus what must be proved.
3. **The Mertens-type explicit bounds already in the project**: `primeReciprocalSum_le_eight_log_log_add_twenty` and the range-difference variants in `MertensUpper.lean`. These appear to be precisely the analytic input the tail estimate and the product lower bound need — verify what exactly they give, what regularity the sum `primeReciprocalSum` is defined over, and what conversions (prime floor sums, real-vs-nat) are already proved.
4. `sgSurvivor` / `sgSurvivorCount` / `sgSurvivorCount_cast_eq_siftedSum` and the survivor-structure lemmas in `AlmostPrime.lean` — the endpoint predicate already exists and is already connected to the sifted-sum framework. Determine whether Brun's machine should be built on the `siftedSum`/`BoundingSieve` framework or on a direct `Finset` expansion, and justify the choice.
5. The primorial API (`Nat.primorial` versus the LowerBound `sieveProduct` convention — inclusive versus exclusive `z` — reconcile and document), the `primeFactorsList` API, `pow_le_list_prod_of_forall_le`, and mathlib's Möbius infrastructure (`ArithmeticFunction.moebius`, `Nat.moebius` — compilation-test what exists at the pinned revision: inversion, multiplicativity, squarefree support).
6. The alternating binomial partial-sum identity in mathlib — compilation-test whether `Σ_{i≤r} (−1)ⁱC(j,i) = (−1)ʳC(j−1,r)` or anything close exists, in whatever generality.
7. What the upper-bound Selberg machinery does *not* give: state plainly which parts of `Sieve.lean`/`SelbergOptimal.lean` are upper-bound-specific and irrelevant here. Do not manufacture reuse.
8. The engineering: `check.sh` scan now covers `PsiQ2/*/*/*.lean`; confirm the new files sit at that depth or shallower, or extend the scan in the same commit that outgrows it.

The output is a table: component, status (reusable verbatim / needs adaptation / missing), exact declaration names.

## Workstream 3. The combinatorial core, proved in full (own commit)

Create the first new files in `lean/PsiQ2/SophieGermain/LowerBound/` (naming at the implementer's discretion, but files stay at the two-level depth the scan covers). Prove, with no analytic content anywhere:

1. The alternating binomial partial-sum identity for natural numbers.
2. The per-element evaluation of the truncated Möbius divisor sum for squarefree `m`: the `j = 0`, `1 ≤ j ≤ r`, `j > r` cases exactly as in Workstream 1.
3. The pointwise comparison theorem: for odd `r`, the truncated sum is a lower bound for the coprime-to-`P(z)` indicator; for even `r`, an upper bound. (Only the odd case is load-bearing for this brief; the even case is one line of the same proof and worth stating since the pair documents the machine.)
4. Whatever finite rearrangement lemmas the sieve machine of Workstream 4 needs: divisor-sum interchange over the primorial factors, squarefree support of divisors of the primorial, bounds `ω(d) ≤ r ⇒ d < zʳ` or whatever the exact truncation numerology requires.

Module docstrings cite the literature sections from Workstream 1 each piece implements. No `sorry` anywhere, including scaffolding — this has bitten twice before.

## Workstream 4. The dimension-2 sieve machine (own commit)

The exact, finite sieve algebra, still with no asymptotics:

1. The Legendre expansion for the Sophie Germain sieve: the survivor count as the exact untruncated Möbius-divisor sum of AP counts.
2. The arithmetic-progression distribution law for this sequence, exact and explicit: `|A_d| = x·ρ(d)/d + err` with `|err| ≤ ρ(d)` (or whatever the sharp elementary form is), proved from the CRT root-count machinery — this is where Workstream 2's audit pays off, and where integers being exactly equidistributed means no deep input enters.
3. Brun's truncated lower inequality for the survivor count: for odd `r`, `sgSurvivorCount x z ≥ Σ_{d|P(z), ω(d)≤r} μ(d)·|A_d|`, chained through Workstream 3.
4. The main-term/remainder decomposition: the right-hand side as `x·M_r(z)` plus a remainder sum whose per-term error control is exact, with the cardinality-and-size bound on truncated divisors.

Everything in this workstream is exact finite algebra — equalities and explicit-error inequalities for every `x`, `z`, `r`, not asymptotic statements. If a piece of exactness must be abandoned for a big-O formulation at this stage, stop and report; that is a design smell.

## Workstream 5. The asymptotic endpoint (own commit)

The analysis layer, ending in the brief's theorem:

1. The truncated main term compared to the Euler product: `M_r(z) = V(z) − tail` with the tail bounded via the existing explicit prime-reciprocal-sum machinery, in the parameter regime `r` large relative to `log log z`. Whatever Rankin-type or direct argument the Workstream 1 literature uses — implemented with explicit constants as far as the existing explicit Mertens input allows.
2. The product lower bound `V(z) ≫ (log z)⁻²` for the dimension-2 density (the factor `1/2` at the prime 2 included), from the same explicit input.
3. The parameter assembly: `r` and `z` as explicit functions of `x` witnessing the constraints (tail small against `V(z)`; remainder `o(x·V(z))`), with the classical sieve level.
4. **The endpoint theorem**, unconditional, in this shape or a strictly stronger one: there exist `c > 0` and `x₀` such that for all `x ≥ x₀`, `sgSurvivorCount x (z x) ≥ c·x·(log log x)²/(log x)²` — with `z x` the explicit sieve level named in the statement, and the rate whatever the machine actually delivers (the displayed rate is the expectation from the literature, not a commitment). If the chain yields explicit constants `c`, `x₀` at no extra cost, include them; if explicit constants would materially extend the brief, the asymptotic form is the deliverable and the gap is documented honestly in the report. The theorem is the project's first positive lower bound and must be unconditional — **if anything in this chain ends up black-boxed as a `Prop` hypothesis, the brief has failed; stop and report instead.**
5. The corollary the survivor-structure machinery already supports: since survivors have all prime factors of `n(2n+1)` above `z` and `n(2n+1) ≤ 3x²`-scale, the endpoint implies an infinitude statement for `n` with `Ω(n(2n+1))` bounded by a constant multiple of `log log n`. State and prove the honest form of this corollary, minding the `x`-versus-`n` dependence (dyadic or direct — whatever is true), and no stronger claim than the machinery supports. This corollary is the honest answer to "what is a positive survivor count worth": not bounded almost-primes, and the documentation must say so.

## Workstream 6. Documentation and freeze (own commits)

1. Complete `docs/sg_brun_sieve.md`: the literature verification, the reuse table, the design decisions and their justifications, the endpoint statement, and an honest cost retrospective — what the brief actually cost against the route document's "weeks-scale" prediction, since that calibration feeds the tier-2 estimate.
2. Update `docs/sophie_germain_notebook.md` with a Brief 45 section: the first positive lower bound, what it states exactly, what it does not state.
3. Update `docs/sg_lower_bound_route.md` minimally: annotate Brief A as done with a pointer, correcting nothing else.
4. Update the README status block to `brief-45` with one accurate sentence. No overclaiming anywhere: the words "almost prime" may appear only in the precise `log log`-growth sense the corollary supports.
5. Freeze: `lean/PsiQ2/FINGERPRINT_brief45.txt` covering the new declarations, wired into `check.sh`; all previous baselines pass unchanged. Extend `AxiomAudit.lean` with every new declaration — the audit must still print only `[propext, Classical.choice, Quot.sound]` everywhere. Run the full `check.sh` at the final state; report `CHECK_EXIT`.
6. Audit: `#check` the endpoint against its intended form; confirm the frozen tracks untouched (`git diff brief-44 HEAD` restricted to existing files outside `LowerBound/` shows only `AxiomAudit.lean`, `check.sh`/`fingerprint.sh` if touched, and documentation); secrets scan; working tree clean; nothing pushed beyond Step 0.
7. Create the local tag `brief-45` at the final commit. Do not push it.

## Constraints

- No `sorry`, no `native_decide`, no `set_option` hacks, no `axiom` declarations, anywhere including scaffolding. This brief has no black-boxed inputs by design — no `Conditional*` files should exist for it at all.
- No changes to any frozen theorem statement; no weakening or silent modification of anything existing.
- New Lean code lives in `lean/PsiQ2/SophieGermain/LowerBound/` at scan-covered depth. Existing files untouched except `AxiomAudit.lean`, scan/fingerprint wiring, and imports if project convention requires.
- No claiming the dimension-2 endpoint while proving the dimension-1 fallback, or vice versa — the report states plainly which was proved.
- No numerical experiment presented as evidence. Small numerics for sanity-checking finite lemmas are fine in scratch.
- No sources failing the Workstream 1 source rules carrying weight.
- Small green commits, one workstream item at a time. The library must build at every commit.
- Nothing is pushed except as instructed in Step 0.

## Out of scope

- The linear sieve, or anything toward tier 2. Brun's machine only.
- Any change to the upper-bound track, the paper, or the endpoint list of the closure script.
- Explicit-constant optimization beyond what the existing explicit inputs give for free.
- Numerical experiments.

## Report

Report per workstream, in the style of previous briefs: what was done, commit hashes, the literature findings with theorem numbers, the cross-system audit results, the reuse table outcomes, the exact endpoint statement machine-checked, which dimension was proved, all stalls and deviations, the cost retrospective against the route document's prediction, and the freeze/audit results including `CHECK_EXIT`.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths.
- If a workstream item cannot be completed as specified, stop at that item, document the exact obstruction, and finish what the spec permits. Do not improvise a weaker substitute silently.
