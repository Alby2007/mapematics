# Math Atlas: Brief 49

Consolidation and the L3 transformation specification: close the exception-dominance obligation, then specify exactly what the missing linear-sieve span requires

This brief does two things. First, it closes the one outstanding unconditional obligation Brief 48 deferred: the exception-dominance comparison, machine-checked at its actual consumption site. Second — the centerpiece — it answers precisely one question: **what exact mathematical theorem would turn the well-factorable distribution estimates into the four L2 sieve-output hypotheses?** Not a broad statement about linear sieves — the actual transformation, specified per hypothesis, with the formalization costs separated and priced. The brief ends in a decision document, not an implementation. **No part of the linear sieve machine is implemented. No distribution estimate is touched. No Chen-type claim is advanced.**

## Step 0. Push Brief 48 (do this first, own step, no code changes)

Brief 48/48a is complete and reviewed, but `master` is ahead of `origin` and the tag `brief-48` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the Brief 48 and 48a commits (`302a0c4` … `88b89eb`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-48` (the tag, pointing at `88b89eb5720dc98c44100b19acdce6e8d7d5d9b2`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-48`. Report both hashes. If any push is rejected, stop and report.

For this brief's own tag `brief-49`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-49.md` unchanged.

## Workstream 1. Close the exception-dominance obligation (own commits)

Convert `chen_exception_dominance_open_item` from a named blocker Prop into a proved theorem.

1. **Compilation-verify the asymptotic ingredients first** — the Brief-47 discipline: mathlib's `log`-vs-`rpow` little-o comparisons at the pin, their exact names and shapes, before any proof attempt. Anything absent is a costed sub-deliverable, not a surprise.
2. **The witness** is the literature-scale parameter function `z(x) = ⌊x^{1/10}⌋`-shape (exact floor form chosen for machine convenience and documented). The theorem, unconditionally: `z` tends to infinity, and for every positive constant `c`, eventually `(2x+1)/(z(x)−1) < c·x/(log x)²` — exactly the open item's shape.
3. **Three requirements, verbatim from the review**:
   - The exact `chenExceptions` bound is used — the chain is `chenExceptions.card ≤ (2x+1)/(z−1)` (already proved) feeding this dominance comparison, never a convenient substitute set.
   - The comparison is made at the actual consumption site — `dominance_of_open_item` and `weightedSum_gt_exceptions_of_sieveOutput`, machine-checked end to end.
   - The threshold is explicit in the existential sense: the eventually-proof is built by explicit inequality chaining so that a threshold `x₀(c)` is extractible in principle — its numerical value need not be optimised, but the proof may not be a nonconstructive compactness argument.
4. **Joint compatibility.** The exhibited `z` must also satisfy the chain's other elementary constraints, machine-checked or explicitly documented: `z(x) ≥ 2` eventually, and the numerology `z·y³ > 2x+1` eventually at the literature-scale `y(x) = x^{1/3−ε}`-shape with `ε` in the polytope the consistency audit machine-checked. The point is non-vacuity of the *joint* constraint system, not the dominance property in isolation.
5. **The map updated.** The blocker reference in the machine-checked map and the consistency audit is replaced by the theorem; `docs/sg_chen_bridge.md` records the closure as a dated addendum — correction-visible, never silent.

## Workstream 2. The L3 transformation specification (own commits)

Produce `docs/sg_l3_transformation.md`. The question, answered at instantiation granularity: what exact mathematical theorem turns the well-factorable distribution estimates into the four L2 sieve-output hypotheses?

1. **Four separate instantiation chains — not one generic application.** The main sum S1 and the correction sums differ in kind: S1 consumes the linear sieve *lower* bound (`f(s)`); the correction sums consume *upper* bounds (`F(s)`); the switched corrections are sieved at a *different level* (`x^{1/6}`, sieve parameter `s = 3−6ε` — Brief 48's audit already documented this). Treating the four as one theorem-application would obscure exactly the differences that matter. For **each** chain document, against the literature re-opened and re-read (never memory):
   sieve dimension; local density function (exact shape at the instance); sieve level; sifting parameter `z`; resulting `s`-value; main-term expression (including how the singular series and the `x/(log x)²` scale arise); remainder structure (exactly which well-factorable form is consumed); required uniformity (quantifiers, parameter dependence); and the exact L2 proposition in `ChenSieveOutputChain.lean` the chain would discharge.
2. **The delay-differential-equation cost separation.** The sieve functions `F(s), f(s)` are not closed-form expressions — they are defined by delay differential equations with regime structure and initial conditions. The investigation must separate three costs explicitly: **(a)** formalising the DDE definitions and basic properties; **(b)** proving the required inequalities for `F(s)` and `f(s)`; **(c)** connecting those inequalities to the arithmetic sieve theorem itself. These are separate tasks with separate price tags — and the document must state plainly that a successful formalisation of the functions is not a completed linear sieve.
3. **Mining Brief 46.** The external audit is the reference point: a full-strength formalisation of Iwaniec's 1971 machine exists, with the classical remainder condition. Answer five questions precisely: which definitions and results are reusable mathematically; which depend on the classical remainder hypothesis; which survive replacement by well-factorable remainder estimates; what additional machinery the adaptation requires; whether the external project's PNT dependency and mathlib-version mismatch affect reuse. The key question is not whether a linear sieve has been formalised — it has — but **how much of the machine survives when its remainder input changes to the one Chen actually needs**.
4. **The reuse matrix — a required formal deliverable**, in exactly this shape (rows extended as the investigation requires):

   | Mathematical component | Existing formalisation | Remainder condition | Reusable? | Adaptation cost |
   |---|---|---|---|---|
   | Sieve weights | external project | classical | to establish | |
   | Linear-sieve main term | external project | classical | to establish | |
   | `F(s)` | external project | classical | to establish | |
   | `f(s)` | external project | classical | to establish | |
   | Well-factorable remainder interface | PsiQ2 | well-factorable | yes — existing work | |
   | Distribution-to-sieve bridge | missing | well-factorable | to build | |

   Every "to establish" must be resolved to a real verdict by the end of the brief — the matrix may not ship with open cells.
5. **The decision document.** The investigation ends in a priced comparison of the three paths: **(a)** formalise the required linear-sieve machinery; **(b)** build the large-sieve and distribution foundations; **(c)** revise the Chen architecture if the transformation analysis shows the published theorem needs a materially different interface. Each costed against the evidence gathered — per-component, with the uncertainties named. The decision itself is the reviewer's and the user's, not this brief's; the document's job is to make it makeable.
6. **Hard gate: specification, not implementation.** Lean statement skeletons in the established obligation style are permitted where shapes are precise enough (they sharpen the document); **no proof work on any piece of the machine** — not even "easy" pieces. If a piece turns out to be trivially closeable, it is named and deferred, not closed.

## Workstream 3. Freeze (own commits)

1. Notebook Brief-49 section with the strict honesty frame: the exception dominance is an asymptotic comparison theorem, not a sieve result; the L3 document is a specification, and nothing about the chain's conditional status has changed.
2. Route document dated pointer note; README status block, one accurate sentence.
3. `FINGERPRINT_brief49.txt` covering all new declarations; `AxiomAudit.lean` extended. Frozen tracks untouched: all Brief-44/45/47/48 files bit-identical except spec-permitted `AxiomAudit.lean`/`check.sh` — and the one spec-sanctioned modification: `ChenConsistency.lean` and the map files exactly as the blocker closure strictly requires.
4. Full `check.sh` at the final state; report `CHECK_EXIT` and the piecewise verification.
5. Create the local tag `brief-49`. Do not push it.

## Constraints

- Everything at standard axioms; no `sorry`, `native_decide`, new axioms, or soundness-weakening `set_option`s.
- No implementation of the linear sieve machine or any fragment of it — WS2 item 6 is a hard constraint, not a preference.
- No large-sieve work — that brief (the pre-draft at `specs/math-atlas-brief-50-draft.md`) is independent and unaffected by this one; do not touch that file.
- No proof attempt on any distribution estimate or other obligation.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- The fork decision itself — this brief produces the evidence, not the verdict.
- Any amendment to the L2/L4 architecture beyond what the blocker closure strictly requires.
- Numerical optimisation of the dominance threshold.

## Report

Per workstream: the dominance theorem as machine-checked, the witness shape, the asymptotic ingredients used, the joint-compatibility evidence; the four instantiation chains in summary; the DDE cost separation as priced; the reuse matrix final state with every verdict resolved; the decision document's costing summary; all stalls and deviations; freeze and audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths.
