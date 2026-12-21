# Math Atlas: Brief 48

The Chen bridge: transparent obligations, the well-factorable interface, and the machine-checked map of what remains

This is a **bridge brief**: its purpose is not the strongest theorem the project can prove, but the reduction of uncertainty about the hardest remaining obstacle on the tier-2 route. Brief 44 machine-checked the finite combinatorial heart of Chen's weighting argument and chained it to a single black-boxed input; Briefs 45/47 delivered the unconditional Brun machine. The existing `ChenWeightedSieveInput` bundles everything — linear sieve, distribution estimates, switching, exceptions — into one opaque positivity comparison. This brief turns that monolith into a mathematically transparent, machine-checked map: every obligation named, every provable connection proved, every gap explicitly visible. **No analytic estimate is proved in this brief. Nothing is ported from anywhere. No Chen-type theorem is claimed.**

## Step 0. Push Brief 47 (do this first, own step, no code changes)

Brief 47 is complete and reviewed, but `master` is 6 commits ahead of `origin` and the tag `brief-47` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the six Brief 47 commits (`b0fd598` … `8c4043e`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-47` (the tag, pointing at `8c4043e37de87c1a0de4cb02f032ef7f4df8a0d4`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-47`. Report both hashes. If any push is rejected, stop and report.

For this brief's own tag `brief-48`: create it locally at the end, **do not push** it until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-48.md` unchanged.

## Workstream 1. Audit the existing Chen interface (own commit)

Produce `docs/sg_chen_bridge.md` §§1–3, before any other Lean in this brief:

1. **The obligation decomposition.** Read the actual `ChenWeightedSieveInput` and everything it bundles. Write down, as a transparent numbered list, every distinct mathematical obligation a proof of it would have to discharge: the linear sieve lower bound for the main sifted sum; the distribution input for the sifted sequence in arithmetic progressions (identify exactly: the sequence is `{2p+1 : p prime}`, so `2p+1 ≡ 0 (mod d)` is a *prime* AP condition — this is why the distribution input is Bombieri–Vinogradov-type and why the tier-1 integer-equidistribution shortcut cannot apply); the switched correction sums and their type-II content; the exception count. For each: the moduli, the ranges, the level of distribution, where well-factorability enters.
2. **The literature comparison — as a precise implication analysis.** Against Matomäki–Shao Hypothesis 6.3 and Theorem 6.4 (re-opened and re-read for this brief — never from memory): what exactly the published argument delivers quantitatively (the weighted sum `≫ x/(log x)²`-scale, the exceptions `O(x^{0.9})`, the parameters `z = x^{1/10}`-scale, `y = x^{1/3−ε}`), whether the existing input's parameters satisfy its own numerology constraints at those values, and — established by actual implication analysis, not adjectives — which of the three materially different situations applies: **stronger** (the published result implies the input, but the input demands more), **weaker** (the input follows from a weaker published statement), or **different** (neither formulation implies the other without additional hypotheses or transformations). The report must say which, with the proof or counterexample-shape of the claimed relationship.
3. **The stratification design.** The decisive architectural fact, stated honestly: distribution-level hypotheses **cannot** reach the weighted sum in this project today, because the connective tissue — the linear sieve machine — does not exist in the project. Design the hypothesis architecture with the dependency direction explicit:

   | Layer | Responsibility |
   |---|---|
   | L0 | Arithmetic sequence, local conditions and basic objects |
   | L1 | Elementary combinatorics and factorisation algebra |
   | L2 | Sieve-output-level estimates and weighted Chen obligations |
   | L3 | **The bridge between analytic distribution information and sieve outputs — the missing span** |
   | L4 | Distribution-level propositions: large sieve, Siegel–Walfisz, well-factorable distribution, type-I/II |

   The critical constraint: **L4 does not magically imply L2 — the missing L3 connection must be visible in the architecture, not papered over.** The design fixes the exact Lean statement shapes of every layer before any proof is written, and the acceptance discipline for the whole brief is: **every cross-layer implication is represented either by a proved Lean theorem or by an explicitly documented, named, unresolved obligation** — never by adjacency in a diagram.
4. **The exception-side observation, verified on paper.** Counting exceptions crudely — `#{p ≤ x prime : q² ∣ 2p+1} ≤ #{n ≤ x : 2n+1 ≡ 0 (mod q²)} ≤ x/q² + 1` — uses no prime distribution input at all. Verify on paper that the exception count is bounded elementarily at the literature's parameters, with every inequality written out, **and** — the substantive part — that the bound applies to the actual exceptional set of the Chen argument with its precise domain, not merely to a generic divisibility count. If correct, this obligation is **provable unconditionally in this brief**. If the verification fails, document why and keep it as a hypothesis.
5. Checkpoint: the document complete, the stratification fixed, every statement shape written. Only then Lean.

## Workstream 2. The well-factorable interface (own commits)

The central deliverable — a reusable formal framework, not an isolated theorem. Build in `SophieGermain/LowerBound/` (or a sibling location the design fixes):

1. **Definitions, faithful to the literature — never convenient for Lean.** Well-factorable sequences/coefficient systems, following Iwaniec's 1980 paper and [FI2010] chapter 12 — both opened and read, and **not assumed to use identical formulations**: if they differ in conventions or hypotheses, document the translation explicitly, line by line. Mandatory fidelity points:
   - **Level versus order are separate parameters** — never interchangeable terminology;
   - the factorisation property stated exactly: what factorisation is guaranteed, including the permitted ranges of the factors, for every decomposition of the level;
   - uniformity: the parameter dependence and quantifier structure of the source preserved exactly;
   - the weights: sign, support, and boundedness conditions of the published formulation preserved — a formally elegant definition that omits one of the literature's restrictions is worse than a less elegant but faithful one.
2. **The finite algebra, proved unconditionally.** Whatever the interface needs that is finite combinatorics: convolution factorisation properties, rearrangement of the weighted remainder sums under factorisation, triangle-inequality assembly, the interaction with sieve weights. The remainder rearrangements must be proved **without quietly assuming any distribution estimate** — they are finite identities, and their proofs must not smuggle in the analytic content they will eventually interface with.
3. **The remainder architecture.** Formal statements of the weighted remainder sums as they appear in the Chen application; the exact uniformity conditions the target theorem requires; the relationship — at the level of algebra, not analysis — between the remainder estimates and the pieces of the Chen weighting argument.
4. **Explicitly out of scope, stated in the file's docstrings**: the bilinear/type-II estimates themselves, the large sieve, Siegel–Walfisz, and any proof of a distribution estimate. The interface is the deliverable; the estimates are later programmes.

## Workstream 3. The analytic obligations, separated (own commit)

In the same document and as formal Lean statements (`Prop` definitions only, no proofs attempted):

| Component | Purpose | Priority |
|---|---|---|
| Large sieve | Controls distribution across moduli | High |
| Siegel–Walfisz | Handles small moduli | High |
| Well-factorable Bombieri–Vinogradov | The critical remainder estimate | Critical |
| Type-I estimates | One side of the bilinear structure | High |
| Type-II estimates | The harder bilinear contribution | High |

1. Each obligation as a precisely stated Lean `Prop` — not a paragraph, a formal statement — at the exact granularity the literature uses it, with the dependency graph among them made explicit. **Acceptance condition: every quantifier, parameter restriction and uniformity is explicit.** A distribution estimate averaged over moduli is not interchangeable with a pointwise estimate for every modulus; a well-factorable weighted remainder estimate cannot be replaced by a generic average remainder bound merely because both contain a sum over moduli. This is where WS1's fresh literature comparison is load-bearing.
2. Which components can in principle be proved independently of the others, documented.
3. **Do not start implementing any of the five.** Interfaces only. This is a hard constraint.

## Workstream 4. The bridge theorems, the consistency audit, and the map (own commits)

The acceptance content, in order of increasing difficulty, each checkpointed:

1. **The decomposition algebra** (L1): the weighted sum over the SG sequence connected to explicitly named sieve-type quantities by machine-checked identities/inequalities — the main sifted sum, the correction sums in their switched form, the exceptions — reusing the existing weighting-device infrastructure verbatim where possible.
2. **The exception bound, unconditionally** (L1 controlling an L2 obligation): the elementary count from WS1 item 4, machine-checked — but the Lean theorem must preserve the precise domain and exceptional set of the Chen argument; the generic divisibility estimate is the easy part, demonstrating that it controls the actual exceptional contribution is the theorem. If it stalls irrecoverably, it reverts to a hypothesis and the deviation is reported; do not let it consume the brief.
3. **The re-anchored conditional chain** (L2 hypotheses → conclusion): from the transparent sieve-output-level hypotheses — each one named for the literature piece that would discharge it — derive the weighted-sum positivity and chain it through the existing combinatorics to the infinitude conclusion. The old `ChenWeightedSieveInput` architecture is preserved untouched; the new chain is additional, and the relationship between old input and new hypotheses is either a machine-checked implication in whichever direction is true or a documented non-equivalence — never left implicit.
4. **The consistency audit — an explicit acceptance test, not a documentation nicety.** Hypotheses drawn from different stages of the sieve literature can be individually well-formed yet jointly vacuous. Required: (a) extract every parameter inequality appearing in the hypothesis set; (b) identify shared parameters; (c) determine whether a simultaneous admissible range exists — the canonical failure is one proposition demanding `Q ≤ x^{1/2−ε}` while another demands `Q ≥ x^{1/2+δ}`; (d) prove the elementary compatibility statements in Lean where practical — at minimum, exhibit (or refute the existence of) parameter values satisfying every constraint simultaneously, with the literature's own parameters as the first test case; (e) mark any unresolved compatibility as an explicit blocker in the map, stated in the report. A conditional theorem whose hypotheses cannot be jointly satisfied is vacuous, and the map must say so if so.
5. **The machine-checked map** — the brief's defining deliverable: a single module (or clearly named cluster) collecting every obligation with the exact acceptance standard:

   | Requirement | Evidence |
   |---|---|
   | Each analytic obligation exists | Lean proposition |
   | Factorisation algebra supports the remainder interface | Proved implications |
   | Remainder interface connects to the sieve-output layer | Proved implication **or explicitly named gap** |
   | Existing `ChenWeightedSieveInput` relates to the new formulation | Proved implication or documented non-equivalence |
   | The L3 missing span is visible in the dependency structure | A named `Prop`/gap declaration, referenced by both sides |
   | Final Chen conclusion remains conditional | Explicit theorem dependency, inspectable |

   A file of `Prop` definitions with a prose diagram is a machine-readable catalogue, not a machine-checked map, and does not meet the standard. The test: it must be impossible, reading the dependency structure, to confuse *distribution estimates* with *the weighted Chen inequality* — the missing bridge must be visible in the actual dependencies.

## Workstream 5. Freeze and audit (own commits)

1. Notebook Brief-48 section with the strict honesty frame: the chain is conditional, the obligations are unproved, no Chen-type theorem is claimed, the exception bound (if proved) is unconditional but is not a lower-bound sieve result.
2. Route document dated pointer note; README status block, one accurate sentence.
3. `FINGERPRINT_brief48.txt` covering all new declarations; `AxiomAudit.lean` extended; scan depth extended if new paths require. Frozen tracks untouched: the Brief-44/45/47 files bit-identical (new work in new files, except spec-permitted `AxiomAudit.lean`/`check.sh`).
4. Full `check.sh` at the final state; report `CHECK_EXIT` and the piecewise verification.
5. Create the local tag `brief-48`. Do not push it.

## Constraints

- No porting or referencing-as-code of the external linear-sieve project — Brief 46 established it does not supply the well-factorable remainder anyway; the interface work in WS2 is built from the papers, not from their code.
- No optimisation of the Brun constants — that door is closed.
- No proof attempt on any distribution estimate, large-sieve statement, Siegel–Walfisz statement, or type-II bound — interfaces only. If a piece of finite combinatorics unexpectedly closes one of the small algebraic obligations, that is welcome and reported; it is not the same thing.
- The conditional/unconditional distinction is load-bearing: every theorem's docstring states plainly which it is.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- Any claim of Chen's theorem or an unconditional almost-prime result.
- The linear sieve machine itself — its absence is precisely what the map records.
- Implementation of any WS3 component.

## Report

Per workstream: the obligation list as written; the implication-analysis verdict (stronger / weaker / different — with evidence); the stratification actually built and whether WS1's design survived contact with the formalization; the literature-formulation comparison for the well-factorable definitions; which pieces of the exception bound and decomposition algebra closed; the consistency audit's outcome — including the literature parameters as test case; the final form of the machine-checked map against its acceptance table; all stalls and deviations; freeze and audit results.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths.
- If a workstream item cannot be completed as specified, stop at that item, document the exact obstruction, and finish what the spec permits. Do not improvise a weaker substitute silently.
