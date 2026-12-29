# GT Track: Brief 13

The sharpness of Lemma 6′, round one: joint consistency of the worst cases, exact index-and-drop arithmetic, the action constraint, and the first exact extremal examples

This is a **verification-and-scoping brief. No `.lean` file is touched and the paper is not edited.** It executes the first step of the sequence proposed in `docs/gt_lemma6_sharpness.md` (written 2026-12-27, committed at `1d4fe30`), which the executor must read in full before anything else. That document decomposed the machine-checked proof of Lemma 6′ into six loss points, quantified part of the arithmetic slack by exact computation, and posed the five realizability questions Q1–Q5. **Nothing in that document is verified beyond what its labels say, and nothing in this brief may assert a strengthening of Lemma 6′ as established.** The brief's job is to answer the cheap decisive questions exactly, produce the first exact extremal data, and price what a proof brief could honestly achieve.

Read `AGENTS.md` first, in particular: *Frozen means frozen*, *Honesty framing is part of the mathematics*, *Literature claims require opened sources*, *Documentation conventions*, *Git discipline*. Do not call anything new, novel, or a discovery.

## The situation, precisely

Theorem 8 of the paper needs `c(q) > τ(q)` solely to close the non-normal-or-non-centralising-Sylow case, which is bounded by Lemma 6′ (`psiRatio_le_of_nonnormal_cyclic_sylow`) at the ceiling `τ(q)`. The scoping document established, by exact computation over the primes 5 ≤ q ≤ 100, q < r ≤ 300:

- the proof's worst case `t = 2r + 1` for the centraliser indices is arithmetically realised in only 26 of 1022 (q, r) pairs where any valid index exists, concentrated at q = 5;
- the τ-regime is arithmetically vacuous — no valid `n_r < qr` exists — at 490 of 1104 pairs;
- the drop factorisation's worst shape `t = q²` is arithmetically excluded in every case (`q² ≡ 1 (mod r)` is impossible for prime `r > q`), and realisable drops run from 0.67 down to 0.001 of the proof's uniform bound;
- the central and full-order terms are the dominant ones (both ~1/q²); the low-order term, which the index size improves, is lower-order.

It also recorded the action constraint: for `P = C_{r^a}` to act on an r′-group M whose primes lie in `[q, r)`, small orbit lengths are constrained by the multiplicative orders of those primes modulo `r` — worked informally at the (5, 17) example, where the arithmetic allows `n_r = 35` but the orders of 5, 7, 11 modulo 17 are all 16 and only 13 has order 4. **That example was sketched, not verified; verify it.**

## What is in and out of scope

- **IN**: the exact equality chain of the machine-checked proof (read-only); exact computation of the index, drop, vacuity and action-constraint arithmetic; attempted explicit construction of extremal examples at small non-vacuous pairs, with exact `ψ′` computed for whatever is constructed; the decision matrix for a possible proof brief.
- **OUT, explicitly**:
  - Every `.lean` file, fingerprint, baseline, `check.sh`; no Lean build is run.
  - The paper (`paper/`) and its docx; the reviewer decides what, if anything, the outcome means for it.
  - Frozen documents. `docs/gt_lemma6_sharpness.md` is a **living** document: extend it additively (new sections or clearly dated additive notes); do not rewrite its existing text except to correct a demonstrated error, and if you correct one, say so in the commit message.
  - The Sophie Germain paper and the sieve track: frozen in this repository.
  - Any literature work beyond what the elementary arguments need. The group theory in play is elementary; if the executor finds it needs a published fact (e.g. on automorphism groups of abelian groups or primitive group actions), the source is **opened and read at the relevant theorem** or the fact is marked UNVERIFIED and derived by hand instead.

## Step 0. Foundation

1. `git status` clean apart from this spec itself, untracked. Report `HEAD`, `origin/master`, and the positions of tags `gt-brief-07`…`gt-brief-12`, local and remote. **Expected positions**: `HEAD` = `origin/master` = `1d4fe30` (the scoping-document commit); tags `gt-brief-07` through `gt-brief-12` present both locally and on the remote. If anything differs, stop and report; do not repair. Do **not** push or move any tag.
2. Reproduce the scoping document's headline numbers before relying on them: run `python3 scripts/gt_lemma6_sharpness_scan.py` and confirm the counts (26 of 1022 worst-case-realised; 490 of 1104 vacuous; the sample drop ratios). Report the output verbatim. If any number differs, stop and report.
3. Verify the informal (5, 17) action-constraint example exactly: the multiplicative orders of 5, 7, 11, 13 modulo 17 (compute, do not copy); the conclusion that a faithful action of `C_17` on a `{5, 7, 11, 13}`-group requires structure of order at least `13⁴ = 28561` in M. State precisely what was verified and what the verification assumes about how automorphisms of order 17 can act on each piece; if the step "cyclic factor ⇒ impossible, so composite structure" needs care (it does — the action is on M as a whole, not factor by factor), say exactly what the correct elementary statement is.

## T0. Housekeeping (one own commit)

**Commit `specs/gt-brief-13.md` unchanged.**

## Workstream 1. The exact equality chain and joint consistency (Q1) (own commits)

This is the cheapest potentially-decisive question and goes first.

1. Read `psiRatio_le_of_nonnormal_cyclic_sylow` and its supporting lemmas in the Lean development (locate the file; do not trust the spec or the paper for the machine-checked proof's exact shape — the paper's presentation and the formalised proof may organise the terms differently). Extract, as a displayed chain in the document, every inequality step of the proof in the order the formalisation uses them, each annotated with: what bound is used, what would have to hold for equality, and whether the equality conditions of separate steps are visible in the proof term or require fresh reasoning.
2. **The joint-consistency question, answered as ordinary mathematics with every step displayed**: the central term is maximal when `e = a − 1` (large central r-part); the full-order term is maximal when `n_r` is a small bottom-prime composite; the low-order term is maximal when many low-order elements have small centraliser indices. Can these hold simultaneously in one group? In particular, work out: if `e = a − 1` (so `Z_r` has order `r^{a−1}`), what does the conjugation action look like — note that a central `r^{a−1}` inside `P ≅ C_{r^a}` is the unique subgroup of order `r^{a−1}`, so the low-order elements *are* the central ones up to the top layer. Does that already collapse the low-order term's worst case against the central term's? Display the reasoning; do not hand-wave it.
3. The output is a verdict, one of: **the three worst cases are jointly inconsistent** (with the exact inconsistency displayed and the implied constant-factor improvement computed exactly); **they are consistent in general but inconsistent in the τ-regime** (same display); **no inconsistency found** (with the obstruction stated precisely — this is information, not failure). Mark plainly what is machine-checked today, what is ordinary rigorous mathematics in the document, and what is a heuristic.

## Workstream 2. The exact arithmetic, upgraded (own commits)

Extend `scripts/gt_lemma6_sharpness_scan.py` or add new committed scripts; every computation exact; all ranges stated; runtime reported. Results go into the document with tables, not prose.

1. **The exact drop optimisation**, replacing the scoping document's flagged approximation. For each (q, r) in the scan range, the realisable worst-case drop is a finite arithmetic optimisation: the maximum of `t·ψ(s/t)/ψ(s)` over valid composites `t ≡ 1 (mod r)` with factors in `[q, r)`, where the exponent alignment in `s` is adversarial. State the exact quantity being optimised (the per-prime factor `ℓ^j·ψ(ℓ^{b−j})/ψ(ℓ^b)` depends on both exponents; determine and prove by hand the `b` that maximises it — the scoping document guessed `b = j` and flagged the guess; settle it). Report the true maximum per pair and the ratio against `(q+1)²/q⁴`, and where the worst ratios occur. If the optimisation is not finite as stated, say exactly why and what finite restriction makes it finite.
2. **The action-constraint minimum (Q2), exact form.** For `P` of order `r` acting on abelian r′-groups with primes in `[q, r)`: compute, per (q, r) pair, the minimum order of a group M admitting an action with a nontrivial orbit of given length, and the minimum nontrivial orbit length achievable at all, as far as elementary reasoning carries it. The key quantity is the multiplicative order of each available prime ℓ modulo r and the structure of `Aut` of the pieces. State precisely which parts are theorems (elementary, displayed), which are computations, and which are open. Nonabelian M is out of scope for the computation; say what that restriction costs.
3. **The vacuity scan, extended and exact**: extend the (q, r) range as far as is cheap (state it), and for non-vacuous pairs record the smallest valid `n_r` alongside the minimum group order it forces (`n_r` divides `s`, and `q²` divides `s`, so `|G| ≥ r·lcm(n_r, q²)` — verify this reasoning). Cross-tabulate: which non-vacuous small pairs even admit groups small enough for the SmallGroups library (order ≤ 2000, or whatever the actual library coverage is — check, do not assume)?

## Workstream 3. The first exact extremal examples (Q5) (own commits)

1. Check whether GAP is available on the machine (`gap --version` or equivalent); report what is found. If it is, use it for verification of whatever is constructed by hand, recording the exact commands. If it is not, everything is hand computation — say so.
2. **The (5, 17) target.** The arithmetic allows `n_r = 35`; the action constraint (verified in Step 0) forces large structure. Either construct an explicit group in the Lemma-6′ shape at (5, 17) — smallest possible order, the action displayed exactly — and compute its `ψ′` exactly (rational arithmetic, cross-checked by an independent computation path where cheap), or demonstrate precisely what obstructs the construction at small orders. Both outcomes are results for the document; a failure to construct is not a failure of the workstream, but a failure to say *why* is.
3. Compare whatever exact values are obtained against `τ(5)` and against the realisable arithmetic bounds of Workstream 2. The comparison is the calibration: how far is the worst realized example from the ceiling? Do not generalise from one or two examples; present them as data points.
4. If (5, 17) resists, take the easiest non-vacuous pair instead (smallest forced order from Workstream 2.3) and do the same. Report which pairs were attempted, in what order, and what each yielded.

## Workstream 4. The decision matrix and recommendation (own commit)

**Entry condition: Workstreams 1–3 complete.** Add to the document:

1. **What a strengthened Lemma 6′ could now honestly say**, in scenarios: (A) Q1 inconsistency confirmed — state the exact improved bound and what its proof would need; (B) no inconsistency but the action constraint generically excludes small indices — state what a uniform improvement would have to establish; (C) examples realized close to the realisable arithmetic bounds — the negative outcome, the ceiling nearer sharp than hoped; (D) mixed or inconclusive — state what is missing. For each scenario, the exact consequence for the arithmetic input of Theorem 8 (what the witness condition would relax to, if anything) computed honestly, and what it would mean for the paper — draft wording lives in the document, not in the paper.
2. **The cost of a proof brief**, scenario by scenario, priced in lines with the gt-brief-07 calibration (about 38% over the top of range overall; certificate-heavy work priced pessimistically). Say what the Lean statement shape would be, where it would live (additive, alongside `psiRatio_le_of_nonnormal_cyclic_sylow`, frozen declarations untouched), and what the audit registration would involve.
3. **The recommendation, evidence and recommendation separated**: proceed to a proof brief or not; if yes, targeting which scenario; if not, what would have to be true first. "Do not proceed" is a legitimate recommendation and must be argued on the evidence if made, not avoided.

## Constraints and reporting

- **Nothing is proved in Lean; no `.lean` file is created or modified.** The diff against the starting commit touches only `specs/gt-brief-13.md`, `docs/gt_lemma6_sharpness.md`, `docs/INDEX.md` (only if the document's description needs updating), and scripts under `scripts/`. Show `git diff --name-only <start> HEAD` at the end; any other path is a defect. No Lean build is run.
- **Stop-and-report conditions** (do not patch around): the Step-0 reproduction fails; the equality chain as machine-checked does not support the loss decomposition of the scoping document (say exactly where); the drop optimisation is not finite as posed; the action-constraint analysis needs a non-elementary input that cannot be opened; any claim of the scoping document found false. Each is listed with evidence.
- **Honesty**: nothing here is a theorem of the repository. The report states plainly, for every substantive claim, whether it is exact computation (with the script and range), ordinary mathematics with displayed steps, or heuristic. Do not weaken or strengthen any statement to make a step close. The negative outcome (scenario C) is as valuable as any other and must not be softened.
- Commits: spec; then the workstreams in order, each piece its own commit; standard `Generated with [Devin]` trailer. Tag **`gt-brief-13` created locally at the last commit, not pushed**; master pushed through the penultimate commit per convention.
- Final message: the Step-0 positions and reproduction output; the equality-chain extraction summary; the Q1 verdict with the exact inconsistency or obstruction; the exact drop optimisation results; the action-constraint minimum results; the vacuity cross-tabulation; the extremal-example data (constructions or obstructions, exact `ψ′` values, GAP status); the scenario matrix with costs; the recommendation; the `git diff --name-only` output.

## Review addendum (2026-12-27): the Workstream-1 stop is resolved

The executor stopped in Workstream 1 on two defects in
`docs/gt_lemma6_sharpness.md`, exactly as the stop-and-report conditions
require. The reviewer verified both against the machine-checked proof and
corrected the document (see its new §10): the congruence `t ≡ 1 (mod r)` *is*
used in the proof, but only through the two coarse consequences
`t ≥ 2r + 1` and the compositeness of `t` — never through its sharper
arithmetic content; and the loss decomposition omitted a seventh loss, now
recorded as L7 (the generator-counting enlargement in
`sum_generator_primePower_weighted_le`).

Workstream 1 proceeds with the following amendments:

1. The exact machine-checked chain — not the document's table — is
   authoritative, as already instructed. The corrected table is the
   reviewer's prior, nothing more.
2. L7 is part of the extraction and of the joint-consistency analysis. In
   particular, verify or refute the two reviewer observations in the
   document's §10: (i) generator-order elements lie in exactly one Sylow
   each, so their exact order-sum is `nᵣ·φ(rᵃ)·rᵃ` and no intersection
   overcounting applies to them; (ii) the ratio `psiC(rᵃ)/(φ(rᵃ)·rᵃ)` is
   asymptotic to `1 + 1/(r²−1)`. If both hold, quantify what remains of L7
   (the enlargement's central and low-order content) and say where the
   significant slack in the full-order term actually sits.
3. Everything else in the spec is unchanged. The stop-and-report conditions
   remain in force for anything further.
