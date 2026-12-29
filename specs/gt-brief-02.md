# GT Track: Brief 02

The odd-`q` second-maximal inequality — machine-checking `Thm9StatementOdd`

This is the first **proof** brief of the group-theory track. gt-brief-01 extracted the two unformalized dependencies of Corollary 2 into `docs/gt_dependencies.md` and decomposed the mission-critical path into two proof briefs, ordered by the strict one-way coupling: [5]'s proof of Theorem A opens by consuming [4]'s bound, so the second-maximal inequality comes first. This brief discharges the first half: Herzog–Longobardi–Maj [4], Proposition 6 (= Theorem 4, = Theorem 9 of [5]), **at odd `q` only** — the exact form Corollary 2 consumes. The extraction document is the authoritative proof text: the line-by-line proof is `docs/gt_dependencies.md` §2.4, the dependency inventory with project statuses §2.6, the scoping decision §4.1, the reuse map §4.2, the costing §4.3, the elementary-attack verdicts §4.4, and the gap list §4.5. This brief implements that extraction; it does not re-extract. The honesty frame is unchanged throughout.

## Step 0. Foundation verification and the gt-brief-01 tag push (own commit if anything must change)

1. `git status` clean; master at `042ce66` matching `origin/master`; local tag `gt-brief-01` at `042ce66`.
2. **Push the gt-brief-01 tag**: the review of gt-brief-01 has passed, so `git push origin gt-brief-01` is the first action of this brief — this is the workflow's tag-publication step.
3. `cd lean && bash PsiQ2/check.sh` — report `CHECK_EXIT`. Nothing should have drifted; if anything did, stop and report.

## T0. Housekeeping (own commit)

Commit `specs/gt-brief-02.md` unchanged. Nothing else in this commit.

## Workstream 1. The target registration (own commit)

Register the exact target, additively, in the project's encoding idiom. **The statement text is fixed verbatim** — this is the consumption-driven contract; deviation in the statement is a stop-and-report event, never a silent adjustment:

```
def Thm9StatementOdd : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    psiRatio H ≤ hlmF ((Fintype.card H).minFac : ℚ)
```

1. Place it in `General/Statements.lean` immediately after `Thm9Statement`, additively — no existing declaration is edited, reordered, or re-implemented. Frozen means frozen: `Thm9Statement` itself stays byte-identical.
2. The docstring follows the file's existing idiom and states plainly: this is Herzog–Longobardi–Maj [4], Theorem 4 (the inequality half; there restated as Theorem 9 of [5]), scoped to odd-order groups because the `q = 2` case passes through the unformalized `7/11` theorem of the 2018 paper and is never consumed by the project; the equality classification (Proposition 7 of [4]) is not part of the statement. No "new"/"novel" wording anywhere.
3. At this point the statement is an unproven `Prop` encoding exactly like `Thm9Statement` — commit it alone, with the build green. Do **not** yet register it in any fingerprint or obligation list as proved.

## Workstream 2. The arithmetic certificate layer (own commits)

The extraction prices the variable-prime polynomial comparisons as the least predictable part of the brief (friction (i) of §4.3), so they go first, before any group theory depends on them. Everything needed is displayed with its cancellations in §2.4; the certificates are guided, not searched. Suggested shapes — adjust the form, not the strength:

1. `hlmF_step4_comparison`-class: for odd primes `q < p` with `p ≥ q + 2`, the Step-4 index arithmetic — `(q⁴ − q³ + q − 1)p > q⁵ + 1` at `q ≥ 3` and its consequence chaining `(∗)` to `[G : ⟨x⟩] < p`. Note the exact algebra of §2.4 Step 4, including the chain `(q⁴ − q³ + q − 1)(q + 2) > (q⁴ − q³)(q + 2) = q⁵ + q⁴ − 2q³ > q⁵ + 1`.
2. `hlmF_step3_comparison`-class: the Step-3 prime-power comparison — the displayed cancellation reducing to `q⁴(q³ − q² − q + 1) ≤ (q³ − q² − q + 1)n²` with the factorizations exactly as extracted, at `q ≥ 3` and `n` a power of `q` with `n ≥ q²`.
3. `hlmF_step11_comparison`-class: the Step-11 final comparison of §2.4 Step 11, in the exact form the assembly consumes it.
4. Any auxiliary rational identities the certificates share (the `f(q)` unpacking `(x⁴+x³−x²+1)/(x⁵+1)` at integer `q`, the `ψ(C_{q^a})` closed-form instances of the machine-checked `psiC_prime_pow`).

Each certificate is its own small lemma; `norm_num`/`nlinarith`/`polyrith`-style proof, no new machinery. If any certificate resists beyond reasonable effort, that is exactly the predicted friction — display the algebra further (the extraction already does most of it) rather than reaching for machinery, and say what was needed in the report.

## Workstream 3. The prime-power case (own commits)

Step 3 of the extraction: for `G` a non-cyclic `q`-group (order a power of the single prime `q ≥ 3`), if some `x` has index exactly `q` then the coset count gives the contradiction with `ψ(G) > f(q)ψ(C_n)`. This is the one genuinely new *counting* argument of the brief, though its shape is the project's own index-machinery shape. Suggested target, per §4.5:

- `psi_le_primepow_of_index_eq_minFac` — the coset-count bound in project notation: for a non-cyclic `q`-group with a cyclic subgroup of index `q`, `psi G` is at most `psiC (n/q)` plus the non-generators' contribution `(q−1)/q · n · (n/q)`-shape, with the order bound `o(g) ≤ n/q` for every element justified by non-cyclicity.

Prove in stages, each its own lemma: the coset decomposition of the sum; the per-element order bound; the cyclic-subgroup substitution `psiC` of the machine-checked `psi_of_cyclic`; the assembly into the rational estimate; closure by the Workstream-2 certificate. The index being exactly `q` — the deduction from `< q²`, a power of `q`, and `≠ 1` — is part of this workstream.

## Workstream 4. The descent assembly (own commits)

Steps 4–8 of the extraction, in the case `p > q`. Almost everything here is machine-checked reuse — the workstream is assembly, and the honesty of §4.2's map should be visible in the proof structure:

1. **The index estimate**: from `(∗)` and the Step-4 certificate, `[G : ⟨x⟩] < p`.
2. **Normal cyclic Sylow**: `General/SylowSmallIndex.lean` is machine-checked in exactly this shape — a small-index cyclic subgroup leads to a normal cyclic Sylow `p`-subgroup. Apply it; do not re-prove it.
3. **The induction spine** — `hlm_prop6_induction` of §4.5: the well-founded induction on the largest prime divisor `p = (Fintype.card G).maxPrimeFac`, reducing to the descent chain. This is the brief's packaging spine and the second named friction point: the strict descent `maxPrimeFac (G/P) < p` must be packaged cleanly. Termination arguments in this project cost disproportionately — budget for it, keep the induction structure as thin as possible, and do not entangle it with the group theory.
4. **Descent to the quotient**: AAI Corollary B (`psi_le_mul_complement_and_eq_iff_centralizer` in `General/CyclicMaximality.lean`) with the cyclic multiplicativity gives `ψ(G/P) > f(q)ψ(C_|G/P|)`; the induction hypothesis forces `G/P` cyclic.
5. **The semidirect decomposition**: Schur–Zassenhaus (`Subgroup.exists_right_complement'_of_coprime`, mathlib, already in use in the project's assembly layer) gives `G = P ⋊ F` with `F ≅ G/P` cyclic, coprime orders.
6. **The strict semidirect estimate** (Step 8): `Z = C_F(P)`; the decomposition into the trivial-action and fixed-point-free parts, using the machine-checked exact identity `psi_eq_of_isComplement_and_fixedPointFree` and the dichotomy `mulAut_trivial_or_fixedPointFree` (`General/CoprimeActions.lean`) in the form §2.4 Step 8 extracts them.
7. **The `|P|/ψ(P)` estimate** (Step 9) and **the cyclic divisor drop** (Step 10): the machine-checked `psiC_div_le_inv_quad_of_prime_dvd_div` (`General/CyclicPrimeDrop.lean`) plus the `R(ℓ,b)` arithmetic, packaged as `psiC_ratio_drop_exact` of §4.5 — the underlying drop is machine-checked; this is the packaging in the exact form consumed.

## Workstream 5. Final assembly (own commit)

`theorem thm9StatementOdd_proved : Thm9StatementOdd.{u}` — unconditional, empty premises, the workstreams assembled along the extraction's contradiction architecture: assume `ψ(G) > f(q)ψ(C_n)` for a non-cyclic odd-order `G`; induct on the largest prime divisor; Step 2's averaging (the machine-checked `exists_zpowers_index_lt_*` family with the T1 input `minFac_div_maxPrimeFac_succ_le_prod_prime_ratio`) yields `(∗)`; the prime-power case closes at `p = q`; otherwise the descent assembly closes through Step 11's certificate. Then:

1. `#print axioms thm9StatementOdd_proved` shows exactly `[propext, Classical.choice, Quot.sound]` — nothing else.
2. The docstring states plainly: unconditional, standard axioms, the odd-`q` scoping, the source attribution.
3. **What this brief does not prove**, stated in the report: the equality classification, the `q = 2` case, and any monotonicity property of `hlmF` — none is consumed. In particular **do not build `hlmF_antitone_on_primes`**: the deliberate-omission note of §4.5 records that `hlmF_le_121_521` already covers every mission-critical application.

## Workstream 6. Freeze (own commits)

1. **Fingerprint registration**: generate `lean/PsiQ2/FINGERPRINT_gtbrief02.txt` at the final commit (the `fingerprint.sh` output), add the line `python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief02.txt .lake/psiq2-fingerprint-current.txt --extended` to `check.sh` alongside the existing series. Every previously frozen fingerprint verifies unchanged piecewise — additive only.
2. **Obligation audit**: extend the chain in the Brief-80 pattern — a new `lean/PsiQ2/Audit/ObligationAuditGt02.lean` importing `ObligationAuditBrief80`, registering `thm9StatementOdd_proved` concluding `Thm9StatementOdd` as the brief's headline (premises must be empty — it is unconditional), with the audit command chained; update `scripts/obligation_audit.lean` and its docstring comment; regenerate `PsiQ2/OBLIGATIONS_baseline.txt` deliberately and say why in the commit message.
3. **Documentation**: `docs/INDEX.md` note for the new Lean module(s) if the file map changes; `lean/PsiQ2/ARCHITECTURE.md` module map updated in the same brief — both are living documents that must track what they describe. `docs/gt_dependencies.md` gets a short dated status note at its head recording that gt-brief-02 discharged the §4.5 gt-brief-02 gap list, with the tag reference — it is a living extraction document, and the note is additive.
4. Full `check.sh`; report `CHECK_EXIT`.
5. Push master and create tag `gt-brief-02` locally. **Do not push the tag** until the reviewer asks.

## Constraints

- **The frozen-statement contract**: every declaration in every existing fingerprint file keeps its exact name, type, and (where recorded) value. Add new declarations alongside old ones. Re-routing an old proof is allowed only if its statement and fingerprint stay identical; say so in the report.
- No new axioms; no `sorry`/`admit`/`native_decide`/`implemented_by`/`unsafe` outside the unimported `Blueprint.lean`; no `set_option` overrides; `check.sh` green at every commit.
- **The fossilization rule** of the AGENTS.md contract: no edit to any sieve-track file; no exceptions in this brief because no sieve file is anywhere near the critical path.
- The extraction is the proof text: follow §2.4 line by line. Where the Lean formalization must deviate from the paper's compression (a step the paper elides that Lean cannot), record the deviation in the report — the extraction already displays the known compressions.
- **Scope discipline — the hard gates**:
  - The `q = 2` case must never be needed. If any step seems to require it, the architecture has gone wrong: stop and report.
  - Proposition 7's equality classification, Shen–Chen–Wu, and the `2m` paper's Lemma 2.7 are orphaned — do not formalize, do not price, do not cite as inputs.
  - Theorem A and everything in the gt-brief-03 gap list (`burnside_smallest_prime_exact`, `hlm_lemma25`, the complement-normalisation chain, the modular deduction) is the next brief — do not build any of it here, however tempting the shared toolkit makes it look.
- Small green commits. Nothing pushed except the Step-0 tag push and the final master push.
- Literature claims cite exact pages of the opened sources, which live in `tmp/` — the extraction already carries the page positions; use them.

## Out of scope

- The equality classification of [4] (Proposition 7) — never consumed.
- The `q = 2` case — orphaned by the scoping decision of §4.1.
- Theorem A at `q = 3` — gt-brief-03, already scoped in §4.3.
- The assembly of Corollary 2 itself — a later brief, after gt-brief-03.
- Any use of `Thm9StatementOdd` to rewire the existing conditional chains: the reviewer has verified that `main_conditional`'s `H_Thm9` hypothesis is vestigial (the parametric fabric internalized the exceptional instance as `psiRatio_case3_sylow_le_hlmF`), so there is nothing to discharge — do not touch `Q3/Assembly.lean`.
- The paper — paper updates are reviewer-side.
- Any mathlib PR.

## Report

Per workstream: the Step-0 verification including the tag push; the exact final statement of `thm9StatementOdd_proved` and its axiom audit output; which extraction steps mapped to which Lean lemmas (the step-by-step correspondence table); the honest accounting of reuse versus new glue against §4.2's map — any place the extraction over- or under-estimated what exists, named; the arithmetic-certificate friction honestly (which certificates needed hand-guiding); the line count against the 800–1400 pricing; stalls, deviations, stop-and-report events; freeze results — the fingerprint and obligation registrations, `CHECK_EXIT`, commit hashes.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
- No secrets in commits.
