# Math Atlas: Brief 80

The linear sieve, part 4: the constant A = 2e^γ, and the match with the registered closed forms

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 79 machine-checked 𝔽 and 𝕗 as series, with these facts:
- the integral system: s𝔽 = A on [1, 3], s𝔽(s) = A + ∫₃^s 𝕗(t − 1) dt for s ≥ 3, and s𝕗(s) = ∫₂^s 𝔽(t − 1) dt for s ≥ 2;
- continuity: 𝔽 on [1, ∞) and 𝕗 on (0, ∞);
- 𝕗(2) = 0;
- decay: |𝔽 − 1| and |𝕗 − 1| ≤ c·e^{−s}/s for s ≥ 3.

Here A = 3𝔽(3) (`Aconst`).

This brief proves **A = 2e^γ** (blueprint node C5), and then **𝔽 = 2e^γ·`sieveF0` on [1, 5] and 𝕗 = 2e^γ·`sieveSmallF0` on [2, 6]** (C6). The closed forms are the ones Brief 73 used for the margin and Brief 74 registered in `linearSieve_obligation`.

**At Alby's direction, this brief proves five things separately,** each as its own audited headline. **Every integration and limit passage is justified explicitly.** The C3 limits of Brief 79 are not enough on their own: each step below names exactly what it uses.

### The argument (blueprint C5, checked by the reviewer)

Write:
- Ein(x) = ∫₀^x (1 − e^{−t})/t dt;
- φ(x) = exp(−Ein(x));
- q(s) = ∫₀^∞ e^{−sx}·φ(x) dx for s > 0;
- P = 𝔽 + 𝕗.

The steps:
1. **The relation for q.** (xφ(x))′ = e^{−x}φ(x), so integration by parts in x gives s·q′(s) = −q(s + 1).
2. **The system for P.** sP(s) = A on [1, 2], and sP(s) = A + ∫₂^s P(t − 1) dt for s ≥ 2. This uses 𝕗 = 0 below 2, 𝕗(2) = 0, and Brief 79's system.
3. **The adjoint.** ⟨P, q⟩(s) = s·P(s)·q(s) + ∫_{s−1}^s P(t)·q(t + 1) dt is constant on [2, ∞). Its derivative is P(s − 1)q(s) + P(s)·(s·q′(s)) + P(s)q(s + 1) − P(s − 1)q(s) = 0.
4. **At infinity.** s·q(s) → φ(0) = 1, P(s) → 2, and the integral term → 0, so the constant is 2.
5. **At s = 2.** P = A/t on [1, 2] and q(t + 1) = −t·q′(t), so ⟨P, q⟩(2) = A·q(2) − A(q(2) − q(1)) = A·q(1).
6. **q(1).** q(1) = ∫₀^∞ (xφ)′ dx = lim_{x→∞} x·φ(x) = exp(−lim(Ein(x) − log x)).
7. **The link to γ.** Integration by parts gives Ein(x) − log x = −e^{−x}·log x − ∫₀^x e^{−t}·log t dt, which tends to −∫₀^∞ e^{−t} log t dt = γ. This is mathlib's `Real.eulerMascheroniConstant_eq_neg_integral_log`: γ = −∫_{Ioi 0} log t·e^{−t} dt, which the reviewer confirmed exists in the project's mathlib.
8. **The conclusion.** A·e^{−γ} = 2.

**The reviewer's numerical checks** (mpmath, 20 digits; not proofs): q(1) = 0.56145948356688516982 = e^{−γ} to all 20 digits, and s·q′(s) + q(s + 1) = −3.8·10⁻¹² at s = 2.5, from a central difference.

**The honesty frame:**
- The derivation is the builder's (Brief 77, node C5), not a citation. Lean checks it.
- Unconditional; no obligation changes status in this brief.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- §34.2 (C5, C6) and §36 of `docs/sg_character_large_sieve.md`.
- `LinearSieveFF.lean`: `FF`, `ff`, `Aconst`, `mul_FF_eq_Aconst`, `mul_FF_eq_integral`, `mul_ff_eq_integral_of_two`, `ff_two_eq_zero`, `FF_continuousOn`, `ff_continuousOn_Ioi`, the C3 bounds.
- `ChenMargin.lean`: `sieveF0`, `sieveSmallF0`, `mul_sieveF0_of_mem`, `mul_sieveSmallF0_of_mem`, `hasDerivAt_mul_sieveF0`, `hasDerivAt_mul_sieveSmallF0`, and I.
- mathlib:
  - `Real.eulerMascheroniConstant_eq_neg_integral_log` (`Mathlib/NumberTheory/Harmonic/GammaDeriv.lean`);
  - `integral_Ioi_of_hasDerivAt_of_tendsto` and the integration-by-parts lemmas on Ioi;
  - `hasDerivAt_integral_of_dominated_loc_of_deriv_le`;
  - the dominated-convergence lemmas.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-79` tag** (at `9b51c0b`), and verify `master` and the tags `brief-65` to `brief-79` with `git ls-remote`. Create `brief-80` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-80.md`;
- `review/independent_scoring/brief-79-scoring-results.md`;
- the paper `.md` and `.docx` (version 42).

## WS0. Paper proof, with every passage justified (own commit, before any Lean)

In §37.1 of the notes, write the argument above as a numbered chain of lemmas. **For each step, state the exact analytic justification you will formalise.** At least the following must be listed, each with its justification:

| # | Passage | Required justification |
|---|---|---|
| J1 | Ein is defined and continuous on [0, ∞), differentiable on (0, ∞) with Ein′(x) = (1 − e^{−x})/x | the integrand extends continuously by 1 at 0; FTC |
| J2 | 0 ≤ Ein, so 0 < φ ≤ 1; φ is continuous on [0, ∞) with φ(0) = 1 | the integrand is nonnegative |
| J3 | e^{−sx}φ and x·e^{−sx}φ are integrable on (0, ∞) for s > 0 | domination by e^{−sx} and x·e^{−sx} |
| J4 | q is differentiable on (0, ∞) with q′(s) = −∫ x·e^{−sx}φ | differentiation under the integral: domination by x·e^{−s₀x} for s ≥ s₀ > 0 |
| J5 | s·q′(s) = −q(s + 1) | integration by parts on (0, ∞); the boundary term e^{−sx}·xφ(x) is 0 at x = 0 and tends to 0 as x → ∞, using xφ ≤ x and e^{−sx}x → 0; (xφ)′ = e^{−x}φ from J1 |
| J6 | 0 < q(s) ≤ 1/s, and q is continuous on (0, ∞) | J2 and J4 |
| J7 | ⟨P, q⟩ is constant on [2, ∞) | either FTC with derivatives (P continuous on [1, ∞); s ↦ sP(s) differentiable on (2, ∞) by the integral system and continuity of P(t − 1); the integral term differentiable by continuity of P and q), plus continuity at s = 2 from the right; or an integral identity ⟨P, q⟩(s) − ⟨P, q⟩(2) = 0 avoiding derivatives. Name the treatment of s = 3, where 𝔽 has a kink. |
| J8 | s·q(s) → 1 as s → ∞ | substitute x = y/s: s·q(s) = ∫₀^∞ e^{−y}φ(y/s) dy; dominated convergence with bound e^{−y} and continuity of φ at 0 (J2) |
| J9 | P(s) → 2 as s → ∞ | Brief 79's C3 bounds |
| J10 | ∫_{s−1}^s P(t)q(t + 1) dt → 0 | the bound sup P · 1/s, using P ≤ 2 + c·e^{−s}/s and J6 |
| J11 | ⟨P, q⟩(2) = A·q(1) | P = A/t on [1, 2] (from s𝔽 = A, 𝕗 = 0 below 2 and 𝕗(2) = 0); q(t + 1) = −t·q′(t) from J5; FTC for q on [1, 2] using J4 |
| J12 | q(1) = lim_{X→∞} X·φ(X) | FTC on [0, X] for xφ with derivative e^{−x}φ, the value 0 at x = 0, and the limit of ∫₀^X as X → ∞ by J3 |
| J13 | Ein(x) − log x = −e^{−x}·log x − ∫₀^x e^{−t} log t dt | integration by parts on (0, x]; the boundary term (1 − e^{−t})·log t → 0 as t → 0⁺, because (1 − e^{−t}) ≤ t and t·log t → 0; integrability of e^{−t} log t near 0 |
| J14 | Ein(x) − log x → γ | e^{−x}·log x → 0; ∫₀^x e^{−t} log t → ∫_{Ioi 0} (integrable); mathlib's lemma |
| J15 | X·φ(X) → e^{−γ}, so q(1) = e^{−γ} | X·φ(X) = exp(−(Ein(X) − log X)); continuity of exp |

If any step does not close on paper, stop after WS0 and report.

**Sanity script** (evidence only): q(1) against e^{−γ}; ⟨P, q⟩(s) at s = 2, 2.5, 3, 5, 8, using the truncated series for P; s·q(s) at s = 10, 100, 1000.

## WS1. Convergence of the improper integrals (deliverable 1; own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/LinearSieveConst.lean`. Earlier files are frozen.

Headlines:
- **J1–J3:** Ein, φ and their properties; integrability of e^{−sx}φ and x·e^{−sx}φ on Ioi 0 for s > 0.
- **J4:** `hasDerivAt` for q at every s > 0, with the derivative formula.
- **J6:** the bounds and continuity of q.

Each is its own named theorem.

## WS2. The boundary terms (deliverable 2; own commits)

Headlines:
- **J5:** s·q′(s) = −q(s + 1) for s > 0. The two boundary limits are separate named lemmas: the value at 0, and the limit at ∞ of e^{−sx}·xφ(x).
- **J12:** q(1) = lim X·φ(X). State the FTC on [0, X] and the passage X → ∞ as separate lemmas.
- **J13:** the integration-by-parts identity for Ein(x) − log x on (0, x]. Its boundary limit at 0⁺ is a separate named lemma.

## WS3. The link to Euler's constant (deliverable 3; own commit)

Headlines:
- **J14:** `Tendsto (fun x => Ein x - log x) atTop (𝓝 γ)`, using `Real.eulerMascheroniConstant_eq_neg_integral_log`.
- **J15:** q(1) = exp(−γ).

## WS4. A = 2e^γ (deliverable 4; own commit)

Headlines:
- **The system for P,** including P(s) = A/s on [1, 2].
- **J7:** ⟨P, q⟩ constant on [2, ∞).
- **J8–J10:** the limit at infinity is 2.
- **J11:** the value at 2 is A·q(1).

```
theorem Aconst_eq_two_exp_eulerMascheroni : Aconst = 2 * Real.exp Real.eulerMascheroniConstant
```

## WS5. The match with the registered closed forms, on their exact domains (deliverable 5; own commits)

```
theorem FF_eq_sieveF0 {s : ℝ} (h1 : 1 ≤ s) (h5 : s ≤ 5) :
    FF s = 2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 s
theorem ff_eq_sieveSmallF0 {s : ℝ} (h2 : 2 ≤ s) (h6 : s ≤ 6) :
    ff s = 2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 s
```

These are the **closed** intervals [1, 5] and [2, 6], endpoints included, exactly the ranges `linearSieve_obligation` uses for F₀ and f₀. Step through the intervals, each step a separate lemma:
1. **𝔽 on [1, 3]:** s𝔽 = A = 2e^γ, and `sieveF0 s` = 1/s there.
2. **𝕗 on [2, 4]:** s𝕗(s) = ∫₂^s 𝔽(t − 1) dt, with t − 1 ∈ [1, 3], so it equals A·log(s − 1).
3. **𝔽 on [3, 5]:** s𝔽(s) = A + ∫₃^s 𝕗(t − 1) dt, with t − 1 ∈ [2, 4]. Match it with s·`sieveF0` = 1 + I(s) by the substitution u = t − 1.
4. **𝕗 on [4, 6]:** s𝕗(s) = ∫₂^4 + ∫₄^s, with step 3 for the second piece.

Use Brief 73's `mul_sieveF0_of_mem` and `mul_sieveSmallF0_of_mem`, or prove the equalities directly. Either is fine, as long as the statements are pointwise equalities on the closed intervals.

**A corollary,** recorded only: these equalities close the identification gap noted in Brief 74 (the uniqueness of F and f) for the registered ranges, since the registered closed forms are now proved equal to the series sieve functions there. Record this in §37 and in `docs/STATUS.md`. It is not an obligation status change.

## WS6. Audit, records and freeze

**Audit.** All headlines of WS1–WS5 have no premises. List them in the brief's audit file grouped by deliverable (1–5), so the reviewer can check each separately. Regenerate the baseline deliberately; no existing line changes.

**Records.**
- §37 of the notes.
- `docs/linear_sieve_plan.md`: mark 80 done.
- `docs/STATUS.md`, the notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`, and the README's "latest frozen brief" line.

**Freeze.**
- `FINGERPRINT_brief80.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-80`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0:** if any justification J1–J15 fails on paper, stop after WS0.
- **Order and partial delivery.** The five deliverables are ordered: WS1 → WS2 → WS3 → WS4, then WS5. If one stalls, freeze what compiles, with the earlier deliverables complete. WS5 needs WS4. If WS4 stalls but WS1–WS3 hold, freeze; A = 2e^γ then opens the next brief.
- **Never state A = 2e^γ as a hypothesis,** and never add a premise to a headline.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-80-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.
- Scripts are evidence only.

## Out of scope

- The main terms (Brief 81).
- The assembly (Brief 82).
- The paper.

## Report

- WS0: the J1–J15 table as written, and the sanity numbers.
- For each of the five deliverables: the headline statements verbatim.
- The treatment of s = 3 in J7.
- The obligation-baseline diff.
- Line count against the estimate: 2000–3000.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
