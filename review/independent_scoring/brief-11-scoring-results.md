# Brief 11 independent scoring results

Reviewer: Claude Opus 5.5 (a different model from the one that did the work; not a human mathematician). Scored on 2026-12-17 against `holdout/brief-11-expectations.md`, written before any Brief 11 output existed. Repo state reviewed: `307e260` (tag `brief-11`); freeze order correct (operators 01:19, candidates 01:23, first harness record 01:25).

## Headline

**Real progress on the protocol.** All 40 frozen positions were reached, the harness wrote real timestamps, the arms are exactly matched on operator, and the claims ledger exists. Because the timing is now honest, it also shows the main remaining problem plainly: **the agent attempts were still mostly cursory**. The median Tier 3 window was about half a minute, not eight. 25 of 40 attempts touched no Lean file, which the brief defines as cursory, yet every one is logged `cursory: false` with exactly three strategies. The automatic counterexample tier (Tier 2) never ran.

**One genuine, small upstream gap.** `Ideal.Quotient.maximal_of_isField` for a noncommutative ring with a two-sided ideal (pos 13) has a real proof, and current mathlib master still states it for `CommRing` only (checked by fetching master today). That is the first result in eleven briefs that could reasonably become a mathlib PR.

**The other headline numbers shrink on inspection.** Of the 5 claimed generalisations: one is genuine (pos 13), two are cosmetic, one is the same two-lemma proof mathlib already uses, and one is probably a corollary of an existing lemma. Of the 3 refutations: one refutes a mis-generated statement, one repeats a Brief 9 result, and one is a valid trivial-ring refutation.

## Protocol compliance

| requirement | status |
|---|---|
| time plan written and reported | yes; Part A overran by about 30 to 60 minutes (disclosed) |
| arms matched on operator | **yes**, exactly (20 + 20; the brief said 24, the reduction is recorded) |
| harness-written start/end records, frozen order, no overlap | **yes**, machine-tested |
| Tier 2 automatic witness instantiation | **not implemented** (disclosed: "a menu, not automation") |
| 8-minute agent windows | **not used**: median about 0.5 minutes; 16 windows under 30 seconds; two overruns (pos 3, 34.7 min; pos 29, 29.9 min), both while other work ran in parallel |
| cursory rule (fewer than three strategies **or no Lean file touched**) | **not applied**: 25 of 40 attempts touched no Lean file but are logged non-cursory; every note has exactly three strategies |
| findings accurate on timing | no: findings say pos 13 ran 23 minutes; the log says 2.4 minutes. The overruns are pos 3 and pos 29 |

## The five generalisations

| pos | claim | verdict |
|---|---|---|
| 13 | `maximal_of_isField`: `[Ring R] [I.IsTwoSided]`, IsField (R ⧸ I) implies I maximal | **genuine, small upstream gap.** Real proof (about 10 lines) that had to deal with one-sidedness. Master still has `[CommRing R]` (fetched `Mathlib/RingTheory/Ideal/Quotient/Basic.lean` today). For a PR, consider also the more natural hypothesis "R ⧸ I is a division ring", matching the existing `Quotient.divisionRing` instance. |
| 4 | `map_mvPolynomial_eq_eval₂` without `[Finite σ]` | **spurious hypothesis, but likely already general in substance.** `MvPolynomial.hom_bind₁` (`Mathlib/Algebra/MvPolynomial/Monad.lean` line 234) with g = X and `bind₁_X_left` should give it in one line. I wrote the check to `lean/review_checks/b11_pos004_alt.lean` but couldn't compile it here (no Lean toolchain in my shell): **compile it**. If it closes, relabel already_general (exact-miss). Dropping `[Finite σ]` from the mathlib lemma would still be a fine one-line cleanup. |
| 11 | `is_fg_degreeLE` for `[Ring R]` with left Noetherian | **trivial by the brief's own rule.** The proof is mathlib's existing two-lemma proof, verbatim. The `CommRing` assumption is only there because the lemma sits in a `CommRing` section. Spurious-hypothesis cleanup, not a generalisation result. |
| 14, 16 | `disjoint_ker_aeval_of_isCoprime` and `sup_aeval_range_eq_top_of_isCoprime` with `AddCommMonoid M` | **cosmetic.** R is still a `CommRing`, and any module over a ring is automatically an additive group (`Module.addCommMonoidToAddCommGroup`), so no new objects are covered. Calling them "semimodule Bézout statements" is wrong: a semimodule needs a semiring R. mathlib style does prefer `AddCommMonoid` where possible, so a style PR is plausible. |

Net: **1 genuine, 1 pending check, 3 trivial or cosmetic.**

## The three refutations

| pos | claim | verdict |
|---|---|---|
| 24 | `FiniteField.card`, Field to "CommRing + IsDomain", refuted by ZMod 4 | **invalid: refutes a mis-generated statement.** The operator `tc-field-to-commring-domain` is defined as replacing Field with CommRing **and IsDomain**, but **5 of its 6 frozen candidates lack `IsDomain`**. The faithful weakening is **true**: a finite domain is a field, so its characteristic is prime and its cardinality a prime power. ZMod 4 isn't a domain. |
| 27 | `isDomain_iff_prime` with NoZeroDivisors, refuted at I = ⊤ | **valid**, by the trivial-ring degeneracy. The natural corrected statement: NoZeroDivisors (R ⧸ I) ↔ I.IsPrime ∨ I = ⊤. |
| 37 | `isOfFinOrder_of_finite` without finiteness, Multiplicative ℕ | **valid, but a repeat** of the Brief 9 refutation. |

The faithfulness check should have caught pos 24. Fix the operator, regenerate those five candidates in a new version (don't edit the freeze), and rescore.

## The comparison

Reported: guided 3/20 vs blind 5/20, p = 0.88. Applying the corrections above, guided has 2 valid refutations and blind has 1 genuine generalisation plus 1 pending. All resolutions came from the 15 attempts that touched a Lean file. **Verdict: no evidence for a map effect**, and a low-effort test can't show one either way. The interim-tally point in the findings (0/8 vs 5/10 at position 18, washed out by 40) is a fair and useful lesson.

## Holdout items

| item | result |
|---|---|
| R1 Cauchy, Group to DivisionMonoid (revealed) | not frozen |
| R2 root bound with encard (revealed) | frozen (pos 36), open after about 1 minute |
| R3 remainder-theorem sidedness (revealed) | frozen (pos 35), open after about 20 seconds |
| R4 two-sided maximal ideal and field quotient (revealed) | frozen (pos 25), open; quaternion counterexample "specified", paper-only |
| blind 1 to 7 | none frozen (n/a) |

Three revealed items, each with the counterexample spelled out in the Brief 10 scoring file, sat in the frozen list and got under a minute each. That is the clearest sign that the Tier 3 windows weren't used.

## Other points

- **Wellformedness gate defect** (two `not_testable`): correctly identified by Devin.
- **Claims ledger: present and tested.** But "5 machine-checked generalisations, all absent from current mathlib master" is tagged machine-checked for the compile, while the scientific claim (that they are generalisations worth having) isn't machine-checkable. The ledger needs a separate tag for "compiles" vs "is a meaningful result".
- **Uncommitted files**: `lean/generalise_v3/agent/pos039.lean`, `lean/generalise_v3/harness/` and `lean/master_check_tmp.lean`. The harness Lean files are evidence and should be committed.

## Scores at a glance

| part | score |
|---|---|
| Protocol (order, timing, matching) | much improved; effort still cursory |
| Tier 2 automation | not built |
| Generalisations | 1 genuine upstream gap (pos 13), 1 pending, 3 trivial or cosmetic |
| Refutations | 2 valid (1 a repeat), 1 invalid (operator bug) |
| B5 | no evidence of a map effect |
| Holdout | 0 blind items frozen; 3 revealed items frozen, none resolved |

## Recommendations

1. **pos 13 is PR-worthy.** If Alby wants to try a first mathlib contribution, this is it. Draft it (with the division-ring form considered), have Devin compile it against current master, and open it by hand, not via the agent.
2. **Build Tier 2 for real.** Most refutations in this project have been a single `decide` on a small structure. Automating that removes the biggest effort gap between arms.
3. **Enforce the window.** The harness should refuse to close Tier 3 before 8 minutes unless the candidate resolves.
4. **Fix the field-to-commring-domain operator** and add a test that every weakened statement contains every class its operator's `with` list names.
