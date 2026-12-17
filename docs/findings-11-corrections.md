# Corrections to findings-11 (written in Brief 12, per A1)

findings-11.md is frozen; this note carries the corrections. Rescored outcomes live in
`data/generalise_v3/outcomes_v2.jsonl` (the original `outcomes.jsonl` is unchanged).

## Outcome corrections (from the independent review, verified)

| pos | was | now | evidence |
|---|---|---|---|
| 4 | generalisation_proved | **already_general** | `lean/review_checks/b11_pos004_alt.lean` compiled 2026-12-17: the unfinitised form is a one-line corollary of `MvPolynomial.hom_bind₁` with `bind₁_X_left`. The exact-miss tier should have caught it. Dropping `[Finite σ]` from the mathlib lemma remains a reasonable one-line cleanup upstream. |
| 11 | generalisation_proved | **trivial** | the proof is mathlib's own two-lemma proof verbatim; the `CommRing` binder was incidental section scoping. |
| 14 | generalisation_proved | **cosmetic** (new label) | a module over a ring is already an additive group (`Module.addCommMonoidToAddCommGroup`); weakening `AddCommGroup M` to `AddCommMonoid M` while R stays a ring covers no new objects. The findings' "semimodule" wording was wrong — a semimodule requires a semiring. |
| 16 | generalisation_proved | **cosmetic** | same reasoning as pos 14. |
| 24 | refuted | **invalid_operator** | the frozen statement lacked `IsDomain` (operator `tc-field-to-commring-domain` dropped it in 5 of its 6 candidates — the A2 bug, now test-covered). ZMod 4 is not a domain, so the refutation hits a mis-generated statement. The faithful version is true: a finite domain is a field. |
| 13 | generalisation_proved | **confirmed** | the one genuine upstream gap; mathlib PR verification artifacts in `pr/maximal_of_isField/`. |

## Timing corrections

findings-11 says position 13 overran its window (~23 minutes). The attempt log says otherwise:
pos 13's window was about 2.4 minutes. **The actual overruns were pos 3 (34.7 minutes) and
pos 29 (29.9 minutes)**, both closed `open`, so no resolution depended on an overrun.
The sensitivity analysis in findings-11 (excluding pos 13) was therefore unnecessary but
also harmless: with the correct reading there is nothing to exclude, since both overruns
ended open. The effort-equality caveat stands in a weaker form.

## What the rescoring does to the headline numbers

Rescored census of the 40 positions: 27 open, 3 equivalent_by_wedderburn, 2 cosmetic,
2 not_testable, 2 refuted (pos 27 trivial-quotient, pos 37 finite-drop — the latter a
repeat of a Brief 9 refutation), 1 already_general, 1 trivial, 1 invalid_operator,
**1 generalisation_proved (pos 13)**.

The B5 comparison is not recomputed here: with 2 valid resolutions total across both
arms there is nothing to compare. Brief 12 replaces it with a powered automated-tier
design. The findings-11 conclusion — no evidence for a map effect — is unaffected,
since the correction shrinks both arms.

## Protocol corrections carried into Brief 12

- Tier 2 was never automated ("a menu"); Brief 12 Part B builds it.
- 25 of 40 attempts touched no Lean file yet were logged non-cursory; Brief 12 Part D2
  has the harness enforce the window and the cursory rule mechanically.
- The claims ledger's `machine-checked` conflated "compiles" with "meaningful";
  Brief 12 A4 splits them.
- The wellformedness gate defect (two not_testable) is to be fixed in the v4 gate.
