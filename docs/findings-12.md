# Brief 12 — findings

**Status: in progress — sections marked [PENDING] fill in as the pipeline completes.**

## Headline deviations (read first)

1. **Calibration gate below bar**: Tier 2 calibration reached **3 of 7** automatic
   refutations against the brief's pass mark of 5 of 7. Fourteen improvement
   iterations were run; the four misses are structural (mathlib has no
   `Fintype (Subgroup G)` instance anywhere; `Set.ncard`/`encard` are
   noncomputable by design; no noncommutative polynomial arithmetic automation;
   cal-4 has three stacked obstructions including an extraction-fidelity
   defect). Hand-solving was forbidden and would not have helped: even perfect
   engineering caps at 5/7 given the two impossible-by-structure rows.
   Full analysis: `data/generalise_v4/calibration.json`. Decision record:
   `docs/decisions.md`. [deviation, disclosed at freeze]
2. [PENDING any further deviations]

## Time plan vs actual

| part | planned | actual |
|---|---|---|
| Part 0 + A | <= 1 h | ~55 min |
| Part B calibration | (not stated) | ~2.5 h |
| Part C census | (not stated) | [PENDING] |
| Part D comparisons | (not stated) | [PENDING] |
| Part E–G | (not stated) | [PENDING] |

## Brief 11 corrections applied

- pos 4 rescored `already_general` (reviewer's alt proof compiles —
  `MvPolynomial.hom_bind₁`).
- pos 11 `trivial`; pos 14/16 `cosmetic`; pos 24 `invalid_operator`.
- timing misattribution fixed (overruns were pos 3/29).
- full details in `docs/findings-11-corrections.md`.

## Calibration (B2)

3 of 7 automatic — see `data/generalise_v4/calibration.json` for the complete
per-family record. The three hits span three independent automation mechanisms:

| row | witness | probe | winning tactic |
|---|---|---|---|
| cal-2 orderOf-dvd-card | ZMod 4 | x = 0 | prelude + `rw [orderOf_zero]; norm_num` |
| cal-3 isOfFinOrder | Multiplicative ℕ | ofAdd 1 | `simp [isOfFinOrder_iff_pow_eq_one]` |
| cal-5 isdomain-iff-prime | ZMod 2 | I = ⊤ | `rw [Ideal.isPrime_iff]; tauto` |

Structural misses: cal-1 (no Fintype Subgroup instance in mathlib — verified),
cal-4 (three stacked obstructions), cal-6 (ncard noncomputable), cal-7
(noncommutative polynomial arithmetic). Notably: `decide` never fired anywhere
in calibration — finite evaluation is impossible for all seven rows because
`orderOf`, `Set.ncard` and quotient/subgroup types lack decision procedures.
The frozen tactic list therefore centers on probe-mode chains.

## The census (C)

[PENDING — pool 116 candidates, run in progress]

## The powered comparison (D1)

[PENDING]

## The agent tier (D2)

[PENDING — as far as time allows]

## PR packages (E)

[PENDING — for meaningful results only]

## Claims ledger v2

All claims in this document carry compiles-vs-meaningful strength tags per A4.
Only `meaningful` results are called generalisations.
