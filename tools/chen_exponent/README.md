# Chen exponent analysis (Brief 94)

These scripts support §49 of `docs/sg_character_large_sieve.md`. Nothing in them is
checked by Lean.

- `margin_evidence.py`: **evidence.** It evaluates the generalised margin `M(α, β, θ)`
  in floating point (mpmath `quad`) and scans `β` for each `α`.
- `subtraction_evidence.py`: **evidence.** It sizes the subtraction route.
- `margin_interval.py` and `run_interval.py`: **rigorous by interval computation.**
  - Every integral is enclosed piecewise, with each factor of the integrand bounded
    by its monotone endpoints.
  - Every elementary function is evaluated in `mpmath.iv` with outward rounding.
  - `run_interval.py` prints the lower bounds at the grid points of §49.2 and the upper
    bounds that show positivity fails.

Run them from the repository root, for example `python3 tools/chen_exponent/run_interval.py`.
`run_interval.py` takes a few minutes.

## Brief 96: separate levels of distribution

These scripts support §51.2 of `docs/sg_character_large_sieve.md`.

- `margin_levels.py` defines the margin with three levels:
  - `θ₁` for the lower sieve on `S₁`;
  - `θ₂` for the upper sieve on the `S₂` pieces;
  - `θ₃` for the switched sums.

  With equal levels it is Brief 94's margin exactly. It has two kinds of output:
  - `M_ev` and `best_beta_ev`: **evidence**;
  - `Mlow` and `Mup_allbeta`: **rigorous by interval computation**, built on the
    enclosures of `margin_interval.py`.
- `levels_evidence.py`: **evidence.** It scans the levels in `{1/2, 4/7, 3/5}`, finds the
  largest `α` for each, and finds the smallest common level that reaches `3/11`.
- `run_levels.py`: **rigorous by interval computation.** It runs the regression against
  Brief 94, the `1/8` route (R1, R2) and the `3/11` bounds (R3–R6).

The levels are hypotheses about inputs, not facts. Nothing here is checked by Lean.

## Brief 98: the switched density grids at `1/8`

- `grid8_evidence.py`: **evidence.** It computes the grid sums `D₀`, `D₁` of
  `SwitchedMass.lean`'s scheme as exact rationals, at `(1/8, 3/10)` and resolutions
  `1/200`, `1/400`, `1/800`, with shared rows and with rows that start at each column's
  `aᵢ`. The densities and the margin are mpmath quadrature. It checks itself against the
  frozen sums at `(1/10, 997/3000)`. Supports §53.5.
