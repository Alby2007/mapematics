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

## Brief 101: the exponent frontier

These scripts support §56 of `docs/sg_character_large_sieve.md`.

- `frontier.py` generalises `grid8_evidence.py` to any admissible `(α, β)`.
  - It builds the two switched-density grids with per-column rows. Uniform and geometric
    grids are both available, and the last row of each column ends exactly at the cover bound.
  - It reproduces `SwitchedGrid8.lean`'s sums exactly at `(1/8, 3/10)`, resolution `1/400`.
  - **Rigorous by interval computation:**
    - the exact margin `chenMarginGen α β (1/1000)`, from closed forms on the simple branches
      and monotone enclosures of `δ₁` and `δ₂`;
    - the grid sums, as interval sums;
    - the margin computed with the grid sums.
  - **Evidence:** the searches for β and the scan over α (floating point).
  - It runs in about two minutes: `python3 tools/chen_exponent/frontier.py`.
- `weights.py` (WS2) tests Chen's weight with free coefficients against the constraint
  that the Lean combinatorial core imposes. It gives rigorous upper bounds over all
  admissible β and coefficients.

Nothing here is checked by Lean.

## Brief 103: three levels with grid densities

These support §58.3 of `docs/sg_character_large_sieve.md`.

- `frontier.py` gains three-level margins (`exact_margin_lv_iv`, `grid_margin_lv_iv`): separate
  levels for the lower sieve, the upper sieve on the `S₂` pieces and the switched sums, as in
  `margin_levels.py`, with the per-column grid sums in place of the exact densities. The
  switched coefficient `α/θ₃` for `θ₃ > 1/2` assumes sifting at `x^{θ₃/3}` (our analysis).
- `run_levels103.py` prints the table at `α = 3/11` for the levels `(4/7, 4/7, 1/2)`,
  `(4/7, 4/7, 4/7)` and `(3/5, 3/5, 1/2)`, and the largest `α` for each. Margins are rigorous by
  interval computation; the `β` and `α` searches are evidence. It runs in a few minutes.
- The levels above ½ are hypotheses: no opened theorem gives them for `{2p + 1}` (§58.1).

## Brief 104: the minimal sieve level at `α = 3/11`

These support §59.1 of `docs/sg_character_large_sieve.md`.

- `run_levels104.py` uses `frontier.py`'s three-level margins with the switched sums at
  `θ₃ = 499/1000` (level ½, covered by Siegel–Walfisz). It finds the least common level of the
  two sieves for the full budget `1/200` and for a positive budget (grids `1/400`, `1/800` and
  the exact densities), scans the margin against the level, computes the Pareto frontier of
  `(θ_lower, θ_upper)`, and runs the robustness checks (`α = 3/11 − 1/1000`, and the largest `α`
  at levels `10/17` and `3/5`).
- Labels: every margin printed with `>=` is rigorous by interval computation; the bisections,
  the `β` choices, the "fails below" values and the `α` scans are evidence. It runs in about
  one minute: `python3 tools/chen_exponent/run_levels104.py`.
- The levels above ½ are hypotheses (`wellFactorableLevel_obligation`, open).
