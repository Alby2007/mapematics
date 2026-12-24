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
