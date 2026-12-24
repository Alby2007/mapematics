# Brief 94: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `f0695d2`.

## Verdict

**Full marks.** The analysis is done properly, and it produced more than I predicted.
- **Why 1/10:** it is Chen's sifting level. The constraints are mapped in (α, β, θ).
- **Two rigorous obstructions to 3/11, both by interval computation and labelled as such:**
  - the structural one, α < θ/2 ≤ 1/4;
  - the binding one, where the margin M stays positive up to α = 3/20 but is negative at α = 4/25 for every admissible β and θ ≤ 1/2.
- **The subtraction route** works only near 1/10.
- **A modest Lean improvement:** `chenCountExp_lower` (factors ≥ X^{51/500}, K halved), built from the margin already proved in Lean, with no new margin proof.

`chenCount_lower` and every frozen file are untouched. No claim of 3/11 is made.

## Checks

| Check | Result |
|---|---|
| History linear from `ce0dce5` | yes |
| T0 (`89ee645`): spec, Brief 93 scoring, paper v50; byte-identical; nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Frozen files | untouched. New: `ChenCountExponent.lean` (470 lines), `SanityChenExp.lean`, the audit file, and `tools/chen_exponent/` |
| `lake build` | OK, 18725 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links in 66 files; records check at brief 94; endpoint map 37, up to date; "gen_fidelity: 54 items, 127 mapped declarations … up to date" |
| Baseline | additions only, 10 HEADLINE and 10 closure lines |
| **`#print axioms …ChenCountExponent.chenCountExp_lower`** (mine) | `[propext, Classical.choice, Quot.sound]` |
| **The interval computation, re-run by me** (`python3 tools/chen_exponent/run_interval.py`, exit 0) | it reproduces the report exactly: M ≥ 0.01769 at α = 1/10, 0.01697 at 11/100, 0.01406 at 3/25, 0.00855 at 2/15, 0.00545 at 7/50, and 0.000408 at 3/20. The supremum of M over all β and θ ≤ 1/2 is ≤ −0.00115 at 4/25, −0.00693 at 17/100, −0.0132 at 9/50, and −0.0269 at 1/5. |
| The freeze commit | holds only the freeze files, and its message describes them |

## The statements, read in the source

- **`chenCountExp X`** is `(Ioc X (2X)).filter (p.Prime ∧ IsAlmostPrime 2 (2p + 1) ∧ ∀ r prime, r ∣ 2p + 1 → X^{51/500} ≤ r)`.
- **`chenCountExp_le_chenCountRough`** is proved for X ≥ 1.
- **`chenCountExp_lower`:** ∃ X₀, ∀ X ≥ X₀, vConst·(2e^γ)/3200·X/(log X)² ≤ chenCountExp X. It is the unconditional instance of a conditional form, with no premises.
- **The method:** the primes with a factor in [x^{1/10}, x^{51/500}) are covered by six of the existing S₂ pieces at J = 697, where F₀ ≤ 1/3, and are absorbed by the Lean-proved margin ≥ 1/100. That is consistent with the rigorous subtraction threshold γ < e^{0.03}/10 ≈ 0.1030.

## Rigour labels

These are honest throughout. `tools/chen_exponent/README.md` and §49 separate "evidence" (mpmath floats) from "rigorous by interval computation" (mpmath.iv with outward rounding, piecewise monotone enclosures). Nothing outside Lean is called a Lean result.

One point for the paper: these interval bounds are rigorous computations by a Python program, not machine-checked proofs. The paper sentence says so.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0–WS1 | ~85% | done |
| The constant comparison binds first | ~75% | yes, near α ≈ 0.15 |
| Positivity beyond 1/10 rigorously | ~25% ("only marginally, ≤ 0.11") | **wrong:** rigorous up to 3/20, by interval computation, though not in Lean |
| 3/11 excluded by s > 2 | ~90% | yes |
| The subtraction route fails at 3/11 | ~85% | yes (about 19 times the margin) |
| Source of 3/11 found | ~35% | not found |
| WS4 Lean built | ~10% | **built**, the modest X^{51/500} version |

**Two places I was too pessimistic:**
- **The margin** stays positive much further than I guessed: to 0.15, not 0.11.
- **A small Lean gain** came cheaply, from the existing pieces.

My subtraction estimate (log(27/8) ≈ 1.22 in raw units) was of the right kind; the builder's 0.326 is in margin-normalised units.

**What this implies for a later choice (Alby's).** An exponent near 0.15 is reachable with this weighting in principle. Reaching it in Lean would mean re-proving the constant comparison at new parameters, about a ChenMargin-sized job. The brief's scope guard correctly stopped short of that.

## Paper v51 (reviewer)

Edited on the device, uncommitted, for the next T0. Exported to `Downloads/… 51.docx`, and p. 23 was render-checked.

- **In Theorem 41's closing paragraph,** after the X^{1/10} sentence, new text says:
  - 1/10 is Chen's sifting level;
  - the constant comparison stays positive only up to about x^{0.15} (by interval computation, not in Lean);
  - a lower-bound sieve at level x^{1/2} cannot sift beyond x^{1/4};
  - so t^{3/11} is out of reach of this weighting;
  - subtraction gives, formally, the same count with X^{51/500} and K halved;
  - the derivation of 3/11 was not found in a source we could open.
- **§10:** adds `chenCountExp_lower`.
- **Checks:** 0 nested sub/sup and 0 em dashes.

Theorem 41's statement is unchanged, so the fidelity check should still pass after the next T0.
