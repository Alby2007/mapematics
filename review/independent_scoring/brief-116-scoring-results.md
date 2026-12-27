# Brief 116: independent scoring results

Reviewer: Claude (independent instance). Fresh clone at `/tmp/mp`, `origin/master` = `0dccda4`.

## Verdict

**Full marks.** Both unconditional counts landed as specified:
- **(A)** `chenCount1394_lower`: Theorem 41's statement with 13/96 replaced by 13/94, at the same constant K. It is a strict improvement of Theorem 41.
- **(C)** `chenCount748_lower`: exponent 7/48, with the constant written as the literal `21 / 100 * K`.

Both have no premises and only the standard three axioms. Every frozen file is untouched.

## Checks

| Check | Result |
|---|---|
| History | linear from `bf848e6`, 7 commits, 0 merges |
| T0 `c117370` | spec and Brief 115 scoring byte-identical (`cmp`); nothing else |
| Lean changes | 9 new files plus the sanity and audit files; modified only `AxiomAudit.lean` (appended, no line removed), `check.sh`, `scripts/obligation_audit.lean` |
| `lake build` | 18867 jobs, OK. **Note:** the two grid files each need about 4.5 GB of memory and about 10 minutes on this 2-core reviewer machine (618 s and 584 s). Built in parallel they exhausted 8 GB and were killed (exit 137). Built one after the other they succeed. The builder's 180 s and 165 s were on a faster machine |
| `check.sh` | `PsiQ2 integrity checks passed`, `CHECK_EXIT:0` |

## My own Lean checks (`/tmp/fx116.lean`)

- **(A) is exactly Theorem 41 with the exponent changed.** I wrote out Theorem 41's statement by hand with `13 / 94` and proved it equal to the type of `chenCount1394_lower` by `rfl`.
- **(C)'s constant** is `21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600)`, a literal multiple of K. The proved ratio is 0.2162, so 21/100 is admissible.
- **The chains go the right way:** `chenCount1394_le_chenCount1396 : 1 ≤ X → chenCount1394 X ≤ chenCount1396 X` and `chenCount748_le_chenCount1394`. A larger factor bound gives a smaller count.
- **Axioms** of both headlines and both Ω forms: `propext`, `Classical.choice`, `Quot.sound`.
- **Sanity value at X = 10.** The primes in (10, 20] are 11, 13, 17, 19, with 2p + 1 = 23, 27, 35, 39. 27 = 3³ has three prime factors; 23 is prime, and 35 = 5·7 and 39 = 3·13 have two. Every factor is at least 10^{7/48} ≈ 1.40. So both counts are 3, matching the builder.

## Independent margin check (my mpmath quadrature, Chen's coefficients, θ = 499/1000)

| | α + 3β > 1 | exact-density doubled margin | proved grid doubled margin |
|---|---|---|---|
| (A) α = 13/94, β = 289/1000 | yes | 0.012522 | 0.0100322 (budget 0.01) |
| (C) α = 7/48, β = 287/1000 | yes | 0.004704 | 0.0021622 (ratio 0.2162) |

The exact margins exceed the proved grid margins by about 0.0025, the cost of the grid. This is consistent with Brief 115, and the grid figures are what Lean proves.

## Against my expectations

| Prediction | Outcome |
|---|---|
| `_tc` already general (~60%) | miss: hard-coded at 2001/2000; a 47-line copied instance |
| A generator exists and reproduces Theorem 41's grid (~70%) | partial: the old one emitted only margins; a new template reproduces the grid content |
| (A) at the full budget (~55%) | hit, with a non-aligned β = 289/1000 |
| (A) needs a grid finer than 1/750 (~35%) | no |
| (C) lands (~85%), ρ = 1/5 or 21/100 | hit, 21/100 |
| Grid files build under 3 minutes (~75%) | on the builder's machine; about 10 minutes and 4.5 GB each here |
| No frozen file changed (~95%) | hit |

## Paper v62 (reviewer)

On the device, uncommitted for the next T0; Downloads `… 62.docx`; p. 24 render-checked; 0 nested sub/sup, 0 em dashes.
- **Abstract and Theorem 41:** X^{13/94}.
- **Proof sketch:** sifting level x^{13/94}, y = x^{289/1000}, 10,039 cells.
- **Remark:**
  - the 13/94 count implies the 13/96, 1/8 and 1/10 counts with the same K;
  - the X^{7/48} count with constant 21K/100;
  - the frontier sentence now gives the exact-density figures: the full constant up to about x^{0.1416}, and any positive constant up to about x^{0.1513}.
- **Theorem 42 remark:** "the unconditional exponent remains 13/94".
- **§10:**
  - tag brief-116;
  - Theorem 41 cites `chenCount1394_lower` and `_omega`;
  - added `chenCount748_lower` and `_omega` and the two comparisons;
  - `chenCount1396_lower` kept as the 13/96 form.

**For the next T0:** Theorem 41's fidelity row must move to `chenCount1394_lower` (statement) to match v62.
