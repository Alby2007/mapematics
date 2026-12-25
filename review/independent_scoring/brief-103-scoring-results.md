# Brief 103: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `9b1e689`.

## Verdict

**Full marks.** It is a records-only brief, carefully sourced and correctly labelled. The answers:
- **No opened theorem covers the sieve on {2p + 1} above level ½.**
  - Every one with a sieve-strength error term needs a fixed integer class.
  - Maynard III's uniform classes come either with a weak error (δπ(x)) or with the class fixed modulo q₁q₂ at level below x^{0.501}.
- **With grid densities, 3/11 needs the switched sums above level ½ as well** (≥ 0.532 for any positive margin at grid 1/1600).
- **Every opened proof above ½ rests on the Deshouillers–Iwaniec bounds,** that is, the spectral theory of automorphic forms.

The fidelity regeneration for v56 is right, and its two wording points are fair.

## Checks

| Check | Result |
|---|---|
| History linear from `8a55a11`, no merges, 8 commits | yes |
| T0 (`4239668`): spec, Brief 102 scoring, paper v56 md and docx; byte-identical (`cmp`); nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Lean | no change; `FINGERPRINT_brief103.txt` identical to Brief 102's; baseline unchanged |
| `lake build` | OK, 18789 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links; records at brief 103; 41 endpoints; gen_fidelity up to date |
| Fidelity map, Theorem 41 | 3 statement (`siegelWalfisz_proved`, `chenCount1396_lower`, `_omega`), 10 consequence, 4 supporting |
| Freeze commit | freeze files only; message describes them |

## Re-runs and source checks (mine)

- **`run_levels103.py`** (exit 0) reproduces Brief 96's regression (R3 0.0062125, R4 0.00096257) and every number in the WS3 table:
  - **(4/7, 4/7, 1/2) at 3/11:** exact 0.000215; grid −0.00447 (1/400) and −0.00265 (1/1600);
  - **(4/7, 4/7, 4/7):** exact 0.00543; grid 0.00133 and 0.00293;
  - **(3/5, 3/5, 1/2):** exact 0.0399; grid 0.0353 and 0.0371;
  - **the largest-α points:** 27/101 at (4/7, 4/7, 1/2) with the full budget at 1/400, and 20/69 at (3/5, 3/5, 1/2).

  At these points β = α, so the q-range of S₂ is empty and the switched T₂ term carries the argument.
- **Maynard III** (arXiv:2006.08250), opened myself; I checked its three theorems against the builder's table:
  - **Thm 1.1:** uniform over all a coprime to q₁q₂, but the error is ≪ δπ(x) + …, so it has content only for small δ;
  - **Thm 1.2:** a good error term, but a is fixed modulo q₁q₂ (only q₃ may vary), with δ < 1/1000;
  - **Thm 1.3:** uniform, but for a minorant ρ of the primes.

  The builder's table is accurate, and so is its conclusion that none covers our sum.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Fidelity at v56 | ~90% | yes |
| BFI I Thm 10 recorded (fixed a, well-factorable, 4/7) | ~80% | yes (p. 209) |
| Maynard III recorded | ~85% | yes |
| Maynard III covers our sum as stated | ~35% | no |
| WS2 "not determinable" | ~45% | yes |
| BFI uses Deshouillers–Iwaniec | ~65% | yes, for every opened proof above ½ |
| 3/11 survives grids at (4/7, 4/7, 1/2) | ~25% | no |
| 3/11 survives grids at (4/7, 4/7, 4/7) | ~60% | positive (0.0013–0.0029), but below the full budget |
| Best α at 4/7 with the full budget in [0.22, 0.27] | ~60% | 0.267 (switched at ½) or 0.271 (all at 4/7) |
| Opera de Cribro page list | ~80% | yes (§25.6, Thm 25.11, §§12.4 and 12.7, Thm 6.12, Lemma 12.1; no page numbers) |

## Assessment

The route to 3/11 for 2p + 1 now has two independent gates:
1. **A distribution theorem above ½ for the class −2̄ mod q,** for well-factorable weights, with a sieve-strength error. None is in an opened source. Recasting it as {2p} in the fixed class −1 is plausible for the bilinear pieces, but unsettled for the smooth ones (BFI I §§11–14).
2. **The Deshouillers–Iwaniec spectral bounds,** which every opened proof uses. Mathlib has no spectral theory of automorphic forms.

On top of these, the switched sums need a level above about 0.53 once grid densities are used. That needs its own theorem for products of three primes.

**This is the natural stopping point for formal exponent work** unless Alby decides to fund a long spectral-theory programme. The cheapest information gain remains Opera de Cribro §25.6.

## Paper v57 (reviewer)

Edited on the device, uncommitted, for the next T0. Exported to `Downloads/… 57.docx`, and p. 24 render-checked; 0 nested sub/sup; 0 em dashes.
- **The 13/96 sentence** now sits inside the "(all by interval computation, not in Lean)" scope (WS0's first point).
- **The 3/11 sentence** gains: with grid bounds for the switched densities, as in the formal proof, the switched sums also need a level above x<sup>0.53</sup>. The fixed-class sentence now reads: "the theorems above level x<sup>1/2</sup> that we located with an error term strong enough for the sieve are stated for a fixed integer residue class".
- **§10:** "tag brief-90" becomes "tag brief-102". The old tag predates Theorem 41's count and the X<sup>13/96</sup> declarations. brief-102 (`8a55a11`) is pushed, as confirmed by `ls-remote`.
- **WS0's second point** ("for general exponents" carries side conditions) is already covered by v55's "under explicit side conditions".

Theorem 41's statement is unchanged, so the fidelity check should pass after the next T0.
