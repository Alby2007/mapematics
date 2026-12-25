# Brief 95: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `e9f020a`.

## Verdict

**Full marks.** Part A reached the target, 103/1000, with no new margin proof. It did so honestly: K is 25 times smaller than Brief 94's, and the report says so up front. Part B confirmed the attribution of 3/11 and corrected my reading of it (the statement is about p + 2, not 2p + 1). It did not invent a derivation, and its feasibility map is labelled as the builder's own analysis.

## Checks

| Check | Result |
|---|---|
| History linear from `f0695d2`, no merges | yes |
| T0 (`554a634`): spec, Brief 94 scoring, paper v51 md and docx; byte-identical (`cmp`); nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Frozen files, `chenCount_lower`, `chenCountExp_lower` | untouched. The only new Lean under `SophieGermain/` is `ChenCountExponent2.lean` |
| `lake build` | OK, 18731 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links in 66 files; records check at brief 95; "endpoint map: 38 endpoints, up to date"; gen_fidelity 129 mapped declarations, up to date |
| Baseline | additions only (0 removed lines) |
| **`#print axioms PsiQ2.ChenCountExponent2.chenCountExp2_lower`** (mine) | `[propext, Classical.choice, Quot.sound]` |
| The freeze commit | holds only freeze files; its message describes the freeze |

## The statements, read by `#check` and `#print`

- **`chenCountExp2 X`** is `{p ∈ Ioc X (2X) | p.Prime ∧ IsAlmostPrime 2 (2p + 1) ∧ ∀ r prime, r ∣ 2p + 1 → X^{103/1000} ≤ r}.card`.
- **`chenCountExp2_lower`:** ∃ X₀, ∀ X ≥ X₀, vConst·(2e^γ)/80000·X/(log X)² ≤ chenCountExp2 X. It is the unconditional instance of `chenCountExp2_lower_of`, with no premises.
- **`chenCountExp2_le_chenCountExp`** for X ≥ 1, proved by monotonicity of rpow.

## WS0 arithmetic, recomputed by me

- **Brief 94's uniform per-piece bound:** (1/3)·(9/300) = 1/100 exactly, which leaves nothing. Correct, and a sanity anchor records it.
- **The sharpened bound:** (1/3)·Σ_{i<9} 1/(300 + i) ≈ 0.0098691, leaving 1.31·10⁻⁴ under 1/100.
- **`nine_piece_cost_le` with the losses** (exact fractions, mine): Σ (100001/300000)(1/(300 + i) + 10⁻⁶) ≈ 0.0098722 ≤ 499/50000 − 1/10000 = 0.00988. True.
- **The continuous threshold:** (1/3)·log 1.03 ≈ 0.009853 < 1/100, and e^{0.03}/10 ≈ 0.1030455. So Brief 94's threshold was against the Lean margin. My 70% prediction holds, and no correction is needed.

## WS2, checked

My own search result shows the Green–Tao §6 sentence. It attributes the 3/11 value to Iwaniec's unpublished notes, in the context of Chen primes p with p + 2 a P₂. **The builder's correction is right:** my spec read it as Chen's theorem without saying which form, and the form is p + 2. The paper now says "for p + 2". Sources opened and not opened are listed honestly. No derivation is claimed.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Threshold against the Lean margin | ~70% | yes |
| 103/1000 fits with the existing pieces as they stood | ~35% | no; the uniform bound fails |
| Fits with a refinement | a further ~20% | yes: the same pieces, with a sharper per-piece bound |
| Lean above 51/500 | ~60% | yes |
| Exactly 103/1000 | ~45% | yes |
| K below half of Brief 94's | ~40% | yes, 25 times smaller |
| Green–Tao confirmed | ~90% | yes, with the p + 2 correction |
| Derivation found | ~30% | no |
| Recommendation names a distribution input | ~50%; "not determinable" ~35% | "not determinable", while naming (a) a level above x^{1/2} as one candidate |
| Fidelity passes after T0 unchanged | ~85% | yes |

## Assessment of the result

As planned, this closes the subtraction route. 103/1000 against 51/500 is a small gain, and it costs a factor of 25 in K, because the slack left in the margin drops from 1/400 to 10⁻⁴. It is the limit of the route against the proved margin. Further exponent work needs one of the WS3 ingredients, not more polishing.

## Paper v52 (reviewer)

Made from v51 in a scratch copy of the repository; regenerated with `export_docx_sg.js`; p. 23 render-checked; 0 nested sub/sup and 0 em dashes.
- **Theorem 41 closing paragraph:** the subtraction sentence now gives X^{103/1000}, "K divided by 50" (relative to Theorem 41's K, /1600 → /80000), and "against the margin proved in Lean this is the limit of that route". The sentence on 3/11 now cites Green and Tao [18, §6] for the attribution to unpublished lecture notes of Iwaniec, for p + 2, and keeps "we have not found its derivation in a source we could open".
- **§10:** adds `chenCountExp2_lower`.
- **Reference 18:** Green and Tao, J. Théor. Nombres Bordeaux 18 (2006), 147–187. The journal details are from the reviewer's knowledge, not an opened page; the next brief should confirm them from the journal or arXiv listing.

The device was unreachable when v52 was made, so v52 (md and docx) and this file were delivered to Alby for placing in `paper/` and `review/independent_scoring/` before the next T0.
