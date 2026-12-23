# Brief 73: independent scoring results

Scored 2026-12-23 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `5c1af89`.

## Verdict

**Full marks.** Chen's constant comparison is machine-checked: `chenMargin_ge : 1/100 ≤ chenMargin (1/1000)`. The bound reached is 0.01184, against the reviewer's float of 0.016613. It has no premises and uses only the standard axioms. WS3 closed in full, although it was optional. The records are honest.

## Checks

| Check | Result |
|---|---|
| History linear from `85f7850` (Brief 72), no rewrites | yes |
| `brief-72` pushed (Step 0) | yes, at `85f7850` per `ls-remote` |
| T0 files byte-identical: spec, Brief 72 scoring, paper `.md` and `.docx` v34 | all four identical |
| README records fix as its own commit | `d3ef1f4` |
| `lake build` | OK, 18619 jobs |
| `bash PsiQ2/check.sh` | exit 0, "PsiQ2 integrity checks passed", 4129 fingerprint entries (all 3792 from Brief 72 unchanged), 0 broken links |
| Forbidden tokens in `ChenMargin.lean` | none |
| Apostrophe-suffixed names | none |
| Obligation baseline diff | additions only (0 removed lines); new headlines `premises=[]`, closures empty |
| Frozen Lean files touched | none (only the new file, audit, fingerprint, `check.sh`, `AxiomAudit`, `ARCHITECTURE.md`) |

## Statements (reviewer `#check` / `#print`)

```
chenMargin_ge : 1 / 100 ≤ chenMargin (1 / 1000)
chenMargin_pos : 0 < chenMargin (1 / 1000)
chenMargin_unnormalised_pos : 0 < 2 * Real.exp Real.eulerMascheroniConstant * chenMargin (1 / 1000)
axioms: [propext, Classical.choice, Quot.sound]
```

**Definition fidelity** (the bracketing bug the builder fixed in `ac9e7ad` makes this the key check). From `#print`:

- `chenMargin ε = (sieveSmallF0 (5 − 10ε) − 1/2 · ∫_{1/10}^{1/3−ε} sieveF0 (5 − 10ε − 10t)/t) − 3/5 · sieveF0 (3 − 6ε) · (1/2 · chenDelta1 ε + chenDelta2 ε)`. This matches the spec's M(ε) term for term. The integral is now closed before the T-term.
- `sieveF0 s = (1 + I(max s 3))/s`. Since I(3) = 0, this is 1/s for s ≤ 3 and (1 + I(s))/s for s ≥ 3. Correct.
- `sieveSmallF0 s = (log(max s 2 − 1) + ∫_3^{max s 4 − 1} I(t)/t)/s`. This is 0 for s ≤ 2, log(s−1)/s on [2, 4], and the full formula for s ≥ 4. Correct.
- `chenDelta1` and `chenDelta2` are the (6.3) double integrals with the spec's limits. The δ₂ coefficient is 1 (conservative). WS0 derived it from S = S₁ − ½S₂ − ½T₁ − T₂ and noted that the paper does not print the ε > 0 form.

**Enclosure arithmetic** (reviewer recomputation from the reported bounds):
- f₀ ≥ 2·0.6918956/4.99 = 0.277313;
- S₂ ≤ 0.209763 + 0.218891 = 0.428654;
- T-term ≤ (0.6/2.994)·(0.255142 + 0.000041) = 0.051139;
- M ≥ 0.011844, consistent with the builder's 0.011846.

The closed form log(2.98103)/4.99 on [1/5, 997/3000] checks by partial fractions.

WS3: `mul_sieveF0_of_mem`, `mul_sieveSmallF0_of_mem`, `hasDerivAt_mul_sieveF0` (on (3, 5)), `hasDerivAt_mul_sieveSmallF0` (on (2, 6)) and the continuity lemmas all compile. Their hypotheses are only interval bounds.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Step 0 / T0 / WS0 | done | done |
| WS1 | ~85% | done |
| WS2 | ~65% | done; 100 + 99 + 60 steps |
| WS4 ≥ 1/100 | ~60% | done; 0.0118 |
| WS3 | ~60% | done, all five |
| Records honest | ~95% | yes: "does not alone make the weighted sum positive", nothing called new |

None of the five failure modes occurred. The Brief 72 pattern (records left uncommitted after the freeze) did not recur for the builder's own files.

## Notes

1. **Definition bug caught by the builder.** In `10ace42` the S₂ integral swallowed the T-term. `chenMargin_eq` exposed it, and the fix landed in `ac9e7ad` before any use. It is recorded in §30.2 and was reported unprompted. Good practice. Pinned history is unaffected, since the fingerprint is taken at the freeze.
2. **Foreign working-tree edit.** `lean/PsiQ2/ARCHITECTURE.md` on the device has uncommitted edits (+137/−12, mtime 13:12) that the builder says it did not write. They document the `General/`, `GeneralQ/` and `Parametric/` v3/v4 layers. The reviewer checked that all 46 `.lean` paths they name exist, and that `psiRatio_le_of_card_sylow_eq_two_mul_add_one` exists. The edit is a plausible records gap-fill, but its author is unknown. Alby should confirm it; if confirmed, Brief 74's T0 commits it as a separate records commit, and otherwise reverts it.
3. **Paper.** v35 adds Theorem 36 (the margin), an abstract sentence, an intro sentence, tag brief-73, and the declaration list. It also removes the last nested subscript in the paper, in Theorem 34's y₁, renamed v.
