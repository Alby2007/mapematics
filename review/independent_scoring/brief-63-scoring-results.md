# Brief 63: independent scoring results

Scored 2026-12-23 against `holdout/brief-63-expectations.md`, from a fresh fetch at `master` = `e7c2335`. The tag `brief-63` exists only on the builder's machine, at `e7c2335`, and was not pushed, as instructed. `brief-62` = `2ca5eba`, pushed.

Builders: Devin did T0 and WS0–WS3, then stalled twice on WS4. Claude Code, working from the handover `specs/math-atlas-brief-63-claude-code.md`, did WS4 and WS5.

## Checks

- History is linear from `2ca5eba`.
- Deletions: one line each in the README and INDEX, plus the reviewer's own three-line Brief 62 paper update.
- `check.sh` gained one line, the new fingerprint wiring; its logic is unchanged. `KFrameInterface.lean` and `TypeII.lean` are untouched.
- The reviewer's four files were committed byte-for-byte unchanged: the spec, the WS4 continuation, the Claude Code handover, and the Brief 62 scoring file.
- The added Lean lines contain no forbidden tokens. `Vaughan.lean` uses LF line endings.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18580 jobs). `check.sh` exits 0, with 3140 fingerprint entries and every earlier baseline unchanged.
- The definitions, as printed by `#print`, are the textbook objects:
  - `mangoldtSeq` = Λ;
  - `truncMangoldtBelow U` = Λ·1_{n≤U}, and `truncMoebiusBelow V` = μ·1_{n≤V};
  - `logSeq` = log n, and `oneSeq` = 1 on n ≥ 1;
  - `vaughanAlpha` and `vaughanBeta` match the book's α_j and β_j (§19.1).
- The endpoints, as printed by `#check`:
  - **`vaughan_identity`**: for every real U and V and every n ≥ 1, Λ(n) = Λ_{≤U}(n) + (μ_{≤V} ∗ log)(n) − ((μ_{≤V} ∗ Λ_{≤U}) ∗ 1)(n) + lambdaFlat U V n. It is unconditional, exactly as expected, and uses the frozen `lambdaFlat`.
  - **`lambdaSharp`** = Λ − lambdaFlat.
  - **`lambdaFlat_mul_coprime_indicator`**: the coprimality factorization over divisor pairs, with no hypotheses.
  - **`lambdaFlat_dyadic_decomposition`**: for 1 ≤ n ≤ x, lambdaFlat·1_{(n,r)=1} = Σ_{j=1}^{log₂x+1} (α_j ∗ β_j)(n). It is exact.
  - **`corollary26_7_holds`**: for x, Q ≥ 2 and U, V ∈ [1, x], Σ_{q≤Q} (q/φ(q)) Σ_{χ primitive} maxTruncatedCharSum(Λ♭·1_{(·,r)=1}) ≤ 1800·(x + Qx/√U + Qx/√V + Q²√x)·(log x)³.
  - **`corollary26_7_holds_windowed`**: the same, with `windowedMaxRestricted`, the book's S_r.
- `#print axioms` gives the standard three for `vaughan_identity` and `corollary26_7_holds_windowed`.
- Dependency closure of `corollary26_7_holds_windowed`: 312 project declarations, **no obligation Prop anywhere**. It rests only on Theorem 24 and the character large sieve.

## Notes

- **Windowed form.** `windowedMaxRestricted` (frozen in Brief 60) takes integer y with √x ≤ y. So it can miss the partial sum at ⌊√x⌋ that the book's real-y window includes. This is a property of the frozen definition, and the builder recorded it in §19.2. `corollary26_7_holds` (the maximum over all y ≤ x) dominates both, so nothing is lost.
- **Gate repair.** The first gate run failed on two apostrophe-suffixed names. One was a duplicate and was removed; the other was renamed. The gate itself was not edited. This is the same issue as Brief 61's, handled the same way.
- **Constant.** 1800 comes from crude per-block bounds times at most 3·log x blocks, with no geometric series. The book's stated (log x)³ holds for every term.
- **Lines.** WS1–WS3 came to about 1180 (predicted 500–900). WS4 came to about 480 (budget 200–500).

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 | done | Done; `brief-62` tag pushed |
| WS0 extraction | done; identity matches (~80%) | Done; it matches. Corollary 26.7's statement and the j-range U < 2^j ≤ 2x/V were recorded verbatim |
| WS1 convolution algebra and identity | ~90% | Done |
| WS2 coprimality and dyadic decomposition | ~85% | Done |
| WS3 norm and support facts | ~90% | Done |
| WS4 Corollary 26.7 | ~45% | **Done**, both forms. Devin looped twice on the arithmetic; Claude Code finished it in about an hour |
| WS5 freeze | done | Done |

## Failure modes

None triggered. `KFrameInterface.lean` was reused and not edited. The identity is unconditional, as the book has it. The decomposition is exact. Corollary 26.7 was proved with no added hypotheses (U, V ∈ [1, x], as in the book). WS0 has page references.

## Verdict

Full marks. The type-II limb of the K-frame is now complete for the prime sequence: Vaughan's identity, the dyadic decomposition, and Corollary 26.7 rest on the machine-checked Theorem 26.6 and the character large sieve, with no obligation in the closure. What remains on the supply side is the short pieces Λ − Λ♭ (type-I estimates and the trivial bound) and the small-conductor limb, Theorem 26.4, which is the Siegel–Walfisz wall.
