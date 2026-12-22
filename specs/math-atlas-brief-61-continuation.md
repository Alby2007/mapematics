# Brief 61: continuation after the progress report at eff27ce

Good progress, and the report is honest. The reviewer has read the statements in `Perron.lean` at `eff27ce`, and the remaining WS1 work is now fixed below. Follow it as written. It is two lemmas and one case split; nothing in it is new mathematics.

## Anti-loop rule (applies from now on)

- Write each lemma in full first, then compile.
- If one goal takes more than **three** compile cycles, split it into a standalone helper lemma with explicit `have` steps and compile that alone.
- If the helper also takes more than three cycles, **stop**. Commit what compiles and report the exact goal state. Do not try a fourth variation.
- One-line edits against multi-minute compiles are not allowed: batch fixes before recompiling.

## Housekeeping (own commit, first)

Commit `review/independent_scoring/briefs-38-60-recheck.md` unchanged, with the message "Commit reviewer recheck of Briefs 38–60". It is reviewer material, and the reviewer asks for it to be committed.

## Step A. Small regime for y > 1 (`perronMean_norm_le_right_small`)

```
theorem perronMean_norm_le_right_small (y α T : ℝ) (hy1 : 1 < y)
    (hα : 0 < α) (hT : 0 < T) (hαT : α ≤ T) :
    ‖perronMean y α T‖ ≤ 2 * Real.exp (-α * Real.log y) / Real.pi
```

Mirror `perronMean_sub_one_le_small`, using the right rectangle of width T: `[α, α + T] × [−T, T]`.

1. Cauchy–Goursat on the right rectangle gives no residue. `1f4435a` already provides it; `perronMean_right_deformation` at `A = T` is exactly the needed identity.
2. **Right edge** (Re s = α + T, length 2T): ‖y^{−s}/s‖ ≤ y^{−α−T}/(α + T) ≤ y^{−α}/T, so this edge contributes at most 2y^{−α}.
3. **Horizontal edges** (Im s = ±T, Re s ∈ [α, α + T], length T each): ‖y^{−s}/s‖ ≤ y^{−α}/T, so they contribute at most 2y^{−α} together.
4. Divide by 2π: the total is at most 4y^{−α}/(2π) = 2y^{−α}/π.

Use length × sup throughout. Do not integrate any exponential exactly. y^{−Re s} ≤ y^{−α} holds because y > 1 and Re s ≥ α.

**Fallback,** only if Step A fractures under the anti-loop rule: any constant C_A ≤ 2 in place of 2/π is acceptable. Report the constant actually proved.

## Step B. The assembled lemma (`perron_lemma`)

This is the shape that WS2 consumes. Write ι(y) = 1 if y < 1 and 0 otherwise.

```
theorem perron_lemma (y α T : ℝ) (hy0 : 0 < y) (hyne : y ≠ 1)
    (hα : 0 < α) (hT : 1 ≤ T) :
    ‖perronMean y α T - (if y < 1 then 1 else 0)‖
      ≤ 2 * Real.exp (-α * Real.log y) / max 1 (T * |Real.log y|)
```

together with the existing `perronMean_one_sub_half` for y = 1. Write y^{−α} = exp(−α log y) and m = max(1, T|log y|).

**Case y < 1.** Here y^{−α} ≥ 1, since log y < 0.

| Sub-case | Use | Bound, divided by y^{−α}/m |
|---|---|---|
| T\|log y\| ≥ 1 | `perronMean_sub_one_le` (it has no regime hypothesis) | 1/π, since m = T\|log y\| |
| T\|log y\| < 1 and α ≤ T | `perronMean_sub_one_le_small` (note exp(α\|log y\|) = y^{−α}) | 3/π, since m = 1 |
| T\|log y\| < 1 and α > T | `perronMean_norm_le` gives ‖mean‖ ≤ T y^{−α}/(πα) ≤ y^{−α}/π. Then ‖mean − 1‖ ≤ y^{−α}/π + 1 ≤ (1 + 1/π)·y^{−α}, using y^{−α} ≥ 1 | 1 + 1/π |

**Case y > 1.** The indicator is 0.

| Sub-case | Use | Bound, divided by y^{−α}/m |
|---|---|---|
| T log y ≥ 1 | `perronMean_norm_le_right` | 1/π |
| T log y < 1 and α ≤ T | Step A | 2/π |
| T log y < 1 and α > T | `perronMean_norm_le`, which gives ‖mean‖ ≤ y^{−α}/π | 1/π |

Every entry is at most 2, so C = 2 is the uniform constant.

Structure the proof as `rcases lt_or_gt_of_ne hyne`, then `by_cases` on `1 ≤ T * |log y|`, then `by_cases` on `α ≤ T`. That makes six leaves. Each leaf is one existing lemma, plus `max_eq_left` or `max_eq_right`, plus a monotone-division step. Prove a helper `div_le_of_le_mul_max` once and reuse it in every leaf.

## Then: stop and push (reviewer checkpoint)

When Steps A and B compile, WS1 is complete. Before any WS2 work:

1. Run `check.sh` and confirm that `Perron.lean` has zero `sorry`.
2. **Push `master`** (normal push, no force, **no tag**) and confirm with `git ls-remote origin`. This deliberately changes the original "do not push" rule: the reviewer will rebuild and check the Perron lemma from a fresh clone before anything is built on top of it. That is the point of the "Perron first, alone" ordering.
3. Report the WS1 summary: final line count, the constants per regime, and the exact statements of `perron_lemma` and `perronMean_one_sub_half`.

Wait for the reviewer's go-ahead before starting WS2.
