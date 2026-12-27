# Brief 111: independent scoring results

Reviewer: Claude (independent instance). Fresh clone at `/tmp/mp`, `origin/master` = `3b57709`.

## Verdict

**Full marks.** Records only, as specified. The brief produced the most important finding of the 3/11 route: **`wellFactorableLevel_obligation θ` is false for every θ as encoded**, so every theorem with it as a premise, Theorem 42 included, is vacuously true. I confirmed it independently in Lean. I scored Briefs 104 to 110 without catching it, and my Brief 111 expectations did not predict it. That is a reviewer failure, recorded below with a process fix.

## Checks

| Check | Result |
|---|---|
| History | linear from `978dd8e`, 8 commits, 0 merges |
| T0 `2fba50a` | spec and Brief 110 scoring byte-identical to the reviewer copies (`cmp`); paper md and docx sha256 identical to the device working copies (v58); paper unchanged after T0 |
| Lean | no `.lean` file changed (`git diff --name-only 978dd8e 3b57709 -- '*.lean'` empty); fingerprint and baseline unchanged |
| `lake build` | 18829 jobs, OK |
| `check.sh` | CHECK_EXIT:0 (below) |
| Fidelity | rows for Theorem 42 and Hypothesis (WF_θ) present; FIDELITY_STATEMENTS regenerated |
| Paper | not edited by the builder |
| No overclaim | H described as open (intended) and false (encoded) throughout; nothing called new |

## The finding, verified

The definition reads `∀ ε : ℝ, 0 < ε → ∃ μ : ℝ, 0 < μ ∧ μ < θ - ε ∧ …`. For ε ≥ θ no μ exists. My scratch check (`/tmp/fx.lean`, against the built library):

```
theorem H_false (θ : ℝ) : ¬ wellFactorableLevel_obligation θ := by
  intro h
  by_cases hθ : 0 < θ
  · obtain ⟨μ, h1, h2, -⟩ := h θ hθ; linarith
  · obtain ⟨μ, h1, h2, -⟩ := h 1 one_pos; linarith
-- 'H_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The paper v58 Hypothesis (WF_θ) has the same quantifier ("For every ε > 0 there is μ with 0 < μ < θ − ε"). Iwaniec's Theorem 1 has 0 < ε < 1/3; the encoding dropped the bound.

**Consequence.** `chenCount311_lower_of` and its relatives are vacuous as stated. Theorem 41 (X^{13/96}) is unaffected: it has no premise. The machinery of Briefs 105 to 110 is unaffected as mathematics: the builder's reading (`ChenMainTermsWF.lean` uses H only at ε = 1/2000) means the C1 repair consumes it with one extra argument. I agree with that reading from the cited lines.

## Sources spot-checked (BFI I, the Brief 103 copy in `tmp/b103/bfi1/`)

- Theorem 8, p. 208: θ₁ < 1/3, θ₂ < 1/5, 5θ₁ + 2θ₂ < 2, θ₁ + θ₂ < 29/56. Recorded correctly.
- Definition of well factorable, p. 208, and Theorem 10, p. 209, level x^{4/7−ε}. Recorded correctly.

I did not reopen Maynard I–II, Lichtman or the Deshouillers–Iwaniec scan this round.

## Against my expectations

| Prediction | Outcome |
|---|---|
| Fidelity row, Theorem 42 exact (~90%) | hit, "exact given its premise" |
| Wording mismatch found (~50%) | hit: ε unrestricted, "weighted count", x an integer |
| RC refreshed, conditional explicit (~90%) | hit, and it names the falsity finding |
| H not directly implied by BFI Thm 10 (~60%) | hit |
| A candidate correction recorded (~40%) | hit (C1, C2a, C2b) |
| DI opened (~35%) | hit (GDZ scan, Thm 12 p. 237) |
| WS3 not settled (~55%) | hit, with the obstruction located at the parity of d |
| First node the Weil bound (~60%) | miss: a records brief fixing the hypothesis, which is the better answer |
| **Not predicted** | H false for every θ |

## Reviewer failure and process fix

I wrote H's shape in Brief 104 and scored 104 to 110 by checking build, axioms, numerics and records, never by asking whether a premise is satisfiable. A false premise passes every one of those checks. Fix, from Brief 112 on: every open hypothesis that a headline assumes gets a **non-vacuity check** before scoring (a refutation attempt on the quantifier prefix, plus where possible a proved instance at a weaker parameter), and the reviewer runs it, not only the builder.

## Paper

v58's Theorem 42 rests on the defective hypothesis. I am **not** editing the paper this round: a corrected Hypothesis (WF_θ) should cite the corrected Lean declarations, which Brief 112 adds. v59 follows Brief 112. Until then v58 should not be shared.

## Gate

`bash PsiQ2/check.sh` from a fresh clone: `PsiQ2 integrity checks passed`, `CHECK_EXIT:0`; fidelity 56 items, up to date.
