# Math Atlas: Brief 37

**A small constant for all x ≥ 2**

## Framing

Brief 30's `piSG_le_20000_of_two_le` is still the only bound valid for every x ≥ 2. Brief 36 made the denominator bound hold for every k ≥ 0, so the sieve now works at small x too. This brief replaces 20000 by a constant around 100–200.

The plan has three ranges:

1. **Small x (below a cutover 2^{a₀}):** a counting bound π_SG(x) ≤ x/q + c₀.
2. **Middle (2^{a₀} to 2^99):** a few fixed-k ranges using `piSG_le_of_fixed_dyadic_interval_clean`.
3. **Large (x ≥ 2^99):** `piSG_le_48_of_two_pow99_le`.

**This is upper-bound work only.** Nothing here bears on whether there are infinitely many Sophie Germain primes, and nothing is to be described that way.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-36-scoring-results.md`;
- `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`;
- `specs/math-atlas-brief-37.md`.

Freeze `FINGERPRINT_brief36.txt` if it is not already frozen.

## Step 1. Counting bounds for small x (own commit)

For the small range, π_SG(x)·(log x)²/x ≤ (1/q)(log x)² + c₀·(log x)²/x. Use the elementary bound (log x)²/x ≤ 1 for x ≥ 1, which follows from log x ≤ √x. Then for 2 ≤ x < 2^{a₀} the constant is at most (1/q)(a₀ log 2)² + c₀.

Three bounds, in increasing strength. Prove 1a; 1b and 1c are for the stretch targets.

- **1a `piSG_le_half_add`**: π_SG(x) ≤ x/2 + c₀ with explicit c₀ ≤ 2. Primes are 2 or odd.
- **1b `piSG_le_sixth_add`**: π_SG(x) ≤ x/6 + c₀ with c₀ ≤ 3. A Sophie Germain prime n > 3 has n ≡ 5 (mod 6). It is odd, and if n ≡ 1 (mod 3) then 3 ∣ 2n + 1 > 3.
- **1c `piSG_le_tenth_add`**: π_SG(x) ≤ x/10 + c₀ with c₀ ≤ 6. A Sophie Germain prime n > 5 also avoids n ≡ 2 (mod 5), since then 5 ∣ 2n + 1. That leaves n ≡ 11, 23, 29 (mod 30).

Use whichever counting technique is cleanest, for example a card bound for the filter of `Finset.range` by a residue class.

## Step 2. All-x theorems (own commit each)

Combine the three ranges. Each middle range uses one fixed k on [2^a, 2^b). The reviewer's covers were computed with exactly `fixedDyadicIntervalConstantClean` and are unpadded. Split pieces further if you need padding.

| Endpoint | Small x | Middle ranges (k on [a, b)) | Worst value |
|---|---|---|---|
| **`piSG_le_200_of_two_le`** (required) | 1a below 2^24: ≤ ½(24 log 2)² + 2 ≈ 140.4 | 3 on [24, 30), 5 on [30, 41), 8 on [41, 62), 14 on [62, 99) | 184.3 |
| **`piSG_le_150_of_two_le`** | 1a below 2^24 (≈ 140.4) | 3 on [24, 27), 4 on [27, 32), 5 on [32, 38), 7 on [38, 49), 11 on [49, 69), 15 on [69, 99) | 144.4 |
| **Stretch `piSG_le_110_of_two_le`** | 1b below 2^35: ≤ (35 log 2)²/6 + 3 ≈ 101.1 | 6 on [35, 38), 7 on [38, 42), 8 on [42, 48), 10 on [48, 58), 14 on [58, 76), 18 on [76, 99) | 107.8 |
| **Stretch: best below 110** | 1c below 2^44: ≤ (44 log 2)²/10 + 6 ≈ 99.0 | 9 on [44, 49), 11 on [49, 57), 13 on [57, 70), 18 on [70, 94), 19 on [94, 99) | 96.4 |

The last row aims at 100. The margins there are about 1, so report whatever constant you actually prove.

All of the new theorems sit alongside `piSG_le_20000_of_two_le`, which is unchanged.

**Why the floor is about 90.** The sieve itself peaks between 2^40 and 2^60, where R must stay small. Below that, the counting bounds take over. Going much below 90 would need a better error term or the p = 3 refinement of D. Both are out of scope.

## Documentation

- Notebook: the all-x results; a figure or table of the three ranges; and the comment on the floor.
- README: update the headline (C, x₀) table.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-35 stay identical; add brief-36.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits, each building green.
4. New declarations alongside old ones. Do not change the statement of any existing `piSG_le_*` theorem.
5. No external code without a recorded licence check.
6. Do not create files outside the repository. Write temporary logs inside the repository under a gitignored path, or not at all.

## Out of scope

- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- The p = 3 refinement of D; a better error term.
- The papers; any mathlib PR.

## Audit

`#check` and `#print axioms` for every new endpoint; fingerprints.

## Report

Each step with its commit hash; the all-x constants proved; for any stall, the exact remaining goal; the audit; the tag `brief-37`.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
