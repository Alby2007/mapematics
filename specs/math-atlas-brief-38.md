# Math Atlas: Brief 38

**One elementary route: remove the Brief 34 fallback from the all-range closure**

## Framing

Brief 37 proved `piSG_le_100_of_two_le` (and the 110, 150 and 200 versions). An independent dependency audit of `piSG_le_100_of_two_le` found that its large-range piece still goes through Brief 34's weaker denominator bound:

- `AllX` uses `piSG_le_48_of_two_pow99_le`.
- That uses fixed clean intervals up to `2^128`, then `piSG_le_40_of_two_pow128_le`.
- That uses fixed clean intervals up to `2^160`, then **`piSG_le_40_of_two_pow160_le`**.
- That endpoint rests on `sg160_denominator_ge_224_1000_log_sq`, which uses the fallback `truncatedSelbergDenominator_ge_log_sq_div_four_sub_log` (valid for k ≥ 32). In turn that needs Brief 34's odd-sum bound for R ≥ 2^24, with the two integral comparisons `integral_four_log_div_le_tail` and `integral_log_div_self`, and the base step `sgHIccSum_two_pow32_base`.

Everything is proved, so nothing is wrong. But Brief 36's clean bound

```text
truncatedSelbergDenominator_ge_log_sq_div_four :
  (log 2^k)^2/4 + (log 2^k)/2 + 2/5 ≤ truncatedSelbergDenominator (sgBoundingSieve x z) (2^k)     (2^k ≤ z)
```

holds for every k ≥ 0 and has an elementary discrete proof. The aim is that the all-range closure uses **only** the clean bound, so there is one elementary route and the integral lemmas leave the closure of the all-x endpoints.

**This is upper-bound work only.** Nothing here bears on whether there are infinitely many Sophie Germain primes, and nothing is to be described that way. Nothing is to be called new, novel or a discovery.

## T0. Housekeeping (own commit)

- Commit `review/all-range-dependency-audit.md` and `specs/math-atlas-brief-38.md` unchanged (if not already tracked).
- Record the baseline: run the proof-term closure computation (see Step 3) on `piSG_le_100_of_two_le` and note which of the following are in it: `integral_four_log_div_le_tail`, `integral_log_div_self`, `sgHIccSum_two_pow32_base`, `truncatedSelbergDenominator_ge_log_sq_div_four_sub_log`, `sg160_denominator_ge_224_1000_log_sq`. Put the result in the Step 3 documentation.

## Step 1. Clean unrestricted tail (own commit)

Re-derive the `x ≥ 2^160` instance from the clean denominator bound. Setup: `L = Nat.log 2 x`, `k = (57 * L) / 160`, `R = 2^k`, `z = R`, and `piSG_le_of_denominator_bound` with `a = 1/4` (the clean bound minus its nonnegative terms `(log 2^k)/2 + 2/5`).

Heuristically the main-term coefficient drops from `2.9²/0.224 ≈ 38` to `2.9²/0.25 ≈ 33.6`. **Treat that as a hint, not as the proof.** The acceptance condition is the *complete* inequality at most 40 for every x ≥ 2^160. The agent must recheck all of:

- the rounding in `k = ⌊57L/160⌋`, and the lower bound on `k` at x = 2^160 (k ≥ 1 for `piSG_le_of_denominator_bound`);
- the log ratio `log x / log 2^k ≤ 29/10` (reuse `sg160_log_ratio_le_29_10` only if its hypotheses still match);
- the error term `(2^k)²(2 log 2^k + 1)⁵` (reuse `sg160_error_le_one` only if it still matches);
- the height term `z + 1 = 2^k + 1`;
- every hypothesis of `truncatedSelbergDenominator_ge_log_sq_div_four`, including `2^k ≤ z`.

If the total exceeds 40 anywhere, report the exact residual goal. Do not change the target silently.

Do not edit `sg160_denominator_ge_224_1000_log_sq` or the other Brief 34 lemmas. They stay for provenance.

## Step 2. Rewire the public endpoints (own commit each)

**First establish exactly what the fingerprint records, before changing anything.** Read `lean/PsiQ2/fingerprint.sh` and `fingerprint_check.py`, and answer: for a theorem, are the type only, or the proof term too, frozen under `--extended`? (Reviewer's reading: `fingerprint.sh` prints `@@VALUE` only when `ConstantInfo.value?` is `some`, and the committed baseline has no `@@VALUE` section for theorems such as `piSG_le_100_of_two_le`, so theorem proofs are not fingerprinted. The agent must confirm this itself, not rely on this note.)

- **If only statements are frozen (expected):** keep the public names and change the proofs in place. Do **not** add duplicate `_clean` endpoints. The theorems to re-prove are `piSG_le_40_of_two_pow160_le`, `piSG_le_40_of_two_pow128_le`, `piSG_le_48_of_two_pow99_le` and (by transitivity) the four all-x theorems `piSG_le_{200,150,110,100}_of_two_le`. Statements must stay character-identical.
  - Preserve the old proofs for provenance. Rename them to new declarations that carry the old statements, for example `piSG_le_40_of_two_pow160_le_fallback`, and keep them in the library. Check that this does not collide with the frozen baselines (new names are allowed, missing names are not).
- **If proof terms are fingerprinted:** leave every existing declaration as it is, and add `_clean` versions alongside, including `piSG_le_{200,150,110,100}_of_two_le_clean`. Do not weaken the integrity check to keep the old names.

Say in the report which case applied and cite the lines of the script that decided it.

Not in scope: the `2^256`, `2^512` and `2^1024` endpoints and the older `piSG_le_80_…`, `piSG_le_8000_…` and `piSG_le_forty_of_sgSharperX0_le` endpoints. They keep their own chains.

## Step 3. Verify the dependency closure (own commit)

Two different measures. Do not conflate them.

1. **Proof-term dependency closure (the acceptance test).** The declarations actually referenced, transitively, by the types and proof terms of the endpoint (as in the reviewer's audit: a Lean metaprogram that walks `ConstantInfo` types and values, collecting constants). Compute it for `piSG_le_100_of_two_le` (and, as a sanity check, for the 200, 150 and 110 versions).
2. **Import closure (supplementary only).** Everything brought into scope by importing `PsiQ2.SophieGermain.AllX`. It is a superset of (1) and will still contain the Brief 34 lemmas. Report its size for comparison. Do not use it as the pass/fail test.

Acceptance: none of these names appears in the **proof-term** closure of `piSG_le_100_of_two_le`:

- `integral_four_log_div_le_tail`
- `integral_log_div_self`
- `sgHIccSum_two_pow32_base`
- `truncatedSelbergDenominator_ge_log_sq_div_four_sub_log`
- `sg160_denominator_ge_224_1000_log_sq`

Implementation:

- Add a small script or Lean command (under `scripts/` or `lean/PsiQ2/`) that computes the closure and asserts the absence of the forbidden names. When an assertion fails, it must **print the shortest dependency path** (endpoint → … → forbidden name), so a failure is actionable.
- Wire it into `check.sh` if it runs in reasonable time. If not, document the command and say so in the report.
- If a forbidden name is still reachable after Step 2, report the exact path. Do not hide it by deleting or editing anything else.
- Run `#print axioms` for every re-proved or new endpoint, and add any new names to `AxiomAudit.lean`.

## Step 4. Documentation (own commit)

- **README.** The "Current status" block still names `brief-36` as the current tag. Update it to `brief-37`, or `brief-38` once tagged. The headline should describe the all-x results (200, 150, 110, 100) and the large-range constants. In the "Briefs 29–36" history section, add Briefs 37 and 38 (rename the heading to cover them), and fix the `specs/` line near the end of the directory table that names Brief 36 as current.
- **Notebook.** Add a short Brief 38 section: the new route, the one-route statement, and the closure result, saying exactly which names left the closure and which did not.
- **ARCHITECTURE.md.** If it lists the SG files or the chain, update it.
- **Constants table.** Add a single table to the notebook with **every** public `piSG_le_*` declaration (list them with a grep or a Lean command, not from memory), not only the headline results. Columns: declaration, constant, range, kind, proof route. Separate the two kinds explicitly:
  - *All-range* endpoints (valid for every `x ≥ 2`): 200, 150, 110, 100 (and the older 20000). Route: small-range counting + fixed clean intervals + clean tail.
  - *Threshold* endpoints (valid for `x ≥ 2^a`): each with its own threshold and sieve route (clean denominator, Brief 34 fallback, Brief 30–35 chains).
  The existing README table can link to it.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-37 stay identical; add brief-38.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits, each building green.
4. New declarations alongside old ones. Do not change the statement of any existing `piSG_le_*` theorem or any older definition.
5. No external code without a recorded licence check.
6. **Do not create files outside the repository, including in the system temp folder.** Write scratch files inside the repository under a gitignored path, such as `lean/.lake/scratch`, or not at all.

## Out of scope

- Any improvement of the constants (the 100 stays). Do not try for a smaller constant, and do not try the p = 3 refinement of D or a sharper error term.
- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- The papers; any mathlib PR. Do not edit `paper/`.
- Deleting any older theorem or lemma, or changing any statement, even if it is no longer used by the clean route. (Re-proving the named endpoints in Step 2 is allowed, with the old proofs preserved under new names.)

## Audit

`#check` and `#print axioms` for every new endpoint; the closure result from Step 3; fingerprints.

## Report

Each step with its commit hash; for the closure, the before and after lists from T0 and Step 3; which route Step 2 took for `AllX`; for any stall, the exact remaining goal; the audit; the tag `brief-38`. Push the tag if asked, and say whether it has been pushed.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
