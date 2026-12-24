# Math Atlas: Brief 90

Siegel–Walfisz, part 7 (Stage A): from ψ to π, the registered obligation proved, and the unconditional endpoint for 2p + 1

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 89 proved `siegelWalfisz_psi`: for every A > 0 there are K and c > 0 with

|ψ(x; q, a) − x/φ(q)| ≤ K·x·e^{−c√log x}

for (a, q) = 1, q ≤ (log x)^A and x above an explicit threshold. The constant c is ineffective.

The registered obligation (`AnalyticObligations.lean:171`, frozen) is about primes rather than ψ:

```
def siegelWalfisz_obligation : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℕ,
    ∀ x : ℕ, x₀ ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
      Nat.Coprime a q →
        |(primeCountAP x q a : ℝ) - logIntegral x / (Nat.totient q : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x))
```

This brief does three things:
- carries out the plan's §3 reduction, ψ → θ → π, then the comparison with li;
- proves `siegelWalfisz_proved : siegelWalfisz_obligation`, against the registered statement unchanged;
- composes it with Brief 82's `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` to give the endpoint with **no premises**: for every P₀ there is a prime p > P₀ with 2p + 1 having at most two prime factors, counted with multiplicity.

**The honesty frame.** The wording below goes into every record:
- The result is a formalisation of known mathematics: a Chen-type theorem for the linear form 2p + 1. It is not new, and nothing is called a discovery.
- The proof depends on Siegel's theorem, so its implicit constants are ineffective. The endpoint is an existence statement and gives no explicit p.
- Nothing here proves that infinitely many Sophie Germain primes exist. The Sophie Germain conjecture remains open, and the parity barrier is untouched.

## Read first

- `AGENTS.md`.
- `docs/siegel_walfisz_plan.md`: §3 (the reduction) and Stage A.
- The Brief 89 scoring, `review/independent_scoring/brief-89-scoring-results.md`, "For Brief 90".
- The frozen sources:
  - `AnalyticObligations.lean`: `primeCountAP`, `logIntegral`, `siegelWalfisz_obligation`;
  - `MoebiusProgressions.lean` (Brief 67): `thetaAP`, `logStep`, `thetaAP_eq_abel`, `liAbel`, `liAbel_eq`, `abs_liAbel_sub_le`. Note that the last of these compares `liAbel N` with N, not with `logIntegral N`;
  - `Siegel.lean`: `siegelWalfisz_psi`;
  - `PerronShift.lean`: `psiAP`;
  - `LinearSieveProof.lean:1028`: `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`.
- In the pinned mathlib: `Chebyshev.psi_sub_theta_le` (ψ(x) − θ(x) ≤ 2√x·log x) and `theta_le_psi`.
- `review/hypothesis-fidelity-audit.md`: where `siegelWalfisz_obligation` was checked against Montgomery–Vaughan Corollary 11.21.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-89` tag** (at `3606a2e`), and verify `master` and the tags `brief-65` to `brief-89` with `git ls-remote`. Create `brief-90` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-90.md`;
- `review/independent_scoring/brief-89-scoring-results.md`.

## WS0. The reduction on paper, before WS2's Lean (own commit, records only)

The plan's §3 is a sketch. In a new §47.0 of the notes, write the full reduction from WS1 item 2 to the registered statement, with every constant. It must settle two points:
- **(a)** the M(N) versus li comparison to O(1) (WS2 item 2);
- **(b)** uniformity in q. The inner sum runs over all n < N, but the θ estimate at level A applies only when q ≤ (log n)^A, which fails for small n.

For (b): Siegel–Walfisz for θ at level A′ = 2A covers every n ≥ √N with q ≤ (log N)^A, since then (log n)^{2A} ≥ (log N)^{2A}/2^{2A} ≥ q once (log N)^A ≥ 4^A. So apply WS1 at 2A on n ∈ [√N, N), and use the trivial bound |E(n)| ≪ n log n on n < √N, which contributes O(√N·log N). **Check this, and use it or a correct alternative.**

**Stop rule:** if either point does not close on paper, stop before WS2's Lean and report.

## WS1. ψ to θ (own commit)

New file `lean/PsiQ2/Analytic/SiegelWalfiszPi.lean`.

1. **The progression difference:** 0 ≤ psiAP x q a − thetaAP ⌊x⌋₊ q a ≤ ψ(x) − θ(x) ≤ 2√x·log x, for x ≥ 1. Every term of psiAP that is not a prime is a prime power p^k with k ≥ 2, and has a non-negative weight. Relate the two sums' index sets explicitly: `psiAP` runs over `Icc 1 ⌊x⌋₊`, and `thetaAP` over `range (N + 1)` with primes only.
2. **Siegel–Walfisz for θ:** for every A > 0 there are K and c > 0, and a threshold, such that |thetaAP N q a − N/φ(q)| ≤ K·N·e^{−c√log N} for natural N above the threshold, q ≤ (log N)^A and (a, q) = 1. It follows from `siegelWalfisz_psi` and item 1, with √N·log N ≤ N·e^{−c√log N} eventually. State the eventual inequality as its own lemma, with an explicit threshold.

## WS2. θ to π (own commits)

Write E(n) := thetaAP n q a − n/φ(q).

1. **The inverted Abel identity.** For N ≥ 2:

   primeCountAP N q a = thetaAP N q a / log N + Σ_{n ∈ Ico 2 N} thetaAP n q a·(1/log n − 1/log(n + 1)).

   Derive it from `thetaAP_eq_abel`, or directly by summation by parts on the prime indicator; say which. Watch the n = 0 and 1 terms: `thetaAP` and `primeCountAP` both count from 0, and there are no primes below 2.
2. **The same transform of n ↦ n/φ(q), compared with li.** Define

   M(N) := (N/log N + Σ_{n ∈ Ico 2 N} n·(1/log n − 1/log(n + 1)))/φ(q),

   and prove |φ(q)·M(N) − logIntegral N| ≤ K, with K absolute. **The target is O(1), not O(N/log²N), which would be too weak.** The route:
   - integrate by parts: li(N) = N/log N − 2/log 2 + ∫₂^N dt/log²t;
   - n(1/log n − 1/log(n + 1)) = ∫_n^{n+1} n/(t·log²t) dt;
   - so each term differs from ∫_n^{n+1} dt/log²t by ∫_n^{n+1} (1 − n/t)/log²t dt ≤ 1/(n·log²n), and the total of these is O(1).

   **Do not use a bound this brief has not proved.** `abs_liAbel_sub_le` compares `liAbel N` with N, a different comparison. If you route through `liAbel_eq`, show exactly how.
3. **The error transform.** primeCountAP N q a − logIntegral N/φ(q) equals

   E(N)/log N + Σ_{n ∈ Ico 2 N} E(n)(1/log n − 1/log(n + 1)) + (M(N) − logIntegral N/φ(q)).

   Bound it:
   - |E(n)| ≤ K·n·e^{−c√log n} for √N ≤ n < N, by WS1 item 2 at level 2A (WS0 (b));
   - |E(n)| ≤ n·log n + n for n < √N, trivially;
   - 0 ≤ 1/log n − 1/log(n + 1) ≤ 1/(n log²n).

   Split the sum at √N and use e^{−c√log n} ≤ e^{−(c/√2)√log N} for n ≥ √N. The range n < √N contributes O(√N·log N). The result is K·N·e^{−c′√log N} with c′ = c/√2 (or any c′ > 0).

   **Uniformity in q:** every constant must be independent of q and a. Use the split worked out in WS0 point (b).

## WS3. The obligation and the endpoint (own commit)

1. **`siegelWalfisz_proved : siegelWalfisz_obligation`.** The statement is the registered one, imported, not restated. Choose x₀ to absorb every threshold: those of WS1 and WS2 at level 2A, the explicit `theorem12_4_logPower` threshold, and log x ≥ 5. The constants C and c depend on A, and c is ineffective; say so in the docstring.
2. **The endpoint:**

   ```
   theorem exists_prime_almostPrime_two_mul_add_one :
       ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)
   ```

   It is proved as `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz siegelWalfisz_proved`. Its HEADLINE line must show `premises=[]`, and its closure must show `assumed=[]`.
3. **A sanity corollary,** for the README: the same statement packaged as `Set.Infinite {p | p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)}`.

## WS4. Audit, records and freeze

**Audit.**
- Add the headlines:
  - WS1 item 2;
  - WS2's identity and error bound;
  - `siegelWalfisz_proved`;
  - the endpoint and its `Set.Infinite` form.
- **The baseline's only change to an existing line is:**

  ```
  < HYP PsiQ2.siegelWalfisz_obligation | kind=obligation | status=open
  > HYP PsiQ2.siegelWalfisz_obligation | kind=obligation | status=proved
  ```

  together with whatever `HYP_CONCLUDED_BY` or closure lines the audit tool attaches to a newly proved obligation, as when `linearSieve_obligation` was proved in Brief 82. Every existing HEADLINE line that lists `siegelWalfisz_obligation` keeps its premises, since those theorems still take the hypothesis. Their closure lines must now classify it as proved.
- **Report the full list of HEADLINE_CLOSURE lines that changed,** and confirm that none became "unjustified".

**Records.** This is the largest records change since Brief 82. Use the honesty frame's wording.
- **`docs/ENDPOINTS.md`,** via `tools/gen_endpoints.py`: add the endpoint as current, with no premises, and mark Brief 82's `…_of_siegelWalfisz` row as superseded.
- **`docs/STATUS.md`:**
  - the registry row for `siegelWalfisz_obligation` is proved, so the records check passes;
  - the open-obligations classification (§3.1) is updated, with (a) now empty;
  - the headline status line is rewritten.
- **The README:**
  - the status section and the latest-frozen-brief line;
  - one paragraph stating the result, its ineffectivity, that it is a formalisation of a known theorem, and that the Sophie Germain conjecture remains open.
- **The plan:** Stage A marked built; the programme closed, with a summary of Briefs 84–90 and the line count.
- §47 of the notes, the notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
- **`review/hypothesis-fidelity-audit.md` is the reviewer's file.** Do not edit it.

**Freeze.**
- `FINGERPRINT_brief90.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.** Commit the README line and the fingerprint file together.
- The local tag `brief-90`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **Never edit `siegelWalfisz_obligation`** or any frozen statement to make the proof fit. If the registered statement turns out not to follow, stop and report the exact gap.
- **Never claim more than the endpoint states:** no Sophie Germain primes, no effective bound, no "new".
- **Order of work:** WS0 → WS1 → WS2 → WS3 → WS4.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-90-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; cite pages.
- **No posting:** no mathlib PRs, Zulip posts or emails. Alby decides and posts.
- Do not bump mathlib.

## Out of scope

- The paper. The reviewer updates it after scoring, with a new theorem and abstract.
- Any further obligation (`SGDyadic`, `Thm9Statement`, and the rest).
- Effective versions.

## Report

- WS0: the reduction on paper; how (a) and (b) were resolved.
- WS1: the ψ → θ lemmas and the threshold.
- WS2: the identity, the M(N) comparison and its error, the error transform and its uniformity in q.
- WS3: `siegelWalfisz_proved` and the endpoint as built, with the HEADLINE and closure lines verbatim.
- The obligation-baseline diff, in full.
- The records changed.
- Line count, and the total for Briefs 84–90.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
