# Brief 90: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `af977f0`.

## Verdict

**Full marks.**
- `siegelWalfisz_proved : siegelWalfisz_obligation` is proved against the registered statement, imported and unchanged.
- The endpoint `exists_prime_almostPrime_two_mul_add_one`, and its `Set.Infinite` form, have no premises, no assumed hypotheses in their closure, and only the three standard axioms.
- **The Chen-type theorem for 2p + 1 is machine-checked unconditionally.** Its constants are ineffective, through Siegel's theorem.
- The Siegel–Walfisz programme (Briefs 84–90) is closed.

## Checks

| Check | Result |
|---|---|
| History linear from `3606a2e`, no rewrites | yes |
| T0 (`ccad8f8`): spec and Brief 89 scoring, byte-identical, nothing else | yes (2 files) |
| `AnalyticObligations.lean`, `MoebiusProgressions.lean`, `LinearSieveProof.lean`, `AlmostPrime.lean` | untouched (`AlmostPrime.lean` last changed in Brief 31) |
| Lean files changed | only `SiegelWalfiszPi.lean`, the audit, the fingerprint and the check script |
| `lake build` | OK, 18709 jobs |
| `bash PsiQ2/check.sh` | exit 0; 5641 fingerprint entries (all 5614 unchanged); 0 broken links; "records check: latest brief 90, 34 registry entries, 0 disagreement(s)"; "endpoint map: 32 endpoints, up to date" |

## Independent verification, in a scratch file in /tmp outside the repo, via `lake env lean`

```
'PsiQ2.exists_prime_almostPrime_two_mul_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PsiQ2.siegelWalfisz_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
PsiQ2.siegelWalfisz_proved : PsiQ2.siegelWalfisz_obligation
PsiQ2.exists_prime_almostPrime_two_mul_add_one : ∀ (P₀ : ℕ),
  ∃ p, P₀ < p ∧ Nat.Prime p ∧ PsiQ2.IsAlmostPrime 2 (2 * p + 1)
def PsiQ2.IsAlmostPrime : ℕ → ℕ → Prop := fun k n => n ≠ 0 ∧ n.primeFactorsList.length ≤ k
```

`#print PsiQ2.siegelWalfisz_obligation` shows the registered definition, from ∀ A, 0 < A → ∃ C c, … down to the conclusion. It is unchanged.

## The baseline diff, in full

- **Changed:** `HYP PsiQ2.siegelWalfisz_obligation | kind=obligation | status=open` became `status=proved`. This is the only existing line that changed.
- **Added:** `HYP_CONCLUDED_BY PsiQ2.siegelWalfisz_obligation | PsiQ2.siegelWalfisz_proved | premises=[] | other=[]`.
- **Added:** 6 HEADLINE lines, all `premises=[]`, with the standard three axioms:
  - `exists_prime_almostPrime_two_mul_add_one`;
  - `infinite_prime_almostPrime_two_mul_add_one`;
  - `primeCountAP_eq_inv_abel`;
  - `primeCountAP_sub_li_le`;
  - `siegelWalfisz_proved`;
  - `siegelWalfisz_theta`.
- **Added:** their 6 HEADLINE_CLOSURE lines, all `assumed=[]` and `unjustified=[]`. The endpoint's closure lists as proved:
  - `pntLogPowerError`;
  - `primeInputForThm13_2`;
  - `theorem13_2_obligation`;
  - `corollary13_4_obligation`;
  - `linearSieve_obligation`;
  - `siegelWalfisz_obligation`;
  - `smallConductorInput_obligation`;
  - `switchedDistribution_obligation`.

**A correction to my brief.** I asked for the old closure lines to reclassify `siegelWalfisz_obligation` as proved. The audit does not work that way: each closure records the theorem's own premises, so the older conditional headlines correctly still list it as assumed. That is the same as in Brief 82, for `linearSieve_obligation`. The builder's account is right, and no change was needed.

## The reduction, checked

- **(a), the telescoping.** M(N + 1) − M(N) = 1/log(N + 1) exactly, since the N·(1/log N − 1/log(N + 1)) term cancels. li(N + 1) − li(N) lies in [1/log(N + 1), 1/log N]. So D(N + 1) − D(N) ∈ [−w_N, 0], with D(2) = 2/log 2. This gives 0 ≤ D(N) ≤ 2/log 2, a cleaner route than the brief's integration by parts, and `liMain_sub_logIntegral_bounds` gives exactly the stated range.
- **(b), uniformity.** For n > √N, level 2A applies once log N ≥ 4. For n ≤ √N, the trivial bound gives |E(n)| ≤ 2√N(log N + 1). Since Σ w_n ≤ 1/log 2 < 2, no split of the sum is needed. The constants are independent of q and a, as `primeCountAP_sub_li_le` states.
- **The constants:** C = 3K + 3, with exponent c/2, where c is the ineffective constant from `siegelWalfisz_psi` at level 2A. The threshold x₀ = ⌈exp(max(2L₀, 4, (c + 5)²))⌉₊ absorbs every eventual inequality.

## Against predictions

Every item was done, with no stall. The line count was 550, against my 800–2000.

## The programme, Briefs 84–90

There were 9146 lines over seven briefs, against the plan's 10,500–16,500. Every brief got full marks, and none stalled. The route differs from GSM 203 in four recorded places:
- E3 comes by moving the contour only into the zero-free region, as a derivation;
- Goldfeld's weight is (1 − u)₊⁵;
- Theorem 12.8 and Pólya–Vinogradov are dropped;
- Theorem 12.10 is proved before 12.9.

Source note S7 records the book's printed exceptional term.

## Paper, updated by the reviewer: v47

`paper/Sophie Germain primes and the arithmetic input.md` is edited on the device, uncommitted, for Brief 91's T0. It is exported to `Downloads/Sophie Germain primes and the arithmetic input 47.docx`, and pp. 22–23 were render-checked.
- **New:** Theorem 41 (Hypothesis (SW) holds; consequently P₂ for 2p + 1 with no hypothesis), with a proof sketch through the four stages, a source remark on the exceptional term, and the honesty paragraph.
- **The abstract and the introduction** now state the unconditional result, with ineffective constants, and that the Sophie Germain question is open.
- **Every "not proved here" for (SW), and the stale (LS) one,** now points forward to Theorem 41 or 40. The "Theorem 15 remains the only unconditional lower bound" sentences are removed, since Theorems 35 and 41 now give unconditional lower bounds for primes.
- **§10:** tag brief-90, plus six declaration bullets for Briefs 84–90.
- **References:** [16] Davenport, *Multiplicative Number Theory*, 2nd ed. (the edition held locally).
- **Checks:** 0 nested sub/sup and 0 em dashes.
