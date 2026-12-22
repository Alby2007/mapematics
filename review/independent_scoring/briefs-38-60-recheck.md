# Briefs 38–60: independent recheck

Done 2026-12-22, from a fresh fetch, at tag `brief-60` = `c05f299`. Brief 61 is not pushed and is not covered.

## Repository integrity

- All tags `brief-38` to `brief-60` exist on origin. Each is an ancestor of the next, and `brief-60` is an ancestor of `master`.
- Lean diff `brief-37..brief-60`: +1,532,788 lines and −4. The four deletions are:
  - `check.sh` and `fingerprint.sh`: the scan globs were widened to one more folder level, which is stricter;
  - `ThresholdBounds.lean`: the Brief 34 proof of `piSG_le_40_of_two_pow160_le` was replaced by a proof through the clean denominator bound (Brief 38). The name and the statement are unchanged.
- Added Lean lines outside Blueprint: no `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, `set_option`, skipKernel, `axiom` or `@[extern]`.
- Rebuilt independently: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18572 jobs). `check.sh` exits 0.
  - Every fingerprint baseline, up to `brief-60` with 2898 entries, is unchanged.
  - All 3086 axiom-audit entries use only `[propext, Classical.choice, Quot.sound]` or a subset.
- The obligation, interface and conditional files contain only `def … : Prop` and definitions. They contain no axioms.

## Statements checked against the paper

| Paper | Lean | Checked statement |
|---|---|---|
| Cor. 12 | `piSG_le_46_of_two_le` | 2 ≤ x ⟹ π_SG(x) ≤ 46x/log²x |
| Thm 11 | `piSG_le_28_of_two_pow99_le` and `piSG_le_20_of_two_pow1024_le` | 28 from 2^99; 20 from 2^1024 |
| Small range | `piSG_le_fourteenth_add` | π_SG(x) ≤ x/14 + 79/14 for all x |
| Lemma 14 | `sum_primesLE_reciprocal_le_log_log_add` | n ≥ 4 ⟹ Σ_{p≤n} 1/p ≤ log log n + C, where C = 1 + log 4/log 2 + log 2(1/log 2 − 1/log 3) − log log 2 ≈ 3.74 |
| Thm 15 | `sg_brun_lower_bound_exp_two` | ∃ c > 0, x₀ such that x ≥ x₀ ⟹ #{1 ≤ n ≤ x : no p ≤ z(x) divides n(2n + 1)} ≥ c·x(log log x)²/(log x)², with z(x) = ⌊exp(log x/(320 log log x))⌋ |
| Cor. 16 | `sg_brun_omega_unbounded_exp_two` | ∀ B ∃ n ≥ B with Ω(n(2n + 1)) ≤ 3840 log log n |
| Thm 17 | `chenWeight2_pos_length_le_two` | as stated in the paper |
| Thm 18 | `chenExceptions_card_le` | #exceptions ≤ (2x + 1)/(z − 1) for z ≥ 2 |
| Thm 19 | `chen_exception_dominance_witnessed` | ∃ z → ∞ such that ∀ c > 0, eventually (2x + 1)/(z(x) − 1) < c·x/log²x |
| Thm 20 | `large_sieve_inequality_uniform` | Farey-point exponential sums ≤ (πN + Q²)Σ\|a_n\|² |
| Thm 21 | `characterLargeSieve_holds` | Σ_q (q/φ(q)) Σ over primitive χ of \|Σ a_n χ(n)\|² ≤ (πN + Q²)Σ\|a_n\|² |
| Thm 22 | `coprimeVarianceLargeSieve_holds` | Σ_q q Σ_{(a,q)=1} \|Z(q, a) − (1/φ(q))Σ_{(n,q)=1} a_n\|² ≤ Q(Q + N)Σ\|a_n\|² |
| Conditional | `exists_prime_almostPrime_two_mul_add_one_of_chenInput` | `ChenWeightedSieveInput` ⟹ infinitely many p with 2p + 1 a P₂. The hypothesis is explicit |

All five sampled endpoints use only the three standard axioms: 46, Brun, and the large sieve in its additive, character and coprime forms.

All 110 Lean names cited in paper §10 exist at `brief-60`.

## Dependency closures (reviewer's proof-term walk)

| Endpoint | Project declarations | Conditional, obligation, interface, Blueprint or non-SG files |
|---|---|---|
| `piSG_le_46_of_two_le` | 895 (the paper says 898; a counting-method difference) | none |
| `piSG_le_28_of_two_pow99_le` | 510 | none |
| `sg_brun_lower_bound_exp_two` | 256 | none |

## Small issues found

1. Paper §10 still says "tag brief-57". Briefs 58–60 added no numbered results, but the tag should be updated at the next paper edit.
2. Notebook bridge notes 4.5l–4.5o are dated 2026-12-23, a day in the future.
3. No expectations or scoring files exist for Briefs 38–60, in the claude.ai project or in `review/independent_scoring/`. This recheck is the first independent rebuild of that range on record.

## Verdict

Briefs 38–60 are clean. The build is green from a fresh clone, no statement was changed or weakened, the axioms are standard throughout, and every headline result in the paper matches its Lean statement. The unconditional results do not depend on any conditional or obligation file. The conditional Chen chain states its hypothesis explicitly.
