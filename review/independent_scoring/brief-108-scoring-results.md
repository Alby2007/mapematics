# Brief 108: independent scoring results

Scored 2026-12-26 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `401f272`.

## Verdict

**Full marks.** The H-conditional lower bound for S₁ at any level below θ is machine-checked: `chenMainGenWF_lower`, with the instance `chenMain311WF_lower` at α = 3/11, H at 29/50 and θ′ = 577/1000. Along the way:
- the small primes are removed with the project's own `smallSeq` identities;
- the dimension hypothesis is placed on P_large (`hdim_large_inst`);
- the lengths are fitted inside H's;
- the remainders are bounded by H.

H appears **only as a premise**, in the statements and in the baseline closures. It stays open, and `WellFactorableHyp.lean` is untouched. 877 lines, well under the estimate.

## Checks

| Check | Result |
|---|---|
| History linear from `ec27aaf`, no merges, 7 commits | yes |
| T0 (`a0472c3`): spec and Brief 107 scoring, byte-identical | yes (2 files) |
| Paper changed | no |
| Lean files | additions only (`IwaniecInstance.lean`, `ChenMainTermsWF.lean`, the audit file) plus the registries |
| Obligation baseline | additions only. The two endpoints have `premises=[PsiQ2.wellFactorableLevel_obligation]` and `HEADLINE_CLOSURE … assumed=[wellFactorableLevel_obligation]`. `HYP wellFactorableLevel_obligation … status=open` is unchanged. |
| `lake build` | OK, 18809 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken references; records at brief 108, 0 disagreements; 41 endpoints; fidelity up to date |
| **`#print axioms`** (mine): `chenMainGenWF_lower`, `chenMain311WF_lower` | `[propext, Classical.choice, Quot.sound]`. H is a hypothesis, not an axiom. |
| Freeze commit | freeze files only; message describes them |

## Statements, by `#check`

- **`chenMainGenWF_lower`:** for any θ, from `wellFactorableLevel_obligation θ`, for θ′ < θ, 0 < α ≤ 1 and 2 ≤ θ′/α ≤ 6, and every η > 0: eventually X₁·V₁(x^α)·(2e^γ·sieveSmallF0(θ′/α) − η) ≤ S1Gen α x. This is `chenMainGen_lower`'s shape with 499/1000 replaced by θ′, as required. The extra hypothesis α ≤ 1 is harmless.
- **`chenMain311WF_lower`:** from H at 29/50, the same with α = 3/11 and θ′/α = 6347/3000.
- **The order of constants** (notes §63.0): ε_H, then μ from H, then ε and e10, then ε₁, then w, then the exponents, then x. H's μ is taken before the sieve's split is chosen, which is the right order.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| hdim on P_large, ε₁ ≈ C/log w | ~85% | yes (6C/log w via `hdim_of_axiom2`) |
| Presift and the remainder identity | ~80% | yes |
| `IwaniecCoeff` takes the small-prime factor without a correction | ~65% | yes |
| Length arithmetic | ~80% | yes (`exists_split_exponents`, `eventually_lengths`) |
| Remainders o(main term) | ~80% | yes (A = 2) |
| `chenMainGenWF_lower` | ~55% | yes |
| The 3/11 instance | ~50% | yes |
| Scope guard | ~30% | no |
| Stall | ~20% | no |
| Lines 1,200–3,500 | | 877 (under) |

## A correction to my own suggestion, for Brief 110

I suggested θ′ = 577/1000. That was a poor choice. Brief 104's table shows that at the lower-sieve level 577/1000:
- the grid margin at 3/11 reaches the full 1/200 budget only at resolution **1/800** (≥ 0.00512);
- at 1/400 it is about 0.0039, below budget.

Since H is at 29/50, any θ′ < 0.58 is available. **Brief 110 should instantiate `chenMainGenWF_lower` at θ′ = 579/1000** (or the largest convenient rational below 29/50 the numerics like). That keeps the 1/400 grid with the full budget: interpolating Brief 104's 0.00537 at 0.578 and 0.0083 at 0.58 gives about 0.0068. Re-instantiating is one line, since the theorem is general. `chenMain311WF_lower` at 577/1000 stays as it is.

## Paper

No change.
