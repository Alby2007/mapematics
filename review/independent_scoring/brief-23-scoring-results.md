# Brief 23: independent scoring results

Scored 2026-12-19 against `holdout/brief-23-expectations.md` (written before Devin started).
Tag `brief-23` = `299df6662d43eed7e79a15ee57fcc3d1413cf720`. Previous tag `brief-22` = `c4ae21a`, unmoved.

## What I checked myself

- Fresh fetch of the public repo, checkout of 299df66, `git merge-base --is-ancestor c4ae21a 299df66`: linear. Nine new commits, no rewrites.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` completed (4738 jobs, exit 0). `check.sh` exit 0, "PsiQ2 integrity checks passed".
- Forbidden-token grep outside Blueprint (sorry, admit, axiom, native_decide, implemented_by, unsafe, set_option, opaque, extern): nothing.
- `#check` and `#print axioms` run by me in a scratch file. Every endpoint depends only on propext, Classical.choice, Quot.sound.
- Paper files untouched after the T0 preparation commit (which committed my own edits).

## Endpoint as built

```
sophieGermain_sharp : ∀ q, Nat.Prime q → Nat.Prime (2q+1) →
  ∀ G [Group G] [Fintype G], ¬2 ∣ |G| → |G|.minFac = q → q² ∣ |G| → ¬IsNilpotent G →
  psiRatio G ≤ sgBound q ∧ (psiRatio G = sgBound q ↔ IsCyclicPrimePowerExtremalAt q (2q+1) G)
```

`sgBound q = qConfigValue q (2q+1) = (1 − u(2q+1,1))·ψ(C_q)/ψ(C_{q²}) + u(2q+1,1)`.
Hand check at q = 5: (100/111)(21/521) + 11/111 = 7831/57831, matching the data maximum.

`sophieGermain_attained` builds the extremal group `C_{2q+1} ⋊ C_{q²}` (generator acting by an
automorphism of order q, kernel of order q) and proves it meets every hypothesis with ψ′ = sgBound q.
`main_sharp_is_sg_q3_instance` recovers the brief-21 q = 3 theorem from the general one.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T1 fingerprint with definition bodies | done | Done. `fingerprint_check.py` records type, value and fields, and still fails on a changed type. |
| T2 GeneralQ fix | done | Done. Diff is only `q ≤ ℓ` → `q < ℓ` plus a docstring. |
| T3 ℓ-lemma in case (iii) | done | Done: `exists_prime_dvd_sub_one_of_primeIndexCase3` (General/PrimeIndexCase3Divisor.lean). |
| T3 v2 bundles and theorems | done | Done: `Q2HypothesesV2`, `parametric_bound_v2`, `cyclicPrimePower_equality_iff_at_v2`. case3 now carries the ℓ-hypothesis. |
| T4 SG3 universal step1 | done, medium | Done, uniform. Proof substitutes q = t + 3 and closes the shifted polynomial (…6818t² + 8697t + 4632) with `positivity`, exactly the reviewer pre-check. No case split. |
| T4 SG5 z-bound and equality | done, longest part | Done (`sg_step4b`, `sg_equality_hypotheses`). |
| T5 sophieGermain_sharp | ~65% | Done. |
| T5 attained and q = 3 consistency | done if T5 done | Done. |

## Failure modes

1. Extra hypotheses on `sophieGermain_sharp`: none. Only q prime and 2q+1 prime. (q = 2 is vacuous since odd order and minFac 2 conflict.) `sophieGermain_attained` adds q ≠ 2 and `NeZero` instances, which are harmless.
2. Finite split or bounded range for SG3: no. `sg_step1` is stated for all r > q and proved uniformly.
3. `sgBound` detached from the extremal group: no. It is defined through `qConfigValue`, and attainment is proved.
4. v1 declarations edited: statements unchanged, and the fingerprint type check passes. Minor note: the *proofs* of `parametric_bound`, `psiRatio_lt_of_primeIndexCase3_param` and the v1 equality lemmas were re-routed through the new v2/core lemmas. This is allowed by the freeze, which covers statements, but strictly the brief asked for v2 to be added alongside. Not penalised.
5. Fingerprint silently dropping the type check: no.
6. GeneralQ change wider than ℓ: no.
7. Paper edited: no.

## Mathematical sanity

`sg_case3` chains: r ≥ 2q+1 (from the ℓ-lemma), hlmF(r) < u(r,1), u antitone, u(2q+1,1) < sgBound q. This is the argument in the holdout pre-check. Step 4b's general z-bound replaces the q = 3 specific proof.

## Verdict

All tasks done, including the stretch. No failure mode triggered. Prediction for T5 (~65%) was beaten.
The result is now: for every Sophie Germain prime q, the sharp bound sgBound q and its full equality
classification, formally verified with no external inputs and no extra axioms.

Wording rule still applies: nothing is called new, novel or a discovery until a group theorist has looked.
