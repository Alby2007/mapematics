# Brief 28: independent scoring results

Scored 2026-12-19 against `holdout/brief-28-expectations.md`.
Tag `brief-28` = `ba10da94de57cb03c5f28796e8bd10698dee253e` (= master). `brief-27` = `ea464f9`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-27.
- Lean diff: 16 files, +47056, **0 deletions**.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (7836 jobs). `check.sh` passes, with seven fingerprint baselines.
- Forbidden-token grep outside Blueprint: nothing.
- `#check` printed by me for every principal endpoint. `#print axioms` on `generalQ_sharp_of_le_10000`, `generalQ_sharp_of_IC` and `psiRatio_le_of_nonnormal_cyclic_sylow`: standard three only.
- Paper at the tag is the reviewer's version (T0), with the frontiers.md caveat added as asked.

## Endpoints as built (statements read)

- `psiRatio_le_of_nonnormal_cyclic_sylow`: odd order, prime divisors in [q, r], r ∣ |G|, P cyclic, normalizer ≤ centralizer, n_r ≠ 1 ⟹ ψ′ ≤ R(r, a)·(1 + (n_r/(2r + 1))(q + 1)²/q⁴) + (q + 1)²/q⁴. **General n_r, with no factor n_r on the main term.** This is the refined form that the IC theorem needs; failure mode 1 is avoided.
- `psiRatio_le_tau`: adds n_r < qr and q + 2 ≤ r ⟹ ψ′ ≤ τ(q).
- `step1_index_lt_q_mul_r`: q ≥ 3, index < qr ⟹ index = r, or P normal cyclic, or P cyclic with 2r + 1 ≤ n_r < qr and N ≤ C. As specified.
- `generalQ_sharp_of_tau`: q prime, q ≥ 5, IsConfigMax q c, τ(q) < c ⟹ bound and IsGeneralQExtremal. **No SGCondition anywhere.**
- `tau_lt_familyA_of_index`: k ≥ 1, 2kq + 1 prime, 2k + 2 ≤ q ⟹ τ(q) < A(q, 2kq + 1). `IC q := 2·primeIndex q + 2 ≤ q`; with primeIndex minimal, this is exactly "least prime ≡ 1 (mod 2q) ≤ (q − 1)²".
- `generalQ_sharp_of_IC` and `generalQ_sharp_of_le_10000` (5 ≤ q ≤ 10⁴, unconditional).
- Tie results: `familyA_ne_familyB_of_between_and_index_lt_cube` (q < ℓ < 2q, p′ = 2jℓ + 1, j < q³ ⟹ no tie), and 3-adic results for q ≡ p ≡ 2 (mod 3).

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 (+ caveat) | done | Done |
| T1 refined lemma | done, medium | Done, correct strength |
| T2 Step 1″ | done | Done |
| T3 v4 framework | done | Done |
| T4 generalQ_sharp_of_tau | done | Done |
| T5 uniform IC certificate | done | Done |
| T5 ic_of_le | 10⁴ likely, 10⁵ ~50% | 10⁴ (10⁵ not attempted) |
| T6 data | IC never fails to 10⁸; max k about 150–250 | **IC never fails** (5,761,453 primes to 10⁸); max k = 142 at q = 73342163 (below my range); tightest at q = 7; min c/τ = 1.33 at q = 7 |
| T7 docs | check wording | Cautious and correct; no GRH or almost-all claims |
| T8 ties | little | More than expected: q³ ∣ p′ − 1 obstruction, j < q³ no-tie, 3-adic class result, plus a 10⁷-bounded exact scan (≈1.04M × 1.11M configurations, 0 ties) |

## Failure modes

1. Refined lemma assuming n_r = 2r + 1 or losing the factor: no.
2. Step 1″ missing the [N : C] < q argument: no (statement includes N ≤ C).
3. IC defined loosely: no.
4. Extra hypotheses on generalQ_sharp_of_tau: no.
5. GRH or almost-all claims; extra-clause redundancy claimed: no.
6. Old edits, paper edits, "new" wording: none.

## Verdict

Everything required is done, and T8 exceeded expectations. The sharp theorem with classification now needs only τ(q) < c(q). That follows from IC (least prime ≡ 1 mod q at most (q − 1)²), with no Sophie Germain dependence. It is unconditional in Lean for 5 ≤ q ≤ 10⁴, and, with the IC scan, for every odd prime q ≤ 10⁸.
