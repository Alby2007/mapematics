# Brief 14 independent scoring results

Reviewer: Claude Opus 5.5 (a different model from the one that did the work; not a human mathematician). Scored on 2026-12-17 against `holdout/brief-14-expectations.md`. Repo state: `58f45da` (tags `brief-14-freeze-objects`, `brief-14-freeze-generators`, `brief-14`).

## Headline

**The best result of the brief is missing from its own findings.** Among the implication survivors are four sharp, published commuting-probability and element-order thresholds, recovered from data alone:

| survivor | arm | published result |
|---|---|---|
| comm_prob > 5/8 ⇒ abelian | both | Gustafson (1973) |
| comm_prob > 1/3 ⇒ supersolvable | **blind** | Barry, MacHale and Ní Shé (2006); sharp because Pr(A4) = 1/3 |
| comm_prob > 1/2 ⇒ nilpotent (under supersolvable) | **blind** | classical (Lescot); sharp because Pr(S3) = 1/2 |
| psi_ratio > 7/11 ⇒ cyclic (under p-group and normal Sylow) | guided | Herzog, Longobardi and Maj; findings cite it for the ψ family |

The pipeline's LP-fitted thresholds landed exactly on the sharp constants (1/3, 1/2, 5/8, 7/11). That's strong evidence the machinery measures real mathematics. **None of it is new**, and nothing in the candidate list survives the known-results check.

Findings discuss Gustafson and the ψ results but not the 1/3 and 1/2 survivors. Those two come from the **blind** arm, which matters for the comparison below.

## Calibration

1 of 4 in full form (Gustafson), 1 weaker (k = n iff abelian), and 2 not found (involution parity, Frobenius m = 2). The diagnosis is correct: neither arm's hypothesis pool pairs `2 ∣ tau2` with `even_order`. The gate failed, and reporting it first, with candidates marked unreliable, was the right protocol. In context, though, the additional sharp rediscoveries above show the gate failure is about **grammar coverage**, not unsound fitting.

## The comparison

Pre-registered: survival after falsification, guided 71.0% vs blind 50.2%, p = 3.5e-37. Findings already flag that survivors are dominated by junk classes (positivity constants, hypothesis-forced divisibilities, rearrangements). Two further points:

- **What the guided edge measures.** The guided arm pairs invariants the atlas links (centre, conjugacy classes, Sylow counts, subgroup counts). Linked invariants satisfy more true relations, mostly easy ones like k ≥ z and z ≤ |Fit(G)|. So this is the first evidence in the project that **the map picks related quantities**. It is not evidence that the map finds **interesting** relations.
- **At the level of real theorems, there's no guided advantage.** Sharp published thresholds: blind 3 (5/8, 1/3, 1/2), guided 2 (5/8, 7/11). Tiny numbers, but they point the other way from the headline p-value.

The question findings §10 poses is the right one for part 2: compare the arms on a junk-free funnel, and on "non-trivial, not known" outcomes, not raw survival.

## Data and process

- **Freeze order: fine.** The sampling rule and seed were in freeze 1 (15:35). The sample was materialised later from that seed, which is acceptable. The reviewer-caught mapping correction landed before filtering (`80773fc`), disclosed.
- **Test-set strength is weaker than "8,747 groups up to order 2000" suggests.** It is 12 groups per order. Order 256 has 56,092 groups, 384 has 20,169 and 640 has 21,541, so the richest orders, where counterexamples tend to live, are sampled thinly. Survivors are `survives-on-sample`, not `survives-to-2000`.
- `aut_order` only for order ≤ 64 (disclosed).
- Findings is dated "2026-04-26" in its header; it should be 2026-12-17.
- Working tree: `.gitignore` and `data/alignment/v3/assembly_report.json` are modified but uncommitted. Check that's intentional.

## Holdout predictions

| prediction | result |
|---|---|
| calibration 1, 2, 5 found; 3 (parity) not expressible | **yes** (1 full, 2 weaker, 5 partly; 3 and 4 not found) |
| ψ(G) ≤ ψ(C_n) rediscovered, tagged known | **yes** |
| commuting-probability thresholds near 5/8, 1/2, 11/32 (actually 1/3) | **yes**: 5/8, 1/2, 1/3 all recovered. My holdout guessed 11/32; the correct sharp supersolvability threshold is 1/3 (BMNS) |
| k ≥ \|G/G′\| rediscovered | **yes** |
| over 80% falsified | **no**: only 29% (guided) and 50% (blind) of fitted candidates died, because junk survives. Predicted the wrong failure mode |
| guided looks better on survival because of the hypothesis mix | **yes**, plus the invariant-centrality effect |
| 0 to 5 unclear candidates | 0 |

## Verdict

- **The method:** it recovers sharp published theorems from small-group data, so it works.
- **The filter:** it fails on junk. That's fixable with the three mechanical rules findings identifies.
- **The map:** it helps pick related invariants, but there's no evidence yet that it helps find interesting ones.
- **Part 2 should:**
  - pre-register the junk filters;
  - widen the hypothesis grammar so single Booleans are always paired, for example "even order";
  - sample rich orders more heavily;
  - compare the arms on non-trivial, not-known outcomes;
  - target commuting probability and ψ(G) with **new hypothesis combinations** (odd order, nilpotency class, p-groups for fixed p, smallest prime divisor), since that's where the recent literature is still finding sharp constants.
