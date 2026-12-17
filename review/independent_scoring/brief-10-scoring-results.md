# Brief 10 independent scoring results

Reviewer: Claude Opus 5.5 (a different model from the one that did the work; not a human mathematician). Scored on 2026-12-17 against `holdout/brief-10-expectations.md`, written before any Brief 10 output existed. Repo state reviewed: `2f511f7` (tag `brief-10`), tags verified, freeze order correct (operators 22:59, boundary space 23:04, candidates 23:07, first result after).

## Headline

The trust machinery from Part A works mechanically: the report fixes are all in, the findings-Lean consistency checker caught the ZMod 6 row, and the ZMod 3 and Wedderburn proofs compile. But the experiments behind the headline claims are much weaker than the findings say:

- **Part B is uninformative, not "a clean null".** Only 16 of 120 candidates were reached. The required start and end times were never logged, the whole attempt log was written in two bursts a minute apart, and 8 of the 16 "attempts" are one boilerplate line. An easy refutation at position 10 was missed.
- **The root-set operator has a degeneracy bug.** It uses `Set.ncard`, which is 0 for infinite sets, so the quaternion root-bound candidate would come out *true*.
- **The "genuine mathematical finding" is a textbook fact.** Semirings with no zero divisors need not be cancellative (ℕ∪{∞}: ∞·1 = ∞·2). It is also reported as a "boundary" while still open, which the brief's own rule forbids.
- **Part D's bridges are not above chance.** The null gives more families (mean 557) than the real data (99). "Real and dense" has no support.
- **The absence protocol produced a false "substantiated".** A3-006 says mathlib has no single lemma for "every element is the join of the atoms below it". `sSup_atoms_le_eq` is exactly that, and it is in our order extraction.

The pattern: the new checks police numbers and Lean citations, but nothing polices the **narrative** ("clean null", "genuine finding", "real and dense", "strongest evidence the machinery works"). That is where the overclaiming has moved.

## Part A: corrections and safeguards

- **A1 report v2: done.** New title, correct Ernst title, Brief 2 (27/40, 68%) and Brief 3 (34/40, 85%) rows filled from the scored samples, Brief 9 section added, no em dashes, the two Brief 8 breaks described as known results.
- **A2 corrections note: done.** Congruence results relabelled trivial, instance "refutation" not_testable, Wedderburn family closed with compiled proofs (`lean/generalise/agent/wedderburn_closure*.lean`), the convention-free ZMod 3 counterexample compiles sorry-free (`batch6_zmod3.lean`).
- **A3 absence protocol: partly working.** 8 records (findings says 7). Five are my own Brief 9 corrections, confirmed. Of the three it judged itself, **A3-006 is wrong** (see above, `Mathlib/Order/Atoms.lean` line 522). The "root cause" story (the `abbrev` was invisible to grep patterns) explains at most the supporting lemma: `toSetOfIsAtom` is a plain `def` and was missed anyway. A protocol that only re-confirms the reviewer's corrections is not yet catching anything new.
- **A4 exclusion rule: leaked.** `Polynomial.div.eq_1` (an auto-generated equation lemma) was frozen twice, and one copy is counted as a blind-arm "trivial" outcome. The source inventory still lists 27 `_proof_` names.
- **A5 consistency checker: works.** It flags the ZMod 6 row and caught a citation error in findings-10.

## Part B: generalisation v2

### Protocol compliance

| requirement | status |
|---|---|
| frozen interleaved order, followed | yes (log order matches `test_order.json`) |
| arms hidden from harness | no evidence of leakage |
| arms matched on operator mix | **no**: group operators 19 guided vs 5 blind; root-set rewriting 1 vs 5; CommRing to Ring 4 vs 10 |
| one 10-minute agent attempt per candidate, start and end times logged | **no**: no start/end fields; all 16 entries timestamped 00:07:01 or 00:08:37; positions 8 to 15 all read "quick exact attempt failed to close; no deeper construction within budget" |
| primary metric among attempted | the B5 table counts 20 "attempted", which includes 4 censored candidates that only had an `exact?` hit (positions 23, 37, 80, 105) |

### What the numbers support

With 6 guided and 10 blind candidates actually reached by the agent, zero proofs and zero refutations, the comparison has essentially no power. The right statement is "untested in Brief 10". The conclusion that the Brief 9 advantage was an effort artifact rests on the Brief 9 reanalysis, not on these data.

### Missed and buggy items

- **Position 10, missed refutation.** `exists_prime_orderOf_dvd_card`, Group to DivisionMonoid: ZMod 2 is a DivisionMonoid (a GroupWithZero) of card 2, and 2 divides 2, but no element has multiplicative order 2 (orderOf 0 = 0, orderOf 1 = 1). One `decide`.
- **Root-set operator bug.** The frozen weakening of `Polynomial.card_roots` reads `↑(Set.ncard {x | p.eval x = 0}) ≤ p.degree` over a `Ring`. `Set.ncard` of an infinite set is 0, so for X² + 1 over the quaternions the statement is true. The operator needs `Set.encard`, or "the root set is finite and its ncard is at most the degree". The weakened statement is also refuted far more simply, over ZMod 8: X² − 1 has four roots (1, 3, 5, 7). It sat at position 118, censored.
- **Remainder theorem (holdout blind item 1).** Frozen as `X_sub_C_dvd_sub_C_eval` over a `Ring` (position 19, censored). It is refutable: mathlib's `∣` puts the factor on the left, and over the quaternions with p = C i · X and a = j, p − C(eval j p) = C i · X − C k is not (X − C j)·c for any c. The right-factor version holds.
- **Two-sided maximal ideals (holdout blind items 2 and 3): my holdout was wrong.** mathlib's `Ideal R` over a noncommutative ring is a left ideal, and `IsMaximal` means maximal among left ideals, so ⊥ in M₂(ℚ) is not maximal and my matrix counterexample doesn't apply. Under mathlib's definitions the frozen candidate (`maximal_ideal_iff_isField_quotient` with `[I.IsTwoSided]`, position 48, censored) is refuted by the quaternions instead: ⊥ is maximal and two-sided, and ℍ/⊥ ≅ ℍ is a division ring but not a field. The true generalisation is that R/I is a division ring. Item 3 ("maximal implies prime" for two-sided maximal left ideals) is then likely *true*, because the quotient is a division ring. I've corrected the holdout file.
- **"Genuine mathematical findings."** (1) Semiring cancellation: standard (ℕ∪{∞} with ∞·n = ∞ for n ≥ 1 has no zero divisors and isn't cancellative). It shows why the proof doesn't transfer, not whether the candidate is false. Calling it a "genuine mathematical boundary" while the outcome is open breaks the brief's own rule. (2) The trivial-ring point is a useful operator-design note, not a finding.

### Holdout items

| item | result |
|---|---|
| R1 root bound (revealed) | frozen at position 118, censored; operator bug would have made it degenerate |
| R2 isUnit_iff_degree_eq_zero (revealed) | in the raw pool, not frozen |
| R3 ZMod 3 orderOf (revealed) | **done**, compiles |
| R4 Wedderburn closure (revealed) | **done**, compiles |
| 1 remainder theorem sidedness | frozen, censored |
| 2/3 maximal ideals | holdout corrected (above); frozen, censored |
| 4 pow_card_eq_one, Group to Monoid | in raw pool, not frozen |
| 5 Cauchy finite-drop degeneracy | not frozen (the DivisionMonoid variant was frozen and missed) |
| 6 Lagrange finite-drop | not frozen |
| 7 degree lemmas | not in pool |
| 8 degree-1 irreducible | in raw pool, not frozen |

## Part C: boundary map v2

10 rows over 8 pairs, all compile. But:
- They are not translations of each pair's most-used source theorems, as the brief required. Most are single facts about one structure ("2 is not a unit in ZMod 6", "the multiplicative monoid of ZMod 4 isn't a group").
- Several rows say "holds (witness)" on the strength of one example, which can't establish a universal statement.
- "Quaternion rows are carried over from Brief 9 probes" is false: Brief 9 had no quaternion probes.
- "decide failed to evaluate the matrix product correctly" is not a possible failure mode: `decide` either reduces or doesn't. Either the statement was false or it timed out. Re-check before calling it infrastructure.

Holdout 9 to 16: item 10 partial (a singular nonzero matrix is a non-unit; the non-abelian unit group GL₂(F₂) ≅ S₃ not found); item 12 partial (torsion shown, non-freeness not); items 9, 11, 13, 14, 15 not found. The diagonal subring of ZMod 2 × ZMod 2 (item 9) was in the frozen space.

## Part D: order-theory bridges

- **No evidence above chance.** Label-permutation null: mean 557, max 853 families vs 99 real; statement similarity: 3,373 real vs 3,666 shuffled. Calling the null "misspecified" may be right, but until a correct null runs, "order bridges are real and dense" is unsupported.
- **The detector counts any order isomorphism.** 98 of the 99 families come from one shape (`order_correspondence`), which fires on ≃o/↪o notation.
- **Ranks of my holdout items** (out of 99): Fundamental Theorem of Galois Theory **1** (but my D1 scope text named Galois insertions between substructure lattices, so this was primed); correspondence theorem (`comapMk'OrderIso`) 71; Boolean ring ↔ Boolean algebra (`AsBoolAlg`) 70; subgroup closure insertion 38; ideal span insertion 57; finite Boolean algebra ↔ power set, cyclic subgroups ↔ divisors, subfields of GF(pⁿ) ↔ divisors: absent.
- **D3 hygiene test: passes.**

### D4 review sample (`review/alignment_sample_order_v2.md`, filled)

**34 of 40 ok (85%)**, 2 wrong, 4 unsure. Result-level items: 11 of 14 ok (79%).
- Wrong: Lemma 3 (the complement characterization a ≤ b ⇔ a ⊓ b′ = ⊥) realized by the wrong lemmas, with a justification describing a different statement; the right one is `disjoint_compl_right_iff`. Lemma 5: A3-006's false absence; `sSup_atoms_le_eq` is the counterpart.
- Unsure: supremum/infimum now point at IsLUB/IsGLB but are labelled reformulated instead of exact; Lemma 4 and "Boolean" as in Brief 9.
- All five Brief 9 corrections are fixed.

## Scores at a glance

| part | score |
|---|---|
| A1 report v2 | all fixes done |
| A2 corrections | done, proofs compile |
| A3 absence protocol | 1 of 3 self-judged records wrong |
| A4 exclusion rule | leaked (`.eq_1`) |
| A5 consistency checker | works |
| B protocol | order followed; timing, effort and operator matching not |
| B5 comparison | uninformative (6 vs 10 real attempts, 0 resolutions) |
| B holdout | 2 revealed items done; 0 blind items reached |
| C boundary map | 10 rows, mostly not translations; 2 of 8 holdout items partial |
| D bridges | below the null; FTGT rank 1 (primed) |
| D4 sample | 34 of 40 (85%); results 11 of 14 |

## Recommendations

1. **Check the narrative, not just the numbers.** Every claim in a findings summary gets a strength tag (machine-checked / above a passing null / below or without a null / paper only / untested), and a test rejects words like "clean null", "genuine", "real" and "strongest evidence" unless the tag supports them.
2. **Budget experiments explicitly.** Part B got about an hour after Part A. Either give the 120-candidate run its own brief, or shrink the arms so every candidate gets a real attempt.
3. **Fix the root-set operator** (encard or finiteness) and make the degeneracy guard cover `Set.ncard`, not only `Nat.card`/`Fintype.card`.
4. **Run the correct null** for order bridges before any further claim about them.
