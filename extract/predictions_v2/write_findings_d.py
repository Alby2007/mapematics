"""Write the Part D outcomes section of findings-8.md (replaces the placeholder)."""

CONTENT = '''## Part D — outcomes

### D1 retrodiction (exact? alone, all 102 candidates)

| tier / generator | n | known | circular | not known | retro rate |
|---|---|---|---|---|---|
| tier 1 (cross-author) | 51 | 31 | 2 | 18 | **0.61** |
| tier 2 (agent-proposed) | 36 | 11 | 1 | 24 | **0.31** |
| structural/unification | 15 | 6 | 0 | 9 | 0.40 |
| transfer | 87 | 42 | 3 | 42 | 0.48 |
| structural | 10 | 5 | 0 | 5 | 0.50 |
| unification | 5 | 1 | 0 | 4 | 0.20 |
| **all** | 102 | 48 | 3 | 51 | **0.47** |

The exact? hits are not shallow: translations land on the declarations the
dictionary predicts — `RingHom.map_mul/one/neg/pow`, `RingHom.comp_assoc`,
`RingHom.mem_ker`, `Ideal.Quotient.mk_surjective`, `Ideal.mk_ker`,
`Subring.subset_closure`, `instIsCyclicUnitsOfFinite` (twice, including
t-fld-3 whose content is Wedderburn-backed at division-ring generality),
`IsGalois.card_aut_eq_finrank`, `Module.Finite.trans`,
`ZMod.instIsAddCyclic`. The dictionary's translation maps do land on real
maths, tier 1 dramatically more than tier 2 — the honest inversion of the
expected bias warning (tier 2 was supposed to retrodict *well* because the
agent knows the answers; instead the cross-author-evidenced pairs are the
strong ones, presumably because evidence and truth correlate).

The 3 circulars (t-grp-1, t-grp-2, t-vsm-2) are layered-defense catches the
pre-freeze gate missed: their translations reproduce the source content
verbatim because the source lemmas already live at structure-general level
(`pow_add`, `mul_assoc`, `Submodule.smul_mem` apply to rings as-is). They
are counted as circular, not known, per the brief.

### D2 final outcomes (top + baseline after agent/disproof phases)

Across **all 102 candidates** (D1 outcome unless the candidate was in the
top/baseline D2 phase):

| final outcome | count | notes |
|---|---|---|
| known_in_mathlib | 67 | 48 exact? + 19 agent exact-miss (repackaged single declarations) |
| not_known | 14 | all in neither-list (D2 covers top/baseline only, per the brief) |
| proved_not_in_mathlib | 6 | see the full list below |
| disproved | 4 | see the disproof section |
| open | 6 | all with documented analysis |
| circular | 3 | t-grp-1, t-grp-2, t-vsm-2 |
| proved_by_automation | 2 | aesop: t-sub-4, t-uni-5 |

exact? alone found 48; the agent phase showed 19 more are repackagings of
single mathlib declarations (existential witnesses, Nonempty/iff wrappers,
subtype massaging). The true "the maths exists" rate across all candidates
is therefore 67/102 = 0.66, with exact? capturing 72% of what exists.

#### Top vs baseline (does ranking help?)

| list | known | prov.-not-in | disproved | automation | open | circular | not known |
|---|---|---|---|---|---|---|---|
| top (55) | 41 (0.75) | 5 | 3 | 0 | 4 | 1 | 1 |
| baseline (20) | 14 (0.70) | 1 | 0 | 2 | 2 | 1 | 0 |

Ranking does **not** separate known-in-mathlib rates (0.75 vs 0.70, noise
apart). This is itself informative: the frozen ranking formula scored
structural plausibility (evidence, arity, tower-law-faithfulness), and what
the translation lands on is mostly determined by the dictionary pair, not
the source-theorem choice. The top list did concentrate the *interesting*
outcomes: all 4 disproofs and 5 of 6 compositions are in it.

### The six proved_not_in_mathlib candidates, in full

1. **t-fin-3** — *the cardinality of a finite domain is a prime power.*
   Proof (`lean/predictions_v2/agent/t-fin-3.lean`): compose
   `Finite.isField_of_domain` (finite domains are fields — the Wedderburn
   path is not needed here since commutativity is given) with
   `FiniteField.card'`, then reshape PNat/card coercions. A genuine
   two-ingredient composition. D3 nearest: p-group cardinality lemmas
   (`IsPGroup.nontrivial_iff_card`, similarity 0.22) — no close neighbor;
   the combined statement does not appear in the extraction scope. **This
   is the brief's strongest novelty candidate**: mathematically trivial for
   a human algebraist, but not present in mathlib as stated.
2. **t-fiso-3** — *a ring hom with trivial kernel that is surjective is a
   ring isomorphism.* Proof composes `RingHom.injective_iff_ker_eq_bot`
   with `RingEquiv.ofBijective`. D3 nearest: the
   `RingHom.quotientKerEquivOfSurjective` family — overlapping
   first-isomorphism machinery. Novelty low: a two-line recombination,
   though not a named declaration.
3. **t-fld-4** — *a nonzero constant polynomial over a division ring is a
   unit.* D3 nearest: `Polynomial.degree_pos_of_ne_zero_of_nonunit`
   (similarity 0.23) — **the contrapositive of the same content**; exact?
   missed the logical reformulation entirely. Near-duplicate in the strong
   sense; reported for independent review as such.
4. **t-iso-4** — *ring isomorphisms preserve 1 and map units to units with
   inverse transport.* Trivial-but-unnamed recombination of `map_one` and
   units coercion facts. D3 nearest: `IsUnit` arithmetic — no proximity.
5. **s-normal-quotient-ring** — *an ideal is an additive subgroup.*
   Near-vacuous structural fact (proof constructs the subgroup directly).
   Included for completeness; triviality flagged.
6. **u-linearindependent-alghom** — *linear independence of linear maps is
   preserved under the forgetful coercion to plain functions.* The
   unification generator's one non-vacuous success: the proof observes the
   coercion is itself an injective linear map and applies
   `LinearIndependent.map'`. D3 nearest: linearIndependent manipulation
   lemmas at similarity at most 0.17 — no close neighbor. Small but genuine.

### The four disproofs, grouped by the analogy they break

1. **t-fin-1** — finitefield-vs-finitering, cyclicity of units.
   *Claimed: units of a finite ring form a cyclic group.* False:
   `(ZMod 8)ˣ` is the Klein four group — every unit squares to 1
   (decide-verified) but the group has cardinality 4, so no element has
   order 4 (`lean/predictions_v2/agent/t-fin-1_disproof.lean`, no sorry).
   D4 faithfulness: the translation is faithful — generalizing field to
   ring *is* the dictionary pair's content; no hypothesis was lost in
   transit. The disproof is a genuine analogy break: **the cyclicity of
   units is exactly where finite fields stop behaving like finite rings.**
2. **s-kernel-iso** — structural generator (no dictionary pair).
   *Claimed: for surjective f, ker f is bottom iff some ring iso exists.*
   The backward direction is false: iso existence says nothing about the
   given hom. Machine-checked counterexample: the shift endomorphism of
   `ℕ → ZMod 2` is surjective with nontrivial kernel (the delta function
   at 0), yet the ring is trivially self-isomorphic
   (`s-kernel-iso_disproof.lean`).
3. **u-closure-induction** — unification generator.
   *Claimed: a two-variable closure induction principle with hypotheses
   only on the generating set.* False as stated: in the multiplicative
   monoid of ZMod 2 with s = {0}, the motive `x = 0 → y = 0` satisfies all
   four hypotheses but fails at (0, 1) (`u-closure_disproof.lean`).
   The unification guess was structurally too weak — induction must close
   over both arguments, not one.
4. **u-semiconj** — unification generator.
   *Claimed: semiconjugation is preserved under simultaneous right
   multiplication and subtraction.* False: counterexample in M2(ZMod 2)
   found by exhaustive enumeration (a = x = e22, y the lower-ones matrix,
   z = e12); subtraction does not preserve semiconjugation, every step
   decide-verified (`u-semiconj_disproof.lean`).

### The dimension cluster and the six open candidates

- **t-dim-1** — *finrank of a ring over itself is 1* (arbitrary rings).
  **False in general**: rings failing invariant basis number exist (the
  endomorphism ring of an infinite-dimensional space has R isomorphic to
  R squared as a self-module), and for them the finrank is not 1. The
  translation of the division-ring fact to arbitrary rings crosses the IBN
  boundary — but formalizing an IBN-failing ring in Lean is far beyond the
  budget. Reported open with this analysis rather than disproved.
- **t-dim-2** — *the tower law for finite free algebras over commutative
  rings.* The nontrivial case is literally `Module.finrank_mul_finrank`,
  but the instance it needs (`StrongRankCondition` for commutative rings)
  **does not exist in the pinned mathlib** — the only synthesis path is
  via Noetherian; even `ZMod 5` does not synthesize it. The degenerate
  subsingleton-ring case additionally lacks trivial-module API. Open: the
  mathematics is standard, the library boundary is the finding.
- **t-dim-4** — *rank-nullity for free modules over commutative rings.*
  The splitting proof needs projectivity machinery assembly beyond budget.
- **t-dim-5** — *span of a nonzero singleton in a free module over a domain
  has rank 1.* True via torsion-freeness; the torsion API surface defeated
  the time budget.
- **t-gal-2** — *algebra automorphism count bounded by rank.* Mathematically
  uncertain even before formalization (the disjunctive form with Nat.card
  degeneracies makes counterexamples delicate). Open.
- **u-finrank-ext** — *equal-rank nested free subalgebras are equal.*
  True for fields by dimension counting; the commutative-ring version
  depends on the missing rank-condition instances. Open.

(t-dim-3 of the same cluster was proved — an exact-miss on
`Module.Basis.indexEquiv`.)

## Notes

- Blind checks skipped again: no `ANTHROPIC_API_KEY` present.
- No force-push at any point; freeze commits appear on GitHub in original
  order with original hashes.
'''


def main():
    text = open('docs/findings-8.md', encoding='utf-8').read()
    start = text.find('## Part D — outcomes')
    end = text.find('## Notes')
    assert start > 0 and end > start, (start, end)
    new = text[:start] + CONTENT
    open('docs/findings-8.md', 'w', encoding='utf-8', newline='\n').write(new)
    print('written, lines:', len(new.splitlines()))


if __name__ == '__main__':
    main()
