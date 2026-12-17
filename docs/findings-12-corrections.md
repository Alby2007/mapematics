# Brief 12 corrections (written in Brief 13, Part A1)

This note corrects `docs/findings-12.md` without modifying it, per the ground
rules. Source: `review/independent_scoring/brief-12-scoring-results.md`, whose
analysis is correct in every particular checked.

## 1. The pre-registered direction was wrong — the result was misread

Briefs 9, 10 and 11 all tested whether the map **helps** — one-sided with
alternative = guided resolution HIGHER. The frozen Brief-12 analysis plan
instead wrote "alternative = guided LOWER", justified by a misreading of the
Brief-11 pre-registration. The consequence: findings-12 reported "null in the
pre-registered direction (p = 0.998), with a reverse-direction association"
when the correct statement is **the observed difference IS in the hypothesised
map-helps direction, one-sided p = 0.0249** (6/48 guided vs 1/63 unguided;
two-sided p = 0.041 as reported). The frozen-direction number stands as frozen;
this note supplies the intended direction alongside, as the reviewer requires.
Read item 2 before celebrating any of this.

## 2. The guided excess is contamination — corrected table: no evidence

Every one of the six guided resolutions is contaminated:

- the four guided Tier 2 hits (`isDomain_iff_prime`, `isOfFinOrder_of_finite`,
  `orderOf_dvd_natCard` x2) are **the calibration items themselves or their
  siblings** — items Tier 2 was iterated on for 14 rounds during calibration.
  They are labelled guided precisely because they are past map-guided
  refutations. Tuning on the test set builds the advantage into the measurement.
- the two guided Tier 1 hits (`isSplittingField_of_card_eq`,
  `orderOf_frobeniusAlgEquivOfAlgebraic`) are finite-field-to-divisionring
  cases — **equivalent_by_wedderburn** (every finite division ring is a field;
  the weakening is mathematically empty), not already_general. Relabelled here.

Excluding all six: **guided 0/42 vs unguided 1/63** (the unguided hit,
`Polynomial.degree_pos_of_irreducible`, is a genuine already_general).
One-sided Fisher in the map-helps direction: p = 1.0. **Conclusion: no
evidence of a map effect — now consistent across Briefs 9, 10, 11 and 12.**
The findings-12 speculation about a "selection mechanism" was pointing the
right way but missed the specific one: tuning on the test set.

## 3. The census pool lineage

The census pool is the Brief 10/11 lineage — the 244 pre-freeze candidates
carry `v2-` IDs from that extraction, gated down to 116 — **not** a
regeneration from the inventory as the brief envisioned ("hundreds to a couple
of thousand"). findings-12's census claims are scoped accordingly: the census
measures the 116-candidate descendant pool, of which Tier 2 can even express 35.

## 4. Convention dependence of the orderOf hits

The `orderOf_dvd_natCard` Tier 2 hits use probe x = 0, exploiting the
`orderOf 0 = 0` convention (0 ∤ natCard for inhabited types). This is the
convention-dependent form already flagged in Brief 10; those hits are
**tagged convention-dependent** here. They are valid Lean but witness a
definitional convention rather than a mathematical failure of the weakening
in spirit. (The `isOfFinOrder` hits do not share this dependence: 0 genuinely
has no finite positive order in a nontrivial monoid-with-zero.)

## 5. What stands uncorrected

Tier 2's engineering, the maxErrors trap discovery, the arity repair, the
elaboration gate, the verification protocol, and the honest reporting of the
null in the frozen direction are unaffected by these corrections. The census
outcome counts within Tier 2's 35-candidate reach are accurate as measurements;
it is their interpretation that this note corrects.
