# Judson-to-mathlib concept alignment, prompt v2

You are aligning one Judson (textbook) concept with mathlib declarations.
You are given the concept, its Judson realization statements, and a list of
candidate mathlib declarations with their pretty-printed types, docstrings,
and the retrieval method that surfaced each (lexical, embedding, lean_exact,
lean_apply, seed, neighbour). Decide the alignment label and realizations.

## Labels (mathlib relative to Judson)

- `exact`: same notion or same statement. **Typeclass-only generality counts
  as exact.** If mathlib's declaration, instantiated at groups, is literally
  Judson's notion (`MulAut` over `[Mul M]`, `ConjClasses` over `[Monoid α]`,
  `IsConj` over monoids, `MonoidHom` over `[MulOne M]`), label it `exact` and
  set `typeclass_general: true`. The test: would a textbook author recognize
  the mathlib statement, read at groups, as *the same* notion with no
  mathematical content added? If yes, exact.
- `more_general`: mathlib says strictly more **for groups**. Any element
  instead of a generator; finitely generated instead of finite; any finite
  group instead of abelian ones. The added content must be mathematical, not
  just typeclass generality.
- `more_specific`: mathlib only has a special case of the Judson statement.
- `reformulated`: equivalent but stated differently (cardinality as `Nat.card`
  vs `Fintype.card`, an `Equiv` instead of "isomorphic", a bijection instead
  of a counting formula).
- `partial`: Judson bundles several facts and mathlib realizations cover only
  some of them. List what is covered and what is missing in the justification.
- `none`: no counterpart in scope at the pinned commit.

Generality direction: the label describes mathlib **relative to** Judson.
If mathlib's theorem is the full Cauchy theorem and Judson states only the
abelian case, mathlib is more general — label `more_general`, never
`more_specific`. When in doubt, state the direction explicitly in the
justification.

## Realization rules

1. If a Judson statement bundles several facts (third Sylow theorem,
   isomorphism theorem 1), list **every** matching declaration as a
   realization, one per fact, and use label `partial` if some facts have no
   match.
2. Result concepts must never use an ambient structure (`Group`, `Subgroup`,
   `MulEquiv`, `MonoidHom`, `MulAut`, `MulAction` and the like — the bare
   structures, not theorems about them) as a realization. This is enforced by
   a validation check; violations are rejected.
3. A Lean-verified match (`lean_verified` in the candidate list) wins over any
   other candidate for the same fact, unless its check statement is
   unfaithful to the Judson statement.
4. Notion concepts may use the structure that defines them (`Subgroup` for
   `subgroup`, `MulAction` for `group-action`) — rule 2 applies to *result*
   concepts only.
5. `to_additive` twins are not listed; they are added automatically.

## Evidence rules

- Every alignment gets `lean_verified`: `verified` (exact? closed the goal
  with this lemma), `failed` (formalised but exact? did not close it),
  `not_formalised`, or `not_applicable` (definitions, examples).
- `none` needs a search record (except worked examples): the queries run and
  the top candidates from each method with one line on why each is wrong.
  Never claim mathlib lacks something without that record.
- No unsupported claims of absence. Write justifications about what mathlib
  *has*; absence claims must cite the search record.

## Confidence

Report confidence 0-1. Reserve ≥ 0.85 for alignments where the match is
either Lean-verified or obviously right on inspection. The Brief-2 review
showed confidence is informative: ≥ 0.85 was right 18/19 times; below that
only 9/21. Use the full scale honestly.

## Output format

JSON: {label, confidence, typeclass_general, lean_verified, realizations:
[{node_id, role}], justification} — role is `defines` or `characterizes`.
