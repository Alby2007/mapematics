# Judson-to-mathlib concept alignment, v1

You are aligning a concept extracted from Judson's *Abstract Algebra* with
declarations in Lean's mathlib4. You are given:

- the concept's name, description, and aliases
- the statement text of its defining Judson node
- a list of candidate mathlib declarations, each with its fully qualified
  name, kind, tier, and pretty-printed type

Decide which mathlib declarations realize this concept, and label the match.

## Labels

- `exact`: the mathlib declaration is the same notion or states the same
  theorem, at the same level of generality.
- `more_general`: mathlib's version is strictly more general: monoids instead
  of groups, `MulAction` instead of one specific action, infinite instead of
  finite, typeclass-polymorphic instead of concrete.
- `more_specific`: mathlib only has a special case of the Judson notion.
- `reformulated`: the same content stated in a materially different form:
  cardinality as `Nat.card` vs `Fintype.card`, an `Equiv` instead of the word
  "isomorphic", a `Multiset` decomposition instead of a product list.
- `none`: no counterpart exists at the pinned commit.

## Rules

1. Choose realizations only from the candidate list.
2. A concept may have several realizations: the definition or main statement
   (`defines`), key equivalent forms or main API facts (`characterizes`).
   Do not list peripheral API lemmas.
3. If the best available match is an instance or auxiliary declaration rather
   than a definitional one, prefer the definitional one when both exist.
4. The label describes the *best* realization. If realizations disagree in
   generality, label by the closest one.
5. `none` is a correct and honourable answer. Do not force a match.
6. Confidence is your own calibration: 1.0 means certain, 0.5 means the
   labelling could plausibly be one adjacent category, below 0.4 means a guess.
7. Justification: one line naming the decisive evidence ("mathlib states it
   for monoids, Judson only for groups").

## Output

JSON with fields: `label`, `confidence`, `justification`, and `realizations`
(a list of `{node_id, role}` with role in `defines`/`characterizes`).
