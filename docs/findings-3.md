# Findings, Brief 3: fixing alignment at the root

## Why alignment missed

Part A diagnosis of the 10 declarations the review found in the data but the
alignment never used. First, the negative result that reshaped this brief:

**Every one of the 10 is in `data/mathlib/nodes.jsonl` — the noise-filtered,
in-scope export.** None was excluded by tier (`other` is down-weighted, never
excluded — and 7 of the 10 are `documented` anyway), none by kind, none by
module scope, none by the noise filter. The review's "several are tier other"
observation is true of the declarations but is not the mechanism; there is no
tier-filter bug to fix.

The mechanism is simpler and worse: **they were never in
`data/alignment/candidates.jsonl` at all** (checked: 0 of 10 present). The
judgement stage never saw them. And the reason is that lexical candidate
retrieval is name-only, and name matching fails structurally:

1. **107 concepts have content-free names.** Every example concept and every
   numbered theorem concept is named after its block — "Groups: proposition 3",
   "Cosets and Lagrange's Theorem: theorem 4", "Groups: example 14" (the Klein
   four group!). Tokenizing those names yields `groups, proposition` — nothing
   mathematical. For these concepts lexical search cannot surface *any*
   relevant declaration, whatever the indexing. This alone accounts for 5 of
   the 10 misses (`cosets-theorem-cycle-length-theorem`, `cosets-theorem-4`,
   `groups-proposition-3`, `isomorph-theorem-2`, `klein-four-group`).
2. **mathlib naming conventions share no tokens with English.** Even for
   well-named concepts: `canonical homomorphism` vs `QuotientGroup.mk'`
   (overlap: none); `torsion group` vs `Monoid.IsTorsion` (one token,
   `torsion`, then hit by the single-token 0.4x penalty and the
   `Monoid`-vs-`group` mismatch); `third sylow theorem` vs
   `Sylow.card_dvd_index` (one token, same penalty).
3. **No stemming and no mathlib vocabulary.** `cosets` does not match `coset`
   (plural); `inverse` does not match `inv`; `order` does not match `card`;
   `divides` does not match `dvd`. Mathlib names are written in a compressed
   vocabulary (`inv`, `mul`, `dvd`, `card`, `iff`, `conj`, `comm`, `equiv`)
   that the tokenizer treats as opaque.
4. **The top-12 cap then finishes the job.** Weak single-token matches are
   crowded out by seed/noise candidates: `klein-four-group`'s whole candidate
   list was seed noise about finite abelian groups (`IsKleinFour` would have
   scored 3.0 — two tokens, documented — had the concept been named for its
   content).

So the fix is exactly what this brief prescribes, plus one cheap lexical
improvement the diagnosis motivates: index concept *descriptions and
realization statements* (not just names) on the Judson side, index docstrings
on the mathlib side, add stemming and a mathlib-vocabulary expansion map. The
heavy lifting comes from statement embeddings (vocabulary-independent) and
Lean `exact?` search (name-independent), below.

### Per-declaration table

| declaration | in nodes.jsonl | tier | why missed |
|---|---|---|---|
| `IsKleinFour` | yes | documented | concept named "Groups: example 14"; zero content tokens |
| `Monoid.IsTorsion` | yes | documented | 1-token overlap (`torsion`), 0.4x penalty, `monoid`≠`group` |
| `AddCommGroup.equiv_directSum_zmod_of_finite` | yes | documented | only shared token `finite`; mathlib uses additive/zmod vocabulary |
| `Sylow.card_dvd_index` | yes | other | 1-token overlap (`sylow`), penalized, crowded out at cap |
| `Equiv.Perm.IsCycle.isConj_iff` | yes | other | content-free concept name ("theorem 4") |
| `Subgroup.leftCosetEquivSubgroup` | yes | documented | content-free concept name; also `cosets`≠`coset` unstemmed |
| `eq_inv_of_mul_eq_one_left` | yes | other | `inverse`≠`inv`; English vs compressed vocabulary |
| `zmodCyclicMulEquiv` | yes | documented | content-free concept name ("Isomorphisms: theorem 2") |
| `QuotientGroup.mk'` | yes | documented | `canonical`/`homomorphism` share no tokens with `mk'` |

(The 10th review item, `QuotientGroup.mk` vs `mk'`, is the same row: the bare
function *was* found and chosen; the correct hom version `mk'` was never a
candidate.)

