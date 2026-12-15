# Decisions and pins

## Pinned sources

- mathlib4: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`).
- Lean toolchain: `leanprover/lean4:v4.36.0`.
- Judson, *Abstract Algebra: Theory and Applications* (`twjudson/aata`): commit `538daeb8a44877bf18219d9f96b88ca1bb549582`.
- Python dependencies: exact pins in `requirements.txt`.

## Judson chapters

Chosen core group-theory chapters, in book order:

1. `groups.xml` — Groups
2. `cyclic.xml` — Cyclic Groups
3. `permute.xml` — Permutation Groups
4. `cosets.xml` — Cosets and Lagrange's Theorem
5. `isomorph.xml` — Isomorphisms
6. `normal.xml` — Normal Subgroups and Factor Groups
7. `homomorph.xml` — Homomorphisms
8. `matrix.xml` — Groups of Symmetries
9. `struct.xml` — The Structure of Groups (including finite abelian groups)
10. `actions.xml` — Group Actions
11. `sylow.xml` — The Sylow Theorems

`crypt.xml` and `algcodes.xml` occur between `cosets` and `isomorph` in the book,
but are application chapters rather than core group-theory chapters and were not
included.

## Dependency-edge convention

`statement_uses` and `proof_uses` record usage locations. A node pair may have
both edge relations when a dependency occurs in both the statement/type and the
proof/body. This deliberately preserves all direct evidence; consumers can
collapse the pair or prefer `statement_uses` later.

## Preliminary approximations

- Lean's kernel/environment does not preserve the surface distinction between
  `theorem` and `lemma`; all theorem-valued constants are exported as `theorem`.
  `proposition` and `corollary` are textbook-oriented kinds.
- `@[to_additive]` translations are recorded with flags
  (`to_additive_target:<name>` on the multiplicative source and
  `additive_twin_of:<name>` on the additive target) rather than by extending the
  fixed edge-relation schema with a twin relation.
