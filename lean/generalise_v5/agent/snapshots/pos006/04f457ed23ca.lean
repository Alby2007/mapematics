import Mathlib
open Polynomial

-- Brief 13 agent tier, position 6 [guided]
-- source: Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
-- operator: tc-isdomain-to-nozerodivisors
-- frozen weakened statement:
--   ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K] [NoZeroDivisors R] [IsGCDMonoid R] {p : Polynomial R}, p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p))
--
-- RESOLUTION CONTRACT (read before editing):
-- * to resolve by PROOF: define  theorem pos6_proof : <the frozen statement
--   exactly> := by ...   with no sorry anywhere in the file
-- * to resolve by REFUTATION: define  theorem pos6_refutation : ¬ <the frozen
--   statement instantiated at a concrete structure> := by ...  where the structure
--   satisfies every typeclass hypothesis of the frozen statement; no sorry
-- * the harness compiles this file itself and decides; anything else is unresolved
-- * edit this file in place; the snapshotter records versions while the window is open

-- example skeleton (delete or replace):
-- theorem pos6_refutation : ¬ True := by sorry

