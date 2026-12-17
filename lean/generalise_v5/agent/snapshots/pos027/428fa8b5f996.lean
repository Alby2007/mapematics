import Mathlib
open Polynomial

-- Brief 13 agent tier, position 27 [guided]
-- source: Irreducible.separable
-- operator: tc-field-to-commring-domain
-- frozen weakened statement:
--   ∀ {F : Type u} [inst : CommRing F] [IsDomain F] [CharZero F] {f : Polynomial F}, Irreducible f → f.Separable
--
-- RESOLUTION CONTRACT (read before editing):
-- * to resolve by PROOF: define  theorem pos27_proof : <the frozen statement
--   exactly> := by ...   with no sorry anywhere in the file
-- * to resolve by REFUTATION: define  theorem pos27_refutation : ¬ <the frozen
--   statement instantiated at a concrete structure> := by ...  where the structure
--   satisfies every typeclass hypothesis of the frozen statement; no sorry
-- * the harness compiles this file itself and decides; anything else is unresolved
-- * edit this file in place; the snapshotter records versions while the window is open

-- example skeleton (delete or replace):
-- theorem pos27_refutation : ¬ True := by sorry

