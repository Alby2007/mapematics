import Mathlib
open Polynomial

-- Brief 13 agent tier, position 22 [guided]
-- source: minpoly.irreducible
-- operator: tc-isdomain-to-nozerodivisors
-- frozen weakened statement:
--   ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [NoZeroDivisors A] [IsDomain B], IsIntegral A x → Irreducible (minpoly A x)
--
-- RESOLUTION CONTRACT (read before editing):
-- * to resolve by PROOF: define  theorem pos22_proof : <the frozen statement
--   exactly> := by ...   with no sorry anywhere in the file
-- * to resolve by REFUTATION: define  theorem pos22_refutation : ¬ <the frozen
--   statement instantiated at a concrete structure> := by ...  where the structure
--   satisfies every typeclass hypothesis of the frozen statement; no sorry
-- * the harness compiles this file itself and decides; anything else is unresolved
-- * edit this file in place; the snapshotter records versions while the window is open

-- example skeleton (delete or replace):
-- theorem pos22_refutation : ¬ True := by sorry

