import Mathlib
open Polynomial

-- Brief 13 agent tier, position 10 [guided]
-- source: Polynomial.IsEisensteinAt.irreducible
-- operator: tc-isdomain-to-nozerodivisors
-- frozen weakened statement:
--   ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {𝓟 : Ideal R} {f : Polynomial R}, f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f
--
-- RESOLUTION CONTRACT (read before editing):
-- * to resolve by PROOF: define  theorem pos10_proof : <the frozen statement
--   exactly> := by ...   with no sorry anywhere in the file
-- * to resolve by REFUTATION: define  theorem pos10_refutation : ¬ <the frozen
--   statement instantiated at a concrete structure> := by ...  where the structure
--   satisfies every typeclass hypothesis of the frozen statement; no sorry
-- * the harness compiles this file itself and decides; anything else is unresolved
-- * edit this file in place; the snapshotter records versions while the window is open

-- example skeleton (delete or replace):
-- theorem pos10_refutation : ¬ True := by sorry

