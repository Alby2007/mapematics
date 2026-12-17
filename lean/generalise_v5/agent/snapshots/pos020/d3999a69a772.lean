import Mathlib
open Polynomial

-- Brief 13 agent tier, position 20 [unguided]
-- source: IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible
-- operator: tc-field-to-commring-domain
-- frozen weakened statement:
--   ∀ {K : Type u_2} [inst : CommRing K] [IsDomain K] {R : Type u_3} [inst_1 : CommRing R] [IsDomain R] {μ : R} {n : ℕ} [inst_3 : Algebra K R], IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero ↑n], Polynomial.cyclotomic n K = minpoly K μ
--
-- RESOLUTION CONTRACT (read before editing):
-- * to resolve by PROOF: define  theorem pos20_proof : <the frozen statement
--   exactly> := by ...   with no sorry anywhere in the file
-- * to resolve by REFUTATION: define  theorem pos20_refutation : ¬ <the frozen
--   statement instantiated at a concrete structure> := by ...  where the structure
--   satisfies every typeclass hypothesis of the frozen statement; no sorry
-- * the harness compiles this file itself and decides; anything else is unresolved
-- * edit this file in place; the snapshotter records versions while the window is open

-- example skeleton (delete or replace):
-- theorem pos20_refutation : ¬ True := by sorry

