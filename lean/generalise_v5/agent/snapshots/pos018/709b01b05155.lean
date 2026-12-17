import Mathlib
open Polynomial

-- Brief 13 agent tier, position 18 [unguided]
-- source: IsPrimitiveRoot.minpoly_dvd_cyclotomic
-- operator: tc-field-to-commring-domain
-- frozen weakened statement:
--   ∀ {n : ℕ} {K : Type u_2} [inst : CommRing K] [IsDomain K] {μ : K}, IsPrimitiveRoot μ n → 0 < n → ∀ [CharZero K], minpoly ℤ μ ∣ Polynomial.cyclotomic n ℤ
--
-- RESOLUTION CONTRACT (read before editing):
-- * to resolve by PROOF: define  theorem pos18_proof : <the frozen statement
--   exactly> := by ...   with no sorry anywhere in the file
-- * to resolve by REFUTATION: define  theorem pos18_refutation : ¬ <the frozen
--   statement instantiated at a concrete structure> := by ...  where the structure
--   satisfies every typeclass hypothesis of the frozen statement; no sorry
-- * the harness compiles this file itself and decides; anything else is unresolved
-- * edit this file in place; the snapshotter records versions while the window is open

-- example skeleton (delete or replace):
-- theorem pos18_refutation : ¬ True := by sorry

