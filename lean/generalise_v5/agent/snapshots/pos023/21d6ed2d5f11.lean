import Mathlib
open Polynomial

-- Brief 13 agent tier, position 23 [unguided]
-- source: Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map
-- operator: tc-field-to-commring-domain
-- frozen weakened statement:
--   ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [IsDomain K] [inst_2 : Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] {p q : Polynomial R}, p.Monic → q.Monic → Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p → q ∣ p
--
-- RESOLUTION CONTRACT (read before editing):
-- * to resolve by PROOF: define  theorem pos23_proof : <the frozen statement
--   exactly> := by ...   with no sorry anywhere in the file
-- * to resolve by REFUTATION: define  theorem pos23_refutation : ¬ <the frozen
--   statement instantiated at a concrete structure> := by ...  where the structure
--   satisfies every typeclass hypothesis of the frozen statement; no sorry
-- * the harness compiles this file itself and decides; anything else is unresolved
-- * edit this file in place; the snapshotter records versions while the window is open

-- example skeleton (delete or replace):
-- theorem pos23_refutation : ¬ True := by sorry

