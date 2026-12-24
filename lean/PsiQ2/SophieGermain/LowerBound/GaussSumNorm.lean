import Mathlib.NumberTheory.LSeries.Nonvanishing
import PsiQ2.SophieGermain.LowerBound.CharacterObligations

/-!
# The Gauss-sum norm for primitive characters (Brief 83)

`gaussSumNormPrimitive_obligation` (Brief 51, `CharacterObligations.lean`) asks for
`‖τ(χ)‖ = √q` for every primitive Dirichlet character `χ` mod `q`, composite `q`
included, with the standard additive character. The pinned mathlib proves exactly this
statement as `DirichletCharacter.norm_gaussSum_stdAddChar`
(`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`), and `gaussSumNormPrimitive_proved`
applies it, so the obligation is proved with no premises.

Brief 51's audit recorded two routes and preferred the elementary finite Fourier
derivation, calling mathlib's route, which goes through the functional equation of the
completed `L`-function, backwards for a finite-algebra chain. That was a preference about
dependencies, not a hypothesis: this file takes mathlib's route. The registered statement
is not edited. Unconditional; nothing about the distribution of primes follows from it.
-/

namespace PsiQ2

/-- **`gaussSumNormPrimitive_obligation` is proved.** For a primitive Dirichlet character
`χ` mod `q`, `‖τ(χ)‖ = √q`; this is mathlib's `DirichletCharacter.norm_gaussSum_stdAddChar`.
Unconditional, with no premises. -/
theorem gaussSumNormPrimitive_proved : gaussSumNormPrimitive_obligation := by
  intro q _ χ hχ
  exact DirichletCharacter.norm_gaussSum_stdAddChar hχ

end PsiQ2
