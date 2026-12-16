# Carmichael 561 formalization attempt (Brief 10 A2, item 7)

`decide` does not handle the universal statement over ZMod 561 in reasonable
time: `example : ∀ x : ZMod 561, x^561 = x := by decide` fails at 38 seconds
with maximum recursion depth (kernel reduction of 561 cases each with a
561-power). The single-point version `(2 : ZMod 561)^561 = 2` compiles fine,
so the obstruction is the exhaustive case count, not the exponentiation.

Documented instead of formalized, per the brief's fallback. The mathematical
content: 561 = 3 * 11 * 17 is the smallest Carmichael number — squarefree,
and p - 1 divides 560 for each prime factor (2 | 560, 10 | 560, 16 | 560) —
so x^561 = x for all x in ZMod 561 even though 561 is composite. The pattern
correcting the Brief 9 Part C row is Korselt's criterion, not squarefree-ness
at the naive exponent: for squarefree n the correct exponent is lambda(n) + 1.
