# The character large sieve and the reach audit
**Status**: living document, Brief 51. **This is an audit document: no analytic
theorem is proved in this brief, nothing here is a distribution estimate, and
nothing in it may be read as progress on prime distribution.** The interface
statements of Workstream 3 are `Prop` obligations, exactly like the existing
catalogue — shapes of statements, not results. The document's purpose is to
fix the transfer route from the additive large sieve (proved, Brief 50) to the
character form, and to classify what the distribution propositions of Brief 48
cost — the feasibility finding.

Sources opened and read for this document, never memory: [Jameson] G. J. O.
Jameson, *The large sieve* expository notes (maths.lancs.ac.uk/~jameson/lsv.pdf,
re-read at Lemma LS3.16 and Theorem LS3.17, pp. 27–28 of the PDF); [Harper]
A. J. Harper, Cambridge Part III *Elementary methods in analytic number
theory*, lecture notes 2 (warwick.ac.uk/fac/sci/maths/people/staff/harper/
elementarymethodsnotes2.pdf, re-read at Theorem 5.4, Lemma 5.5, Corollary 5.6,
Theorems 6.1/6.11/7.1/7.2, Propositions 7.4/7.8 — the whole Bombieri–Vinogradov
proof); [MS2017] Matomäki–Shao, arXiv:1512.03213 (re-read: Hypothesis 6.3
verbatim, Lemmas 8.1–8.6 verbatim, the verification section 10 and the
Appendix-B gluing argument); [Iwaniec1980] Acta Arith. 37, 307–320 (re-read
from the bibliotekanauki.pl scan: Theorem 1, the R±(A,M,N) form, and the
introduction's methods paragraph); mathlib source at the project pin, read
directly in `lean/.lake/packages/mathlib` and compilation-verified as recorded
in §3.3.

## 1. The exact statement the distribution arguments consume

### 1.1 The literature statement

Jameson, Lemma LS3.16 and Theorem LS3.17 (verbatim shapes): let
`I = {M+1, …, M+N}`, `xₙ` complex, `f(t) = Σ_{n∈I} xₙ e(nt)`,
`T(χ) = Σ_{n∈I} xₙ χ(n)`. Then, writing `pch(q)` for the primitive characters
mod `q`:

* **(LS3.16)** `Σ_{χ∈pch(q)} |T(χ)|² ≤ (φ(q)/q)·Σ_{r∈Gq} |f(r/q)|²`, for each
  fixed `q`, where `Gq` is the coprime residues mod `q`;
* **(LS3.17)** `Σ_{q≤Q} (q/φ(q)) Σ_{χ∈pch(q)} |T(χ)|² ≤ (N + Q²) Σ_{n∈I} |xₙ|²`.

LS3.17 is LS3.16 multiplied by `q/φ(q)`, summed over `q ≤ Q`, with the additive
large sieve (his Theorem LS2.1, constant `N + Q²`) applied to the right-hand
side — which is exactly the sum over the Farey points of order `Q`, each
reduced fraction `r/q` occurring exactly once.

### 1.2 The exact shape fixed for this project

The distribution arguments consume the character form in the LS3.17 shape.
With the constants the project actually has (Brief 50), the statement is:

```
Σ_{q≤Q} (q/φ(q)) Σ*_{χ mod q} |Σ_{n∈Ico M (M+N)} aₙ χ(n)|²
    ≤ (πN + Q²) · Σ_{n∈Ico M (M+N)} |aₙ|²       (uniform interface form)
```

with the sharper exact constant `Q² + 2π⌊N/2⌋` available in place of
`πN + Q²` from the primary form of `large_sieve_inequality`. Exact quantifiers
and granularity:

* **window**: `Finset.Ico M (M + N)` — half-open `{M, …, M+N−1}`, the project's
  established shape; Jameson's `{M+1, …, M+N}` is the same length with shifted
  endpoints, a cosmetic reindexing difference only (the theorem is
  window-position-invariant because the additive large sieve is);
* **weight**: `q/φ(q)` exactly as in LS3.17 — no slack;
* **inner sum**: over **primitive** characters only (`*` in the literature
  notation), never all characters — the enlargement goes the other way (§2);
* **hypotheses**: `1 ≤ N`, `1 ≤ Q`, support of `a` inside the window — matching
  `large_sieve_inequality`'s hypothesis shape (the support and `1 ≤ N`
  hypotheses are inherited even where the proof does not use them, so that the
  interface is verbatim-compatible);
* **the constant**: inherited **unchanged** from the additive theorem — the
  transfer is exact, with no loss in the constant. This is a notable property
  of the direct route: the character form costs nothing beyond what the
  additive form already paid.

The canonical-constant variant — with `N + Q²` in place of `πN + Q²` — is
what Jameson's LS3.17 literally states (his additive input is the sharp `N +
Q²`). It remains an **open item** here exactly as the canonical
`largeSieve_obligation` does: the transfer preserves whatever constant the
additive input carries, so the sharp character form is equivalent in cost to
the sharp additive form (see §5, node G7).

## 2. The transfer route, decided

### 2.1 The decision

**The transfer is direct for primitive characters. No duality argument, no
Cauchy–Schwarz step, no separate bilinear form is involved.** This is not a
working hypothesis but the verified literature mechanism: Jameson's proof of
LS3.16 (read at pp. 27–28) contains exactly four steps, and none of them is a
duality or Cauchy–Schwarz argument. The hypothesis tested in this audit —
that the direct route suffices — is **confirmed**.

### 2.2 The full chain, with every hypothesis

Fix `q ≥ 1` and a primitive character `χ` mod `q` (values in `ℂ`).

**Step 1 — the primitive expansion (DCH2).** For primitive `χ`, the Gauss-sum
expansion holds at *every* `n`, coprime to `q` or not:

```
χ(n)·τ(χ̄) = Σ_{h mod q} χ̄(h) e(hn/q),     τ(χ̄) := G(1, χ̄) = Σ_r χ̄(r) e(r/q)
```

The coprime-or-not point is the entire content of primitivity here: for
imprimitive characters the identity fails at non-coprime `n`, which is exactly
why the transfer cannot start from all characters. *Mathlib status*:
`gaussSum_mulShift_of_isPrimitive` — present at the pin, signature verified
(§3.3 item I3): `gaussSum χ (e.mulShift a) = χ⁻¹ a * gaussSum χ e` for `χ`
primitive, at **arbitrary** modulus `N` (only `IsDomain R` required — no
field). This is DCH2 in exactly the needed generality, composite moduli
included.

**Step 2 — the norm reduction.** Multiplying `T(χ) = Σₙ aₙ χ(n)` by `τ(χ̄)`
and using Step 1 inside the sum:

```
τ(χ̄)·T(χ) = Σ_{h mod q} χ̄(h) f(h/q) =: V(χ)
```

so with `|τ(χ̄)|² = q` (the Gauss-sum norm — see §3.1 for its exact status —
as the one non-algebraic input):

```
|T(χ)|² = |V(χ)|² / q    for every primitive χ mod q.
```

**Step 3 — enlargement, not Cauchy–Schwarz.** Sum over primitive characters
and enlarge to **all** characters mod `q` — the terms are non-negative, so
this is a one-line inequality:

```
Σ_{χ∈pch(q)} |V(χ)|² ≤ Σ_{χ∈ch(q)} |V(χ)|².
```

**Step 4 — orthogonality over all characters, an exact equality.** Expanding
`|V(χ)|²` and summing over **all** characters:

```
Σ_{χ∈ch(q)} |V(χ)|²
  = Σ_{r,s mod q} f(r/q) conj(f(s/q)) · Σ_{χ∈ch(q)} χ̄(r)χ(s)
  = φ(q) · Σ_{r∈Gq} |f(r/q)|²
```

The inner character sum is the orthogonality relation (Jameson's DCH1):
`Σ_{χ∈ch(q)} χ̄(r)χ(s) = φ(q)` if `r = s` **as units**, `0` otherwise — note
the coprimality restriction `r ∈ Gq` emerges *automatically*: characters
vanish at non-units, so non-coprime `r` or `s` contribute nothing, and among
units orthogonality forces `r = s`. This step is an **equality**, exact, no
loss. *Mathlib status*: `DirichletCharacter.sum_char_inv_mul_char_eq` —
present at the pin, signature verified (§3.3 item I1), requiring
`HasEnoughRootsOfUnity ℂ _` — the instance **resolves** (verified by
compilation, §3.3 item I10).

**Assembly of the fixed-modulus inequality.** Steps 2–4 give LS3.16:
`Σ_{χ∈pch(q)} |T(χ)|² = (1/q) Σ_{pch} |V(χ)|² ≤ (1/q)·φ(q)·Σ_{r∈Gq}|f(r/q)|²`.

**Step 5 — summation over q.** Multiply by `q/φ(q)` — the weight cancels
exactly — and sum over `q ≤ Q`:

```
Σ_{q≤Q} (q/φ(q)) Σ_{χ∈pch(q)} |T(χ)|² ≤ Σ_{q≤Q} Σ_{r∈Gq} |f(r/q)|²
```

The right-hand side is the sum over Farey points of order `Q` — each reduced
fraction `r/q` with `1 ≤ q ≤ Q`, `(r,q) = 1` occurring exactly once — which
is *verbatim* the left-hand side of the additive large sieve as proved in
Brief 50 (`large_sieve_inequality`: sum over `q ∈ Icc 1 Q`, `h` coprime in
`range q`). Applying it yields the constant `Q² + 2π⌊N/2⌋` (primary) resp.
`πN + Q²` (uniform). **The transfer consumes the additive theorem verbatim,
with no adaptation.**

### 2.3 Correction to `docs/sg_large_sieve.md` §6.2

The Brief-50 audit's §6.2 step 2 says "Cauchy–Schwarz over `h` bounds
`Σ_{χ primitive} |Σ aₙχ(n)|²` by `(φ(q)/q) Σ_h^* |S(h/q)|²`, using
orthogonality of characters". This is **inexact in mechanism** (the conclusion
is correct): no Cauchy–Schwarz inequality enters anywhere in the transfer. The
actual mechanism, per §2.2, is **enlargement** (primitive ⊂ all, a non-negative
termwise inequality) followed by **orthogonality over all characters** (an
exact equality). The distinction matters for costing: Cauchy–Schwarz would
suggest a lossy analytic step with room for optimization; enlargement plus
orthogonality is lossless finite algebra, which is why the constant passes
through unchanged. Section 6.2 of the large-sieve audit is corrected in place
in this brief (spec-sanctioned).

### 2.4 The hypothesis list of the whole transfer

For the record, every hypothesis the chain consumes: (i) `χ` primitive —
essential, Step 1 fails otherwise; (ii) characters complex-valued (or in a
ring with enough roots of unity, for orthogonality); (iii) the Gauss-sum norm
`|τ(χ)|² = q` at composite `q` — see §3.1, the one input whose status is
non-trivial; (iv) character orthogonality over all characters mod `q`;
(v) support of `a` in the window, for the additive theorem; (vi) `1 ≤ N`,
`1 ≤ Q` — inherited interface shape. Nothing else: no duality, no
Cauchy–Schwarz, no compactness, no analytic input of any kind beyond the
additive theorem itself.

## 3. The two lemma-level findings and the mathlib inventory

### 3.1 The Gauss-sum norm at composite moduli — a two-route finding

The question set in the spec: is `‖τ(χ)‖² = q` for primitive `χ` mod
**composite** `q` available at the pin, given that
`gaussSum_mul_gaussSum_eq_card` is stated for a *field* `R`?

**Finding, verified by compilation: yes, it exists** —
`DirichletCharacter.norm_gaussSum_stdAddChar : χ.IsPrimitive →
‖gaussSum χ ZMod.stdAddChar‖ = √N` — at **arbitrary** modulus `N`, composite
included (§3.3 item I6). **But the proof route matters**: reading the mathlib
source, this theorem is proved from `norm_rootNumber` (the root number has
absolute value one), which rests on `rootNumber_mul_rootNumber_inv`, which
rests on `IsPrimitive.completedLFunction_one_sub` — **the functional equation
of the completed Dirichlet L-function**. That is analytic continuation,
Mellin-transform machinery: the deepest end of mathlib's L-function library.
Using `norm_gaussSum_stdAddChar` in the large-sieve chain would be logically
valid but would import the entire L-function apparatus into a chain whose
cost class is otherwise finite algebra plus one-variable calculus. It would
also be mathematically backwards: the classical proof of the norm is a short
finite Fourier computation, while the L-function proof exists in mathlib
because mathlib wanted the root number, not because the norm needs it.

**The elementary derivation, costed.** The classical computation (compare
Apostol's *Introduction to analytic number theory*, the standard reference
Jameson cites for DCH1–DCH3):

```
Σ_{a mod q} |G(a, χ)|²  where  G(a, χ) := gaussSum χ (e.mulShift a)
  = Σ_a |χ̄(a)|²·|τ(χ)|²        (DCH2 — `gaussSum_mulShift_of_isPrimitive`,
                                 valid for all a, coprime or not)
  = φ(q)·|τ(χ)|²               (|χ̄(a)|² = 1 on units, 0 off units)
and independently
  = Σ_a Σ_{r,s} χ(r)conj(χ(s)) e(a(r−s)/q)
  = q · Σ_{r≡s (q)} χ(r)conj(χ(s))   (additive orthogonality:
                                 `AddChar.sum_mulShift` — present at the pin
                                 for finite **rings**, no field requirement,
                                 §3.3 item I8; needs `e` primitive, supplied
                                 by `ZMod.isPrimitive_stdAddChar`, item I5)
  = q · φ(q)
```

whence `|τ(χ)|² = q` (cancelling `φ(q) > 0`). Every ingredient is present at
the pin; what is absent is only the assembled lemma. Cost estimate: a small
deliverable of the size of one Brief-50 module — order 150–300 lines of Lean,
the cost being the finite-sum manipulation (double-sum reindexing and the
`r ≡ s` collapse), with no new mathematics. Basis: analogy to the completed
`GallagherChain.lean`/`CircleIntegral.lean` costing, which had comparable
finite-sum manipulation density. **This is a costed sub-deliverable, not a
surprise** — and it is the route the project should prefer if the transfer is
ever formalized, keeping the chain free of L-function machinery. Both routes
are recorded as interface statements in Workstream 3; no proof is attempted
in this brief (hard gate).

### 3.2 The primitive/imprimitive split — bookkeeping inventory

The transfer itself never needs the split: it starts from primitive characters
directly. The split enters on the **consumption** side — the classical
large-sieve applications (Bombieri's use, the BV proof) reorganize a sum over
**all** characters of all moduli `q ≤ Q` by conductor: every character `χ` mod
`q` is induced by a unique primitive character `χ₀` mod `d` with `d | q`
(`d` the conductor), so

```
Σ_{q≤Q} Σ_{χ mod q} F(χ)  =  Σ_{d≤Q} Σ_{χ₀ primitive mod d} Σ_{q : d|q≤Q} F(induced from χ₀)
```

which is what allows the primitive-character large sieve to control averages
over all characters.

*Mathlib bookkeeping, all present at the pin* (signatures §3.3 item I9): every
`χ` satisfies `χ = changeLevel χ.conductor_dvd_level χ.primitiveCharacter`
(`changeLevel_primitiveCharacter`), with `χ.primitiveCharacter` primitive
(`primitiveCharacter_isPrimitive`) of level `conductor χ ∣ q`
(`conductor_dvd_level`); and `changeLevel_injective` makes the induction
injective — the conductor association is a genuine bijection between
characters mod `q` and pairs `(d, χ₀)` with `d | q`, `χ₀` primitive mod `d`.

What is **absent**: any lemma counting or summing over the fiber — e.g., the
number of moduli `q ≤ Q` with `d | q`, or the reorganized double sum as a
finite-sum identity. These are finite-combinatorial bookkeeping lemmas of
standard library difficulty. Cost: small (order 100 lines), but real — the
reindexing over divisor lattices in `Finset` form is the kind of manipulation
that costs time in practice. Recorded as an interface statement in
Workstream 3.

### 3.3 The mathlib inventory, compilation-verified

Probed by compilation at the project pin (probe file in the gitignored scratch
area, compiled against the pin with `lake env lean`; **every item below
compiled and printed** — the two probe-side errors encountered were probe
syntax artifacts, fixed and re-verified clean). Verdicts: **present** =
signature prints as shown; **absent** = not found in the pin by source search.

| # | Declaration | Printed signature (abridged) | Verdict |
|---|---|---|---|
| I1 | `DirichletCharacter.sum_char_inv_mul_char_eq` | `IsUnit a → ∑ χ, χ a⁻¹ * χ b = if a = b then ↑n.totient else 0` (R=ℂ instantiates) | **present** — orthogonality over all characters |
| I2 | `DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity` | `Nat.card (DirichletCharacter R n) = n.totient` | **present** |
| I3 | `gaussSum_mulShift_of_isPrimitive` | `χ.IsPrimitive → gaussSum χ (e.mulShift a) = χ⁻¹ a * gaussSum χ e` (modulus arbitrary, `IsDomain R`) | **present** — DCH2 at composite moduli |
| I4 | `gaussSum_eq_zero_of_isPrimitive_of_not_isPrimitive` | `χ.IsPrimitive → ¬e.IsPrimitive → gaussSum χ e = 0` | **present** |
| I5 | `ZMod.stdAddChar`, `ZMod.isPrimitive_stdAddChar` | `stdAddChar : AddChar (ZMod N) ℂ`; `stdAddChar.IsPrimitive` | **present** — the standard primitive additive character `j ↦ e(j/N)` |
| I6 | `DirichletCharacter.norm_gaussSum_stdAddChar` | `χ.IsPrimitive → ‖gaussSum χ stdAddChar‖ = √↑N` | **present — but routed through the L-function functional equation** (§3.1) |
| I7 | `gaussSum_mul_gaussSum_eq_card` | `[Field R] → χ ≠ 1 → ψ.IsPrimitive → gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = Fintype.card R` | present **for fields only** — inapplicable at composite modulus, as the spec suspected |
| I8 | `AddChar.sum_mulShift` | `ψ.IsPrimitive → ∑ x, ψ (x * b) = if b = 0 then card R else 0` (R a finite **ring**) | **present** — additive orthogonality, no field requirement |
| I9 | conductor machinery: `conductor`, `IsPrimitive`, `primitiveCharacter`, `changeLevel_primitiveCharacter`, `primitiveCharacter_isPrimitive`, `changeLevel_injective`, `conductor_dvd_level`, `FactorsThrough` | signatures as in `DirichletCharacter/Basic.lean` | **present**, complete for the split bookkeeping |
| I10 | instances | `HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ)` resolves; `Fintype (DirichletCharacter ℂ n)` resolves (noncomputable) | **present** — complex characters are fully usable |
| I11 | elementary composite-modulus norm derivation (assembled) | — | **absent** — costed sub-deliverable, §3.1 |
| I12 | conductor-reorganization sum identity | — | **absent** — costed bookkeeping, §3.2 |
| I13 | the character large sieve itself, any form | — | **absent** — expectedly; nothing of the transfer chain exists assembled |
| I14 | Siegel–Walfisz, Bombieri–Vinogradov, any distribution estimate for primes in progressions | — | **absent** — confirmed by source search; nothing of the kind exists in the pin. (The pin does contain the analytic continuation and functional equation of Dirichlet L-functions — the deep input a Siegel–Walfisz route would build on — plus zero-free-region-adjacent `LSeries` nonvanishing material; how far these are from Siegel–Walfisz is assessed in §5.3.) |

**Inventory verdict**: everything the *transfer* consumes is present except
the assembled composite-modulus norm (costed, small) — the transfer is a cheap
target. Nothing the *distribution* side consumes beyond the large sieve is
present except the deep L-function infrastructure — the distribution side is
the expensive one, as §§4–5 detail.
