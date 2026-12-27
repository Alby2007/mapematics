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

## 4. From the character large sieve to the distribution propositions

This section traces, for each analytic obligation the Chen chain names, the
literature proof from its large-sieve consumption to the stated proposition.
The four distribution-side inputs of Brief 48 are `wellFactorableBV_obligation`
(Hypothesis 6.3(1), both coefficient shapes), `almostPrimeDistribution_obligation`
(Hypothesis 6.3(2)), `nonConcentration_obligation` (Hypothesis 6.3(3)), and the
pair `typeI_obligation`/`typeII_obligation` the literature assembles them from;
`siegelWalfisz_obligation` is the fifth, independent input. The verdicts are
assembled in §5.

### 4.1 `typeI_obligation` — Bombieri–Vinogradov-strength input

*Literature trace* (Harper, Theorem 7.1 and its proof, read in full): the
Bombieri–Vinogradov theorem is proved from exactly three inputs:

1. **the large sieve in coprime form** (Harper's Theorem 7.2) — itself derived
   "exactly like the various proofs we have already seen, but translating from
   exponentials `e(na/q)` to Dirichlet characters which detect the coprimality
   conditions" — i.e., the character-form large sieve of §1 *is* the input;
2. **Vaughan's identity** (Proposition 7.8 in Harper's use) — an exact
   combinatorial decomposition of the von Mangoldt count into bilinear pieces
   `µ(b)w(m)` with `w(m) = log m − Σ_{c|m, c≤x^{1/5}} log c` — finite algebra,
   no analysis;
3. **Siegel–Walfisz-type input for small moduli**, entering exactly once: in
   Harper's words, "the quantity `R` measures the equidistribution of `(µ(b))`
   to small moduli, and it is a zeta function type fact (equivalent to the
   Siegel–Walfisz theorem) that we may take `R = log^C x` for any fixed `C`",
   plus a strong form of the prime number theorem for the main-term comparison.

The bilinear engine consuming the large sieve is Harper's Proposition 7.4
(§4.2 below). The assembly is triangle-inequality bookkeeping over dyadic
decompositions of the convolution ranges. The type-I obligation of the project
— the bilinear remainder with trivial second coefficient — is, in the
literature's architecture, precisely the piece that collapses to this
averaged-distribution input: the inner sum becomes a primes-in-progressions
object and Vaughan is not even needed at full strength. **No input beyond the
three listed enters anywhere.**

### 4.2 `typeII_obligation` — the genuinely bilinear shape

*Literature trace*: Harper's Proposition 7.4 is the verbatim shape (read in
full): for sequences `(αu)_{u≤U}`, `(βv)_{v≤V}`, if `β` is equidistributed to
small moduli at scale `R` (exactly the Siegel–Walfisz-flavoured hypothesis),
then

```
Σ_{q≤Q} max_{(a,q)=1} |Σ_{uv≡a (q)} αuβv − (1/φ(q)) Σ_{(uv,q)=1} αuβv|
    ≪ (Q + √(U+V) log²(QUV) + √(UV) log³Q/√R) · (Σ|αu|²)^{1/2}(Σ|βv|²)^{1/2}
```

Its proof (the sketch Harper gives, and the omitted full proof of Theorem 7.2
it rests on) is large-sieve consumption: coprime residue detection by
characters, Cauchy–Schwarz to the bilinear form, the character large sieve for
the inner kernel. **This is the exact point where the character-form large
sieve enters the whole edifice** — the type-II estimate *is* the large sieve
applied bilinearly. The project's `typeII_obligation` is the Sophie-Germain
instance of this shape (with the localization `x^δ ≤ M, N` the literature's
standard edge-trimming). The passage to the `max` over residue classes is part
of the statement itself, not an additional step.

**The maximum-over-`u` (endpoint) question the spec asks about**: in the
classical literature, distribution estimates are often stated with `max_{y≤x}`.
The finding here is that *the project's obligations need no such passage*: the
verbatim MS granularity is the dyadic window `[x, 2x)` at fixed `x` (visible in
Hypothesis 6.3 verbatim and in the project's `msRemainder x r`), and Lemmas
8.1/8.2 of MS — the distribution estimates actually consumed — are likewise at
fixed `x` with `max` over residue classes only. Where the classical endpoint
maximum is needed elsewhere, it is recovered by partial summation over dyadic
blocks at the cost of a log factor (the same mechanism Harper uses at the main
term); since the targets here are `(log x)⁻¹⁰`-scale savings, the log cost is
absorbable. No additional large-sieve machinery is involved in that passage —
it is partial summation, full stop.

### 4.3 `wellFactorableBV_obligation` — Hypothesis 6.3(1), the critical one

*What the hypothesis is*: weighted control of the remainder at level
`x^{1/2−ε}` for well-factorable coefficients, in two shapes (plain
well-factorable `λ`, and the prime-shifted convolution `1_{p∈[P,P')} ∗ λ'`).

*Literature trace — the verification mechanism actually used* (MS2017,
Appendix B, read in full at the gluing argument): the well-factorability of `λ`
— the convolution factorization `λ = γ ∗ δ` at **every** prescribed factor
scale — is used to split the modulus `r` into two dyadic pieces `d ≤ D`,
`r′ ≤ R′` with the split point chosen relative to the bilinear ranges. In MS's
verbatim words, "by the well-factorability property we always get for the left
hand side … the upper bound `Σ_{d≤D} Σ_{r′≤R′} …`", after which "the claim
follows from Lemma 8.4 after dividing the variables `d` and `r′` dyadically."
The gluing is **finite bookkeeping**: divisor-lattice reindexing and dyadic
decomposition, no analytic content.

*What the pieces cost*: the estimates the glued pieces are fed into are MS's
Lemmas 8.1/8.2 (major-arc distribution) and 8.4 (type-II bilinear). Of these:

* **Lemma 8.1** — the primes-in-progressions distribution at level `x^{1/2−ε}`
  with `max` over coprime classes — is proved, in MS's words verbatim, by
  reduction to "**the Bombieri–Vinogradov prime number theorem**" (after
  partial summation in the exponential parameter). Class of input: §4.1.
* **Lemma 8.2** — the bilinear companion — "follows from type II information
  used in the proof of the Bombieri–Vinogradov prime number theorem, see e.g.
  [13, Theorem 17.4]" where [13] is Iwaniec–Kowalski. Theorem 17.4 of IK is
  not directly accessible to this audit (the book is paywalled); the honest
  evidence is twofold and indirect: (i) MS's own description of what they cite
  — "type II information used in the proof of the Bombieri–Vinogradov theorem"
  — i.e., nothing beyond the BV proof's internal machinery; (ii) Harper's
  Proposition 7.4, which is exactly that information in open form, proved from
  the character large sieve. On this evidence the input is class (i); the
  paywalled anchor is flagged as a fidelity limitation exactly as in Brief 48.

*The dispersion-method question*: Iwaniec 1980's introduction (read from the
scan) names three methods for treating the well-factorable remainder
`R±(A,M,N)`: Fourier expansion with Cauchy–Schwarz to exponential sums;
Perron-integral/mean-value methods for Dirichlet polynomials; and "Linnik's
dispersion method". A legitimate concern is whether the dispersion method —
additional machinery of some cost — is forced. **Finding: it is not, for this
chain.** The MS verification never uses dispersion; the gluing plus
type-I/type-II inputs of BV kind suffice. The dispersion method is the engine
of *other* applications (and of beyond-1/2 levels), not of level-1/2
well-factorable distribution. The chain as consumed by the Chen argument stays
inside class (i) machinery.

*The level*: `x^{1/2−ε}` — strictly below the classical BV level `x^{1/2}
log^{-B} x` for large `x` (since `x^{1/2−ε} < x^{1/2}/log^B x` eventually),
with error demand `(log x)⁻¹⁰`-scale — exactly what BV-strength input
delivers. The prime-shifted second shape `1_{p∈[P,P')} ∗ λ'` consumes the same
inputs after one more convolution layer (visible in the structure of MS's
verification of (10.1), where the shifted shape is absorbed by the same
Lemmas). **No input beyond large sieve + Siegel–Walfisz + elementary bilinear
identities enters.**

### 4.4 `almostPrimeDistribution_obligation` — Hypothesis 6.3(2)

*Literature trace* (MS §10.2, read): the almost-prime indicator of `B₁` is
written as a convolution `1_{L2∈B1} = Σ_{mp = …} a_m` with `a_m` supported on
`m ∈ [x^{1/3}, x^{2/3}]` — a dyadic bilinear shape with one factor localized
in the middle range. The verification then proceeds by the same type-II
machinery (the same Lemmas, the same gluing) as §4.3. The almost-prime case is
"type-II in kind", as the project's obligation file already records: the
coefficient systems are different but the input class is identical. No new
tool appears.

### 4.5 `nonConcentration_obligation` — Hypothesis 6.3(3)

*Literature trace* (MS at (6.3), read): the density of `Bⱼ` in
`[L₂(x), L₂(2x))` is an explicit two-dimensional logarithmic integral
`δ(Bⱼ)` — MS write it out exactly — and the non-concentration comparison is a
prime-number-theorem-scale asymptotic: elementary sieve upper bounds plus the
density computation. There is no large-sieve consumption here at all; the
input class is elementary + PNT-scale, strictly weaker than everything above.

### 4.6 `siegelWalfisz_obligation` — the independent input

Siegel–Walfisz is **not** downstream of the large sieve in any sense: it is
zero-free-region mathematics for Dirichlet L-functions. It enters the chain of
§§4.1–4.3 as a *primitive input* at small moduli. Its own cost class and its
ineffectivity are assessed in §5.3 — they are the feasibility finding's other
half.

## 5. The level-of-distribution classification

### 5.1 The classification table

The spec's classes: **(i)** within large sieve + Siegel–Walfisz + elementary
identities (classical Bombieri–Vinogradov territory, level 1/2); **(ii)**
requiring Kloosterman-fraction, spectral-theoretic (Deshouillers–Iwaniec) or
other deep exponential-sum technology; **(iii)** requiring zero-density
estimates or other zero-free-region input.

| Obligation | Level of distribution | Class | Tools required (verified chain) |
|---|---|---|---|
| `typeI_obligation` | `x^{1/2−ε}`, `(log x)⁻¹⁰` error | **(i)** | character large sieve + Vaughan (elementary) + Siegel–Walfisz at small moduli + PNT (Harper Thm 7.1 chain) |
| `typeII_obligation` | `x^{1/2−ε}`, both factors localized `≥ x^δ` | **(i)** | character large sieve applied bilinearly (Harper Prop 7.4 verbatim) + the small-modulus equidistribution input |
| `wellFactorableBV_obligation` | `x^{1/2−ε}`, both coefficient shapes | **(i)** | the gluing (finite bookkeeping) + Lemmas 8.1/8.2-type inputs = BV + type-II, i.e., the two rows above |
| `almostPrimeDistribution_obligation` | `x^{1/2−ε}` | **(i)** | same machinery, type-II in kind (MS §10.2) |
| `nonConcentration_obligation` | — (density asymptotic) | **(i)**, weaker | elementary sieve bounds + the explicit `δ(Bⱼ)` density integrals |
| `siegelWalfisz_obligation` | `q ≤ (log x)^A` pointwise | input **of class-(i) arguments**, itself **class-(iii) mathematics** | zero-free regions + Siegel's theorem — see §5.3 |
| `largeSieve_obligation` (canonical `N+Q²`) | — | proved already in relaxed form; canonical form open | Montgomery–Vaughan generalized Hilbert inequality (§5.4 node G7) |

### 5.2 The plain answer

**Yes — Hypothesis 6.3's level and shape lie within class (i).** Concretely,
verified against the literature actually opened:

1. The level `x^{1/2−ε}` is below the classical Bombieri–Vinogradov range, and
   the error demand `(log x)⁻¹⁰` is the kind of saving BV-strength input
   delivers. Nothing in the level itself requires new technology.
2. Every input in the verified chain — character large sieve, Vaughan's
   identity, the gluing, dyadic bookkeeping, partial summation — is finite
   algebra or class-(i) machinery, **with the single exception of
   Siegel–Walfisz**, which is a primitive input at small moduli (and is class
   (i) per the spec's taxonomy, which deliberately includes it there).
3. **No** Kloosterman-fraction or spectral-theoretic (Deshouillers–Iwaniec)
   input appears anywhere in the chain — those enter the literature at
   beyond-`1/2` levels (Fouvry–Iwaniec, Bombieri–Friedlander–Iwaniec), which
   this project does not need. **No** zero-density estimate appears either —
   zero-density methods are an *alternative* architecture for BV-type results,
   not a requirement of the classical one Harper exhibits.
4. The dispersion method, though named in Iwaniec 1980 as one of three methods
   for the well-factorable remainder, is **not used** in the verification
   chain MS actually run — the gluing replaces it (§4.3). It is elementary in
   kind in any case (Cauchy–Schwarz rearrangement), but the point is moot.

The feasibility finding is therefore **not** a wall of class (ii)/(iii)
technology inside the distribution chain. It is twofold and different:
**(a)** the sheer *size* of the class-(i) formalization program (§6), and
**(b)** Siegel–Walfisz's ineffectivity, which is not a cost problem but a
*kind* problem for this project (§5.3).

### 5.3 Siegel–Walfisz and ineffectivity — the honest consequence

*What Siegel–Walfisz requires.* The theorem's proof needs zero-free regions
for Dirichlet L-functions in a strip of width `c/log(q(|t|+1))`-type, with the
exceptional-zero analysis — Siegel's theorem that `L(1,χ) ≳ q^{-ε}` with an
**ineffective** constant (the class-number problem connection; the constant
cannot be computed because a Siegel zero, if it exists, would only make the
constant better). At the pin: mathlib has the analytic continuation and
functional equation of Dirichlet L-functions, nonvanishing on the closed
half-plane `re s ≥ 1` (`LFunction_ne_zero_of_one_le_re`), Dirichlet's theorem
(qualitative), and *no* zero-free region of any positive width, no
quantitative prime counting in progressions, no Siegel-zero material — all
confirmed by source search (§3.3 item I14). The distance from the pin to
Siegel–Walfisz is therefore: classical zero-free region + quantitative
PNT-in-progressions error terms + Siegel's theorem — a major analytic program
in its own right, larger than everything else in the chain combined, though
built on infrastructure (the L-function continuation) that the pin unusually
*does* have.

*What ineffectivity does to this project.* The project's explicit-constants
discipline — every threshold explicit, every constant machine-checkable —
**cannot survive Siegel–Walfisz as an input**. Any theorem whose proof passes
through Siegel–Walfisz inherits the ineffectivity: the conclusion would read
"for all sufficiently large `x`" with the threshold not effectively computable
even in principle, in the literature as it stands. The honest consequences:

* the Brun-sieve side of the project (Briefs 44–47) is **unaffected** — it is
  sieve-pure and never touches L-functions, which is exactly why its explicit
  constants exist;
* the Chen-chain side — everything downstream of `wellFactorableBV_obligation`
  — would inherit the ineffectivity *at the point Siegel–Walfisz is
  discharged*, not before: the conditional chain can be machine-checked with
  full explicitness (the hypotheses are explicit-shape statements), but any
  completed unconditional endpoint would carry a non-effective threshold;
* this is not a defect of the project's design — it is the state of the
  mathematical literature. Effective substitutes for Siegel–Walfisz at the
  required strength do not exist; the ineffectivity is a theorem of the
  subject, not of the formalization.

### 5.4 The dependency graph

Every node from the additive large sieve to the distribution propositions.
Status: `proved` (in the project), `mathlib` (at the pin), `missing` (neither).
Cost bases are labelled: `[analogy]` = by analogy to completed briefs,
`[lit]` = literature page-count/difficulty estimate, and say which. **No node
is left unknown** — where resolution is limited by access, the node says what
blocks it.

| node | statement | status | class | cost estimate (basis) |
|---|---|---|---|---|
| G1 | additive large sieve, relaxed constants | **proved** (Brief 50) | — | done |
| G2 | composite-modulus Gauss norm, elementary route | missing — costed sub-deliverable | finite algebra | small: 150–300 lines `[analogy: GallagherChain]` |
| G3 | conductor-reorganization bookkeeping | missing — costed | finite algebra | small: ~100 lines `[analogy]` |
| G4 | additive→character transfer (LS3.16/17 shape) | missing — route fully designed in §2 | finite algebra | small-medium: one brief-scale workstream `[analogy: Brief 50 was 4 modules for the analytic core; this is finite-sum manipulation throughout]` |
| G5 | character large sieve, relaxed constants | = G1+G2+G4 assembled | finite algebra | sum of the above |
| G6 | coprime-form / variance-form large sieve packaging for BV use | missing | finite algebra over G5 | small `[analogy]` — repackaging, no new content |
| G7 | canonical sharp additive sieve `N + Q²` (and hence sharp character form) | **open item** — must not be obscured by the proved relaxed form | Montgomery–Vaughan generalized Hilbert inequality: matrix operator-norm estimates (Jameson LS1.3–1.6, MV1973); Selberg's harmonic-analysis alternative noted by Jameson as "considerably harder" | medium-large: a different machinery class (finite-dimensional operator norms) `[lit: Jameson devotes ~10 pp to the MV route]`; **not required downstream** — the relaxed constant propagates verbatim (Brief-50 audit §2.2/§6) |
| G8 | Vaughan's identity for the instance | missing | elementary (finite algebra of arithmetic functions) | small-medium `[analogy: arithmetic-function manipulation is well-developed in mathlib]` |
| G9 | type-II bilinear estimate (Harper 7.4 shape) | missing | class (i) — consumes G5/G6 | medium `[lit: the proof is one dense page in Harper + the omitted Theorem 7.2 internals]` |
| G10 | type-I / BV assembly (Harper 7.1 shape) | missing | class (i) | medium-large: the dyadic assembly is the bulk `[lit: several pages in Harper]` |
| G11 | Siegel–Walfisz | missing | class (iii) mathematics — zero-free regions + Siegel's theorem | **large — the dominant single node** `[lit: a full chapter of Davenport]`; and **ineffective even when done** (§5.3) |
| G12 | zero-free regions for Dirichlet L-functions | missing (pin has line-of-convergence nonvanishing only) | class (iii) | large `[lit]`; prerequisite of G11 |
| G13 | well-factorable gluing | missing | finite bookkeeping | small `[analogy]` |
| G14 | `wellFactorableBV_obligation` discharge | = G9+G10+G11+G13 assembled | class (i) given G11 | sum of the above |
| G15 | `almostPrimeDistribution_obligation` discharge | same machinery as G14, type-II in kind | class (i) | medium — reuses G9/G13 `[analogy]` |
| G16 | `nonConcentration_obligation` discharge | missing | elementary + PNT-scale | small-medium `[analogy: the project has strong Mertens-type infrastructure from Briefs 44–47]` |
| G17 | IK Theorem 17.4 fidelity check | **access-blocked** (paywalled) — resolution needs the book; the indirect evidence (MS's own description + Harper's open equivalent) is recorded in §4.3 | — | blocked on library access, not on mathematics |

The chain to the critical obligation is G1→(G2,G4)→G5→G6→G9→G14, with
G8→G10→G14, G11←G12 feeding G10 and G9's small-modulus hypothesis, and G13 the
finite glue. The L3 sieve machine (the well-factorable linear sieve itself —
Iwaniec 1980 Theorem 1, whose proof is **combinatorial sieve iteration**,
verified from the scan: the `W±` identities — no analytic input) sits
downstream of G14 and is documented in `docs/sg_l3_transformation.md`; it is
not re-audited here.

## 6. The decision document

This section prices the options the audit reveals. It advocates none: the
decision belongs to the project owner. Cost units are calibrated against the
project's own history — one "brief-scale workstream" is the size of a Brief-50
module chain (roughly 300–800 lines of dense Lean plus its audit). Every cost
below is uncertain in the usual way; the *shape* of the pricing — what is
small, what is large, and where the wall is — is the reliable content.

### Option A — formalize the character transfer (nodes G2, G3, G4, G5)

*Content*: the elementary Gauss-norm derivation (finite Fourier computation,
all ingredients at the pin), the conductor bookkeeping if wanted, and the
transfer itself — enlargement plus orthogonality plus verbatim application of
the proved additive theorem.

*Cost*: small. One brief-scale workstream, possibly less. The audit verified
every ingredient's presence at the pin; the work is finite-sum manipulation of
exactly the density the project has repeatedly done (Brief 50's modules). No
new mathematics, no analytic input, no dependency risk. The relaxed constant
`πN + Q²` transfers losslessly.

*Value*: completes the large-sieve layer as a self-contained artifact — the
form the literature actually consumes. **Honest negative**: by itself it
advances no distribution claim whatsoever; it is infrastructure whose only
consumer is the bilinear machinery of Option B.

### Option B — the bilinear/Bombieri–Vinogradov machinery (G6, G8, G9, G10, G13)

*Content*: the coprime-form large sieve packaging, Vaughan's identity, the
type-II bilinear estimate (Harper 7.4), the type-I/BV assembly (Harper 7.1),
the well-factorable gluing.

*Cost*: large but bounded — a multi-brief program of perhaps four to eight
brief-scale workstreams on the evidence of the literature's page count and the
project's historical velocity. The mathematics is all class (i): no spectral
input, no zero-density input, no dispersion needed. The hardest single piece
is likely the type-II estimate (Cauchy–Schwarz inside the character sieve with
the kernel analysis Harper compresses), not any conceptual wall.

*Dependency*: **this option does not include Siegel–Walfisz** — see the wall
below. Options A+B without the wall produce the full conditional machinery:
every leaf of the Chen chain discharged *except* the small-modulus input.

### The wall — Siegel–Walfisz (G12, G11), and its exact location

The class-(iii) wall appears at **exactly one point**: the small-modulus
equidistribution input — the scale `R` in Harper's Proposition 7.4 hypothesis
and the `R = log^C x` invocation in the Bombieri–Vinogradov assembly. That is
the precise location. Everything upstream of it is class (i); nothing else in
the chain is class (iii).

*Cost of breaching it*: zero-free regions for Dirichlet L-functions (absent
from the pin — the pin has nonvanishing *on* the line `re s = 1` only), then
quantitative distribution in progressions, then Siegel's theorem for the
exceptional modulus. The pin unusually *does* have the analytic continuation
and functional equation of the L-functions — the deepest infrastructure —
but the remaining distance is still the largest single cost in this entire
document: plausibly exceeding Options A+B combined. Basis: literature scale
(a full chapter of Davenport plus the class-number-flavoured exceptional-zero
theory) and the absence of every intermediate in the pin.

*The kind problem, independent of cost*: even completely formalized,
Siegel–Walfisz is **ineffective** — the literature cannot compute its
constants. A Chen-type endpoint built on it would carry a non-effective
threshold "for all sufficiently large `x`", permanently. This is not a
formalization failure; it is the state of mathematics. The project's
explicit-threshold discipline, maintained across every brief so far, ends at
exactly this wall. (The Brun side is untouched — it never consumes
Siegel–Walfisz.)

### Option C — the sharp large sieve (G7)

*Content*: the canonical `N + Q²` additive form via the Montgomery–Vaughan
generalized Hilbert inequality — finite-dimensional operator-norm machinery,
a *different* cost class from the Gallagher calculus route the project used.

*Cost*: medium — one or two brief-scale workstreams; self-contained; Jameson
documents the route in about ten pages including the slack intermediate
constant `2/√3` that the full MV argument removes.

*Value*: the sharp constant, satisfying as mathematics. **Not required
downstream**: the relaxed constant propagates through the transfer and is
absorbed in every application (Brief-50 audit §2.2 evidence, unchanged by
anything in this audit). Decision-relevant note: the transfer preserves
whatever constant the additive input carries, so completing Option A first
does not preclude upgrading later — the character form would improve for free.

### Option D — stop at the large sieve and redirect

*Content*: declare the large-sieve layer complete at the relaxed constant
(already proved) and redirect effort to where the project's explicitness
discipline survives — the Brun-sieve side, the group-theoretic core, or
consolidation.

*Honest pricing*: the cost is the abandonment of the Chen-chain completion as
a goal. What would be abandoned is, on this audit's evidence, a multi-brief
class-(i) program (Options A+B) feeding an endpoint that — even at total
success — is non-effective because of the wall. The audit does not price the
value of the endpoint itself; that is the owner's call. What the audit does
establish: **there is no hidden wall before the visible one** — the path to
the wall is exactly as long as it appears, no longer.

### The pricing table

| option | cost | class wall | effectivity of outcome |
|---|---|---|---|
| A — transfer | small (~1 workstream) | none — finite algebra | fully explicit |
| B — bilinear/BV | large (4–8 workstreams) | none — class (i) throughout | fully explicit *as conditional machinery* |
| wall — SW | largest single item | class (iii), at the small-modulus input exactly | **ineffective even when complete** |
| C — sharp sieve | medium (1–2 workstreams) | none | fully explicit; optional upgrade |
| D — redirect | the endpoint itself | — | preserves the explicit-only track record |


## 7. The construction plan (Brief 52, Workstream 1 — fixed before proof work)

*Added in Brief 52. This section fixes the four decisions the brief requires
before any proof Lean is written. Every measurement below was made at the pin
by compilation probe (`tmp/probe52a.lean`, `tmp/probe52b.lean`), not memory.*

### 7.1 The frozen statements are well-formed and true as written

**The `Fintype` diagnosis.** `Finset.univ : Finset (DirichletCharacter ℂ q)`
in the frozen obligations elaborates with `DirichletCharacter.fintype`, which
is **noncomputable** (the probe's executable `example` fails compilation for
exactly this reason: "depends on 'DirichletCharacter.fintype', which is
'noncomputable'"). This is immaterial for the obligations, which are `Prop`s
with no computational content; and `Finset.univ` is unambiguous regardless,
because `Fintype α` is a subsingleton — any two instances yield the same
`univ` by `Subsingleton.elim`. No amendment needed.

**Edge cases.** At `q = 1`: `ZMod 1` has a single element, which is a unit;
`Nat.totient 1 = 1`, so the weight `q/φ(q)` is `1`; the trivial character mod
`1` is primitive and is the unique character, so `Σ*` is a single term
`‖T(χ₀)‖² = ‖Σ aₙ‖²`. On the additive side at `q = 1`: `range 1 = {0}` and
`Nat.Coprime 0 1` holds, so the `h`-sum is the single term `h = 0`, at which
`e(0·n/1) = 1` — the same quantity `‖Σ aₙ‖²`. The per-modulus inequality of
WS3 is therefore an **equality** at `q = 1`; nothing degenerate. Small `N`:
the chain never uses `1 ≤ N` beyond what the additive theorem itself uses,
and the additive theorem is proved with exactly those hypotheses — no new
edge case arises. `Nat.totient` weights: `φ(q) ≥ 1` for `q ≥ 1`, so the
division by `φ(q)` in the per-modulus step is always legitimate; the
enlargement step is termwise-nonnegative reals. **Verdict: both frozen
statements are true as written** — they are Jameson's LS3.16/LS3.17 with the
window `Ico M (M+N)` of length `N` (Jameson's `M+1 … M+N` reindexed) and the
project's constants. The transfer direction is consistent with the weight:
LS3.16 rearranged by `q/φ(q)` is exactly the per-modulus inequality of WS3.

### 7.2 The Gauss-norm route: mathlib's theorem, measured

**Decision: use `DirichletCharacter.norm_gaussSum_stdAddChar`** (the default
the brief instructs unless measurement rejects it).

*Measurement.* Probe files differing only in the import
`Mathlib.NumberTheory.LSeries.Nonvanishing` compile in 14.3s (without) and
12.1s (with) — the difference is noise: at this pin mathlib is precompiled,
so the import cost is fixed olean-loading dominated by the transitive closure
both files already share (`Analysis.SpecialFunctions` reaches most of the
same analytic core). There is **no measurable build-time cost**. The
statement applies verbatim: signature confirmed as
`∀ {N : ℕ} {χ : DirichletCharacter ℂ N} [NeZero N], χ.IsPrimitive →
‖gaussSum χ stdAddChar‖ = √↑N` — `ZMod.stdAddChar`, `ZMod N`, `ℂ`,
`NeZero N` exactly as the chain needs, composite moduli included. Primitivity
of the inverse character is `DirichletCharacter.IsPrimitive.inv` (present,
line 413 of `Basic.lean`).

*The architectural cost is real but accepted*: the proof of this theorem
passes through the functional equation of the completed L-function
(`completedLFunction_one_sub`, `rootNumber`). Both routes end at standard
axioms, so the choice is architectural, not logical — and the elementary
finite-Fourier alternative remains costed (150–300 lines, audit §3.1) as a
future replacement if the dependency is ever unwanted. The theorems that
consume the norm will state explicitly, in their docstrings, that the Gauss
norm enters through this import.

### 7.3 The additive-character bridge, stated exactly

**The exponential bridge.** For `h n q : ℕ` with `[NeZero q]`:

```
stdAddChar ((h * n : ℕ) : ZMod q)
    = Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)
```

*Proof route*: `(h*n : ℕ)` cast to `ZMod q` agrees with the integer cast
`((h*n : ℤ) : ZMod q)`; `ZMod.stdAddChar_coe` then gives
`exp (2 * π * I * (h*n) / q)` in complex arithmetic; the project's form is
the exponential of a real-division cast times `I`; the two exponents are the
same complex number by `push_cast` and `ring`, so `exp` of both sides agrees
by congruence. Confirmed against the sources: `stdAddChar_coe` at line 86 of
`CircleAddChar.lean` at the pin.

**The Farey/unit reindexing.** At fixed modulus `q` (`[NeZero q]`), the
passage between the additive theorem's sum over `h ∈ (range q).filter
(Nat.Coprime · q)` and sums over `{x : ZMod q // IsUnit x}` (or the filtered
`Finset.univ` on `ZMod q`) is the bijection `h ↦ (h : ZMod q)` with inverse
`x ↦ x.val`: for `h < q`, `ZMod.val_natCast` gives `val (h : ZMod q) =
h % q = h`; the coprimality match is `ZMod.isUnit_iff_coprime h q` (line 812
of `ZMod/Basic.lean`: `IsUnit (h : ZMod q) ↔ h.Coprime q` — no side
conditions); the reverse direction uses `ZMod.val_lt` (needs `NeZero q`) and
coprimality invariance under `val`. The final-mile glue is `Finset.sum_bij`
with these inverse witnesses.

### 7.4 The full chain, written once with every hypothesis

For `q ≥ 1` (so `NeZero q` is available), `χ` a primitive character mod `q`,
`a : ℕ → ℂ` supported in `Ico M (M+N)`, and `T(χ)`, `S(h/q)` as defined in
the obligations:

1. **Primitive expansion** — for every `n : ℕ` (no coprimality restriction —
   non-units vanish on both sides, which is exactly how
   `gaussSum_mulShift_of_isPrimitive` is stated at the pin):

   `χ (n : ZMod q) * gaussSum χ⁻¹ stdAddChar
       = ∑ h : ZMod q, χ⁻¹ h * stdAddChar ((h * n : ℕ) : ZMod q)`

   from `gaussSum_mulShift_of_isPrimitive` applied to `χ⁻¹` (primitive by
   `IsPrimitive.inv`), expanding the left Gauss sum definitionally and using
   `mulShift_apply : mulShift ψ r x = ψ (r * x)`. The inverse inverse is
   `inv_inv` on the character group.
2. Multiply both sides by `a n`, sum over `n ∈ Ico M (M+N)`, interchange the
   finite sums:

   `gaussSum χ⁻¹ stdAddChar * T(χ)
       = ∑ h : ZMod q, χ⁻¹ h * S_h`

   where `S_h := ∑ n ∈ Ico M (M+N), a n * stdAddChar ((h*n : ℕ) : ZMod q)` —
   which by the bridge of §7.3 is exactly the additive theorem's exponential
   sum at `h/q` for `h < q`.
3. Take squared complex norms. The Gauss norm (§7.2) applied to `χ⁻¹`
   (primitive) gives `‖gaussSum χ⁻¹ stdAddChar‖² = q`; hence

   `q * ‖T(χ)‖² = ‖∑ h : ZMod q, χ⁻¹ h * S_h‖²`.
4. **Orthogonality** — sum the right-hand side over *all* characters
   `χ mod q` (writing `V(χ)` for it): `‖V(χ)‖²` cast into `ℂ` is
   `V(χ) * conj(V(χ))` (`Complex.conj_mul'`); expand both sums as double
   sums over `h h' : ZMod q`, factor, and use `MulChar.star_apply'` —
   `star (χ x) = χ⁻¹ x` pointwise for `χ : MulChar (ZMod q) ℂ` (line 75 of
   `MulChar/Lemmas.lean`, requires only `Finite (ZMod q)ˣ`) — applied to
   `χ⁻¹` with `inv_inv` to rewrite `conj(χ⁻¹ h')` as `χ h'` **for all `h'`
   including non-units**. Then `MulChar.inv_apply'` rewrites `χ⁻¹ h` as
   `χ h⁻¹` (ring inverse), the inner character sum is exactly
   `DirichletCharacter.sum_char_inv_mul_char_eq ℂ _ _` — `φ(q)` if `h = h'`
   (unit `h`), else `0` — and non-unit `h` or `h'` terms vanish throughout
   by `MulChar.map_nonunit`. The double sum collapses to:

   `∑ χ : DirichletCharacter ℂ q, ‖V(χ)‖²
       = φ(q) * ∑ h ∈ univ.filter IsUnit, ‖S_h‖²`  (as reals).
5. **Enlargement** — `∑*_{χ primitive} q‖T(χ)‖² ≤ ∑_{all χ} q‖T(χ)‖²`
   termwise-nonnegative; applying steps 3–4:

   `q * ∑* ‖T(χ)‖² ≤ φ(q) * ∑_{h unit} ‖S_h‖²`

   hence the per-modulus inequality

   `(q/φ(q)) * ∑* ‖T(χ)‖² ≤ ∑_{h coprime, h < q} ‖S(h/q)‖²`

   after division by `φ(q) > 0` and the reindexing of §7.3.
6. Sum over `q ∈ Icc 1 Q` and apply `large_sieve_inequality` /
   `large_sieve_inequality_uniform` verbatim: the right side is exactly the
   additive theorem's Farey sum. Constants transfer losslessly:
   `(Q² + 2π⌊N/2⌋)` primary, `(πN + Q²)` uniform.

**No duality and no Cauchy–Schwarz appear anywhere in this chain** — the
only inequalities are the termwise-nonnegative enlargement (step 5) and the
additive large sieve itself (step 6), consistent with the audit.

## 8. The construction record (Brief 52, Workstreams 2–4 — what was machine-checked)

*Added in Brief 52's freeze. This is the post-facto record of the proof work,
in the style of the Brief-50 audit's §5.*

### 8.1 The obligation register, updated

| Obligation (Brief-51, frozen) | Status after Brief 52 |
|---|---|
| `characterLargeSieve_obligation` | **Theorem** — `characterLargeSieve_holds` (`CharacterTransfer.lean`), verbatim, unconditional |
| `additiveToCharacterTransfer_obligation` | **Theorem** — `additiveToCharacterTransfer_holds`, proved with the additive hypothesis abstract (independent of Brief 50's proof) |
| `conductorReorganization_obligation` | **Theorem** — `conductorReorganization_holds` (`ConductorReorganization.lean`); the spec's fracture clause was not invoked |
| `gaussSumNormPrimitive_obligation` | **Interface discharged by mathlib, not by an elementary proof** — the WS1 decision stood: `DirichletCharacter.norm_gaussSum_stdAddChar` (L-function route) is what the transfer consumes. The obligation statement itself remains an unproved `Prop` as registered; nothing in the chain needs the elementary derivation. Open as registered. |
| `bilinearDistribution_obligation` | **Open** — untouched, as required (later briefs) |
| canonical `largeSieve_obligation` (`N + Q²`, Brief 48) | **Open** — the sharp constant is not needed downstream; Montgomery–Vaughan route registered |

### 8.2 The constants, exact

The character theorem in both forms, as machine-checked:

- **Uniform form** (the frozen obligation):
  `Σ_{q≤Q} (q/φ(q)) Σ*_{χ mod q} ‖T(χ)‖² ≤ (πN + Q²) · Σ ‖aₙ‖²`
- **Primary form** (`characterLargeSieve_primary`):
  the same with `Q² + 2π⌊N/2⌋` — the transfer loses nothing.

### 8.3 Construction notes and deviations

1. **Non-coprime `n`.** No case split was needed anywhere: the primitive
   expansion is an exact identity of finite sums for *every* `n : ℕ` (via
   `gaussSum_mulShift_of_isPrimitive` applied to the inverse character), so the
   coprimality of `n` never enters. The only place units matter is the
   orthogonality step, where non-unit `h` are annihilated by `χ̄(h) = 0` —
   exactly as the audit predicted.
2. **`q = 1`.** Silent throughout — the per-modulus inequality is an equality
   at `q = 1` (see §7.1) and no proof branch mentions it.
3. **The orthogonality expansion** consumed `star_apply'` pointwise and the
   mul-character orthogonality `DirichletCharacter.sum_char_inv_mul_char_eq`
   at ℂ verbatim; the instance picture (`HasEnoughRootsOfUnity ℂ`) resolved
   exactly as the Brief-51 inventory measured.
4. **A layout lesson worth recording**: multi-line nested big-operator terms
   whose continuation lines are followed by an infix operator at shallower
   indentation (the equality of two large sums) mis-parse in the
   `if h : c then … else …` position — the elaborator then reads the
   then-branch as a `Prop`. The fix is parenthesizing the innermost sum
   groups. This cost several compile iterations in WS4; the probe sequence is
   in `tmp/probe52h–52p.lean`.
5. **`push_neg` is gone at the pin** (removed, not just deprecated); small
   arithmetic side-goals are closed by direct `omega` arguments instead.
6. **The keystone for WS4 was already in mathlib**:
   `conductor_changeLevel` — the conductor is invariant under `changeLevel` —
   which is what makes the uniqueness half of the per-modulus bijection short.
   The global identity is induction on `Q` with the per-modulus bijection as
   the increment; the divisor rows are the filtered interval
   (`divisors_eq_filter_Icc`) and the new row collapses by `changeLevel_self`.
7. **`dif_pos`/`dif_neg` are deprecated** in favour of `dite_eq_left`/
   `dite_eq_right` at the pin; the new warnings were fixed in place per
   project policy.
8. No frozen statement was edited. All new declarations are theorems at
   `[propext, Classical.choice, Quot.sound]` — nothing else.

## 9. The re-costing audit (Brief 53, Workstream 1 — fixed before proof work)

*Added in Brief 53. The spec's premise, confirmed below: the Brief-51 costing
of the coprime-form packaging ("small, repackaging, no new content") does not
survive contact with the proof. Every statement below was read at the source
this session; the source list with exact locations is at the end of the
section.*

### 9.1 The literature finding: the proof exists nowhere in the open literature in Harper's exact form

Harper's Theorem 7.2 is stated with its proof **omitted** in his own notes
("it works exactly like the various proofs we have already seen, but
translating from exponentials e(na/q) to so-called Dirichlet characters which
detect the coprimality conditions"). The candidate sources named by the spec
were each opened and read at the specific chapters:

- **Davenport, *Multiplicative Number Theory* (2nd ed.), chapter 27** (read in
  full, `tmp/davenport_ch27_28.txt`): the additive large sieve as a bilinear
  form, Gallagher's method (the very proof machine-checked in Brief 50 — the
  `(sin)²` kernel discussion confirms the audit's constant comparison), and
  Rényi's variance form **at prime moduli only** — `Σ_{p≤Q} pV(p) ≤ (N+3Q²)Z`
  for the counting function. The coprime composite-modulus variance with the
  `(n,q)=1`-restricted mean is **not there**.
- **Montgomery's math775 lecture notes, chapters 19–20** (read in full,
  `tmp/montgomery_ch19.txt`, `tmp/montgomery_ch20.txt`): chapter 19 proves the
  multiplicative (primitive-character) large sieve exactly as machine-checked
  in Brief 52 and relegates the imprimitive character interaction to
  *exercises* (19.4.1 ex. 3 — under a support restriction, not in general);
  chapter 20 proves the Bombieri–Vinogradov mean-value theorem **bypassing
  the variance form entirely** — primitive-character bilinear bounds plus
  Vaughan's identity plus Siegel's theorem. The coprime variance large sieve
  for general sequences is **not there**.
- **A complete modern chapter treatment** (`oussamasegh.github.io/
  Order-and-Chance/read/volume14-primes/4-ch-largesieve.html`, read in full):
  the same architecture — multiplicative sieve (Theorem 4.1), Vaughan, the
  type-II bilinear estimate in **character** form (Proposition 4.4, explicit
  constant `C₈`, Perron-untying proof read in full), BV, and the
  Barban–Davenport–Halberstam variance theorem **for primes**. The BDH proof
  is the one place the imprimitive-character bookkeeping appears in full —
  but it exploits a primes-specific fact (`|ψ(x,χ)−ψ(x,χ*)| ≤ 2ℒ²`) that no
  general sequence satisfies. The general-sequence coprime variance sieve is
  **not there** either.

**The canonical source is Montgomery's *Topics in Multiplicative Number
Theory* (1971), access-blocked.** What the open literature establishes beyond
doubt is the proof's *shape*, because every ingredient appears explicitly
somewhere, and the BDH proof shows the exact bookkeeping pattern. The chain
below is assembled from verified pieces; where a step has no citable
sequence-general source it is flagged **[reconstruction]** — meaning the audit
vouches for the mathematics but not for a literature location.

### 9.2 The proof chain, written out

**Step 1 — the variance identity (exact finite algebra, sequence-general).**
Fix `q`. For `(a,q) = 1` write `Z(q,a) = Σ_{n≡a (q)} aₙ` and
`M_q = (1/φ(q)) Σ_{(n,q)=1} aₙ`; note `Σ_{a∈(Z/q)×} Z(q,a) = φ(q) M_q`
exactly. Fourier inversion on the group of units `(Z/q)×` — the same
orthogonality machine-checked in Brief 52 — gives the exact identity

    Σ_{(a,q)=1} |Z(q,a) − M_q|² = (1/φ(q)) Σ_{χ mod q, χ≠χ₀} |S(χ)|²,
    S(χ) := Σₙ aₙ χ(n).

The principal character is excluded exactly because its coefficient sum is
the mean being subtracted. **Cost: small; the pattern is Brief-52's
`orthogonality_V` machinery transposed.** Nothing imprimitive here yet: the
identity holds for all characters of the modulus.

**Step 2 — the imprimitive reduction [reconstruction, pattern verified in
the BDH proof].** Group the non-principal characters of all moduli `q ≤ Q` by
conductor: each is induced by a unique primitive `χ* mod d`, `d ∣ q`, `d ≥ 2`
— this regrouping is machine-checked (`conductorReorganization_holds`,
Brief 52). The induced character satisfies `χ(n) = χ*(n)·1[(n,q)=1]`, so

    S(χ) = Σ_{(n,q)=1} aₙ χ*(n) = Σ_{e∣q} μ(e) χ*(e) Tₑ(χ*),
    Tₑ(χ*) := Σ_{m : em ∈ (M, M+N]} a_{em} χ*(m),

by the exact Möbius expansion `1[(n,q)=1] = Σ_{e∣(n,q)} μ(e)` and the
multiplicativity `χ*(em) = χ*(e)χ*(m)`. **This step is what the primes case
never needs** (there `|ψ(x,χ)−ψ(x,χ*)| ≤ 2ℒ²` trivially) and is the precise
point where divisor-function losses enter the general-sequence theory. Each
`Tₑ(χ*)` is a primitive-character sum of the diluted sequence `m ↦ a_{em}`
over a window of length `≈ N/e` — the character large sieve applies to it
with no coprimality obstruction.

**Step 3 — the bookkeeping (explicit, elementary).** Cauchy–Schwarz on the
divisor sum, then summation over `q = dk`, `k ≤ Q/d`:

    Σ_{q≤Q} (1/φ(q)) Σ_{χ≠χ₀} |S(χ)|²
      ≤ Σ_{2≤d≤Q} Σ*_{χ* mod d} Σ_{k≤Q/d} (τ(dk)/φ(dk)) Σ_{e∣dk} |Tₑ(χ*)|²

and the arithmetic inputs — all elementary divisor-sum manipulations, read
with proofs in the chapter treatment's Lemma 4.2 — are:

    (L1) Σ_{r≤R} r/φ(r) ≤ eR                        (L2) Σ_{r≤R} 1/φ(r) ≤ e(1+log R)
    (L3) φ(q₁r) ≥ φ(q₁)φ(r)                         (L4) Σ_{m≤N} τ(m)² ≤ N(1+log N)⁴

Rearranging the divisor sum over `e` and applying the character large sieve
at conductor `d` to each `Tₑ` (window `N/e`, coefficient sequence `a_{e·}`)
produces part 1's bracket `Q(Q+N)`; the divisor weights are exactly absorbed
by (L1)–(L4) — this absorption is the content of the classical proof and the
reason no logarithm appears in part 1. **[reconstruction: the exact constant
of part 1 depends on the exact arrangement of this step, which the audit
prices below as the largest single risk.]**

**Step 4 — part 2: small conductors through the equidistribution hypothesis.**
For small `d` (the exact cutoff is `R`-dependent), expand instead

    Tₑ(χ*) = Σ_{c mod d} χ*(c) Σ_{m≡c (d)} a_{em}

and note the inner sum is a residue-class sum of the diluted sequence. The
equidistribution hypothesis bounds each such deviation by
`√((N/e)Σ|a_{em}|²)/R⁴`-shape after re-scaling; since `χ*` is non-principal
the mean cancels exactly. Summing over `c` costs `φ(d) ≤ d`, and the `R⁴`
denominator dominates everything the small-conductor bookkeeping produces —
this is the source of the `√N log³Q/R` term: the `log³` is the divisor
bookkeeping (L4-flavoured), the `1/R` is what remains of `1/R⁴` after the
character-sum expansion costs. **[reconstruction at the exact powers; the
mechanism is verified in the BDH proof's Step 3, where Siegel's theorem
plays the role Harper assigns to the equidistribution hypothesis.]**

**Step 5 — Proposition 7.4.** Harper's sketch (read in full) is complete and
correct in structure: the parametrization `uv ≡ a (q) ⇔ u ≡ h, v ≡ ah⁻¹ (q)`
with `(h,q)=1`, the triangle inequality freeing `u`, Cauchy–Schwarz
separating the variables, Theorem 7.2 part 2 applied to the `v`-sum
(the residue class `a_q h⁻¹` varies over coprime classes as `h` does — a
bijection), dyadic decomposition `q ∈ (Q/2^{j+1}, Q/2^j]` with
`Σ_j (j+2)-type` weights producing the extra logarithm, and part 1 applied to
the `u`-sum after splitting `|u|`-deviation into mean-plus-deviation. The
`Σ 1/φ(q) ≪ log` input is (L2). Every step is elementary given parts 1–2 —
**but the stronger bound requires part 2 in exactly the form stated**, as
Harper's own parenthetical admits.

### 9.3 The frozen statement: well-formed and true as written, with one documented weakening

`bilinearDistribution_obligation` (`CharacterObligations.lean`, bit-identical
since Brief 51) was checked against Harper's Proposition 7.4 line by line:

- **The equidistribution hypothesis** matches verbatim: deviation in coprime
  classes `≤ √(V·Σ‖βv‖²)/R⁴` for all `(a,r)=1`, `r ≤ Q`.
- **The deviation** matches verbatim: convolution over `uv ≡ a (q)` minus the
  coprimality-restricted mean `φ(q)⁻¹`.
- **The left side** matches verbatim: sum over `q ≤ Q` of the *maximum* over
  coprime classes, in finset-max form. Edge cases: at `q = 1`,
  `range 1 = {0}` and `Nat.Coprime 0 1` holds, so the image is nonempty and
  the `max.getD 0` default never fires for `1 ≤ q`; for `U = 0` or `V = 0`
  the intervals are empty, every deviation vanishes, and the inequality is
  `0 ≤ C₁Q` — true. `Real.log 0 = 0` and `Real.log 1 = 0` produce no
  negative or divergent terms anywhere (every occurrence is multiplied out
  of nonnegativity-critical positions). **Well-formed.**
- **The bracket, compared honestly**: the frozen third term is
  `C₃·√(UV)·log³Q/√R`, while Harper's is `√(UV·log³Q/R) =
  √(UV)·(log Q)^{3/2}/√R`. The frozen form is larger — hence a *weaker*
  claim — exactly when `log Q ≥ 1`, and smaller when `log Q < 1` (i.e.
  `Q = 1, 2`). At those two moduli counts the left side is bounded trivially
  (the total is at most `Q` residue-class deviations, each
  `≤ √(UV)·‖α‖‖β‖` by Cauchy–Schwarz), so the existential constants absorb
  all small `Q`. **Verdict: the frozen statement is true as written** — it
  follows from the literature statement plus trivial small-moduli bounds —
  and it suffices downstream, because the loss is purely logarithmic in a
  term already carrying `log³`. No finding, no amendment.
- **The constants `C₁, C₂, C₃` are existential** — the obligation does not
  fix them; exhibiting them is part of the discharge, exactly as the
  interface intends.

### 9.4 The sharp-constant separation, confirmed from the proof

Read at the actual proof chain of §9.2: the character large sieve enters
**only** as a black-box inequality applied to (i) the diluted sequences
`m ↦ a_{em}` in Step 3 and (ii) the `v`-sum in Proposition 7.4's dyadic
decomposition. In every application the constant — whether `N + Q²`,
`πN + Q²` or anything of the same shape — passes into the final bracket
**verbatim and uninspected**: there is no step that compares the constant
against another term, no induction on it, no optimization that would notice
the difference. The remaining steps are exact finite algebra (variance
identity, Möbius expansion, orthogonality) or `≪`-type bookkeeping (the
divisor sums L1–L4, the dyadic summation) whose own constants dominate.
**Conclusion: no step consumes the sharp constant — the Brief-50 audit's
§2.2 expectation is now confirmed against the actual proof, not repeated
from the literature.** The canonical `largeSieve_obligation` remains an
open, separate item (G7), unpursued here.

### 9.5 The re-costed graph, honestly

The Brief-51 costing of G6 ("small, repackaging") is **wrong** and is
corrected here. The work, in dependency order with honest line estimates at
this project's demonstrated pace:

| piece | content | estimate | new mathlib needs |
|---|---|---|---|
| C1 | variance identity (exact, units-group Parseval with mean subtraction) | 150–250 lines | none beyond Brief-52's pattern |
| C2 | Möbius coprimality expansion + dilation multiplicativity `χ*(em) = χ*(e)χ*(m)` + divisor reorganization of `Tₑ` | 200–350 lines | `Nat` Möbius inversion (inventory needed), `ArithmeticFunction` infrastructure |
| C3 | arithmetic inputs: `φ(q₁r) ≥ φ(q₁)φ(r)` (L3, small), `Σ r/φ(r) ≤ eR` and `Σ 1/φ(r) ≤ e(1+log R)` (L1/L2, divisor-sum swapping + Euler-product constant), `Σ τ² ≤ N(1+log N)⁴` (L4, divisor convolution) | 600–1000 lines | `ArithmeticFunction` sigma/tau API, `Real.exp`/`log` elementary bounds — **the largest single block of genuinely new mathematics** |
| C4 | coprime sieve part 1 assembly: conductor grouping (have it), Cauchy on divisor sums, rearrangement, absorption | 300–500 lines | dyadic/monotone rearrangement glue |
| C5 | part 2: residue-class expansion of `Tₑ` at small conductors, mean cancellation for non-principal `χ*`, the `R⁴`-absorption | 250–450 lines | finite algebra; no new input |
| C6 | Proposition 7.4: the `(h, ah⁻¹)` parametrization bijection, triangle/CS decomposition, dyadic summation, the frozen max-form statement | 400–600 lines | `Finset` maxAPI, bijection bookkeeping |

**Total: 1900–3100 lines of difficult Lean — three to five brief-scale
workstreams, with C3 the dominant risk.** The end-state IS reachable —
nothing in the chain is beyond class-(i) mathematics and every ingredient
either exists at the pin or is elementary divisor-sum manipulation — but it
is not one small brief, and the fracture ladder of §9.6 is load-bearing.
Revised costing of the remaining Option-B nodes, updated: G8 (Vaughan)
unpriced here but unaffected; G9's consumption — the bilinear estimate is
exactly Harper's 7.4 as frozen; G10/G13 unchanged; the Siegel–Walfisz wall
unchanged.

### 9.6 The fracture ladder, fixed in advance

- **Rung (a)** — Theorem 7.2 part 1 alone: the coprime variance sieve at the
  `Q(Q+N)` bracket. Yields only the weak bilinear bound (Harper's
  parenthetical: BV only up to a small power of `x`) — insufficient for the
  Chen level. **Infrastructure, not the goal.**
- **Rung (b)** — plus part 2: the coprime sieve with the `log³Q/R` saving
  under the equidistribution hypothesis. The first rung at which the
  Chen-relevant strength exists.
- **Rung (c)** — plus Proposition 7.4: the frozen
  `bilinearDistribution_obligation` discharged. The brief's end-state.

**Expectation stated in advance**: rung (a) is the most mechanically
treacherous per line (C3's divisor sums) but the most certain in
mathematical content; (b) is finite algebra once (a) exists; (c) is
bookkeeping once (b) exists. The dominant risk is concentrated in C3. If C3
stalls irrecoverably, the deliverable is C1+C2 and the audit — the fracture
leaves the project exactly here, with the coprime reduction machine-checked
but no sieve.

### 9.7 Source list (every item opened and read at the statements this session)

1. Harper, *Elementary methods in analytic number theory*, notes 2
   (`tmp/harper2.txt`): Theorem 7.2 statement and omission note, Remark 7.3,
   Proposition 7.4 statement and sketch proof, Remark 7.5 — lines 761–960.
2. Davenport, *Multiplicative Number Theory* 2nd ed., chapter 27
   (`tmp/davenport_ch27_28.txt`, full chapter): bilinear-form large sieve,
   Gallagher's method, Rényi's prime-modulus variance — the coprime form
   absent.
3. Montgomery, math775 notes chapters 19–20 (`tmp/montgomery_ch19.txt`,
   `tmp/montgomery_ch20.txt`, both full): the multiplicative sieve as
   machine-checked, the imprimitive interaction as exercises, BV bypassing
   the variance form.
4. *Order and Chance — the primes*, chapter "The large sieve and
   Bombieri–Vinogradov" (`tmp/ls_bv_chapter.txt`, full): Theorem 4.1
   (multiplicative sieve), Lemma 4.2 (the explicit divisor/totient quartet,
   with proof), Proposition 4.4 (character-form bilinear estimate, full
   Perron-untying proof), Lemma 4.6 (Siegel-strength small moduli), the BDH
   proof (the imprimitive bookkeeping pattern, Steps 1–4, read in full).
5. Montgomery–Vaughan, *The large sieve* (Mathematika 1973, first pages):
   the sharp-constant context for G7 — not consumed here.

### 9.8 The construction record (Brief 53, Workstream 2 — what was machine-checked, and where the fracture landed)

*Added at the WS2 close. This section is the exact state of the project at
the fracture; the next brief starts here.*

**Machine-checked this brief, all at standard axioms, all exact constants**
(`PsiQ2/SophieGermain/LowerBound/CoprimeReduction.lean`):

*The variance identity — C1 complete, in classical consumable form.*

- `moebius_divisor_sum_int` / `moebius_divisor_sum_complex`: the divisor-sum
  Möbius detector `Σ_{d|m} μ(d) = 1[m = 1]`.
- `moebius_coprime_detector`: `Σ_{e|(n,q)} μ(e) = 1[(n,q) = 1]` in operational
  filter form (requires `1 ≤ q`).
- `classSumZ` / `characterSum_eq_sum_classes`: regrouping `S(χ) = Σ_x χ(x)Z'(x)`.
- `character_expansion_at_unit`: `φZ'(x) = Σ_χ χ⁻¹(x)S(χ)` exact at units,
  via Brief-52's `inner_char_sum`.
- `characterSum_one_eq` / `characterSum_one_eq_coprime_nat`: the principal
  character extracts the coprime sum.
- `deviation_expansion` / `scaled_deviation_expansion`: the non-principal
  expansion of the scaled deviation.
- `sum_character_points`: first orthogonality over points, from mathlib's
  finite-ring character sums (`sum_eq_zero_of_ne_one`,
  `sum_one_eq_card_units`, `ZMod.card_units_eq_totient`).
- `variance_parseval_complex`: the dual Parseval,
  `Σ_{x unit} ‖φZ'(x) − S(1)‖² = φ·Σ_{χ≠1} ‖S(χ)‖²` in ℂ.
- `variance_identity_real`: unscaled and real-valued,
  `φ(q)·Σ_{x unit} ‖Z'(x) − M‖² = Σ_{χ≠1} ‖S(χ)‖²`.
- `units_filter_eq_image_coprime` / `sum_units_eq_sum_coprime_range`: the
  reindexing of unit sums as coprime-natural sums.
- `classSumNat` / `classSumZ_natCast`: the congruence bridge.
- **`variance_identity_coprime_classes`: the classical form —
  `φ(q)·Σ_{a coprime, a < q} ‖Z(q,a) − M_q‖² = Σ_{χ≠χ₀} ‖S(χ)‖²` — exactly
  the literature's variance identity.**

*The imprimitive reduction — C2 complete.*

- `changeLevel_apply_coprime_nat`: induced characters agree with their
  primitive inducer at coprime naturals.
- `changeLevel_apply_eq_primitive_mul_detector`: the exact pointwise
  decomposition `χ(n) = χ₀(n)·1[(n,q)=1]` in Möbius form.
- `window_filter_dvd_eq_image` / `dilatedCharacterSum`: the dilation
  machinery.
- `characterSum_changeLevel_expansion`:
  `S(χ) = Σ_{e|q} μ(e)χ₀(e)Tₑ(χ₀)` — exact.
- `norm_sq_characterSum_changeLevel_le`:
  `‖S(χ)‖² ≤ card(q.divisors)·Σ_{e|q} ‖Tₑ(χ₀)‖²` — the triangle inequality
  plus counting Cauchy–Schwarz, weights absorbed pointwise.

**What is NOT machine-checked — the fracture inventory, in dependency order.**

1. **C3 — the arithmetic inputs (the dominant risk, unchanged from the
   audit).** `Σ_{r≤R} r/φ(r) ≤ eR`, `Σ_{r≤R} 1/φ(r) ≤ e(1+log R)`,
   `Σ τ² ≤ N(1+log N)⁴`, `φ(q₁r) ≥ φ(q₁)φ(r)`. None of these exists at the
   pin in usable form; each is a divisor-sum manipulation of hundreds of
   lines. This is the exact point the fracture ladder predicted.
2. **C4 — the per-modulus and global assembly of part 1.** The pieces now
   exist: the conductor reorganization (Brief 52), the variance identity
   (C1), the per-character inequality (C2). The missing connective tissue:
   summing the per-character inequality over non-principal characters via
   the conductor grouping, distributing the divisor weights, applying the
   character large sieve to each dilated sequence `Tₑ(χ₀)` — note each `Tₑ`
   is a primitive-character sum of the diluted sequence `m ↦ a_{em}` over a
   window of length `≤ N/e + 1`, so `characterLargeSieve_primary` applies to
   it directly — and the absorption step consuming C3.
3. **C5 — part 2 under the equidistribution hypothesis.** Untouched.
4. **C6 — Proposition 7.4.** Untouched.

**The honest assessment, stated at the fracture.** The audit's pricing
(1900–3100 lines across 3–5 brief-scale workstreams) is confirmed by
contact: C1+C2 cost roughly 500 lines of difficult Lean in this session,
consistent with the 350–600 estimated. C3 remains the dominant risk and is
genuinely new mathematics — there is no shortcut through cruder divisor
bounds, because the absorption is exactly what keeps logarithms out of
part 1's bracket. Rung (a) was not reached; the fracture leaves the project
with the coprime reduction machine-checked and no sieve, precisely the
fallback state the ladder described. The next brief should take C3 alone as
its center of gravity: it is a self-contained body of divisor-sum
formalization with no interaction with the sieve machinery, and C4's
assembly is mechanical once it exists.


## 10. The consumption audit (Brief 54, Workstream 1 — fixed before any proof Lean)

*Written before any proof work of Brief 54. Sources re-read this session:
Harper's notes-2 Theorem 7.2 (re-extracted with layout), the chapter
treatment's Lemma 4.2 with proofs, the BDH proof Steps 2–4 in the same
chapter (the dyadic bookkeeping, read line by line this time), Evertse's
Leiden appendix (the Gallagher transfer and the Vaughan-route BV proof —
confirmed: it bypasses the variance form entirely), Montgomery's math775
ch. 19 (prime-modulus variance only). Montgomery's* Topics *(1971) remains
access-blocked; Harper's proof remains omitted. The arrangement analysis of
§10.2–10.4 is therefore a reconstruction, and it is labelled so.*

### 10.1 The exact C4 target statement, fixed first

The coprime large sieve part 1 this brief aims at, in exact Lean shape:

```
theorem coprime_large_sieve_part1 (N Q M : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (a : ℕ → ℂ) (hsupp : ∀ n, n ∉ Finset.Ico M (M + N) → a n = 0) :
    ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
      ∑ acls ∈ (Finset.range q).filter (fun x => x.Coprime q),
        ‖classSumNat q M N a acls -
          (q.totient : ℂ)⁻¹ * characterSum q M N a 1‖ ^ 2
      ≤ C₁ * Q * (Q + N) * ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2
```

with `C₁` an explicit positive real constant fixed by the arrangement of
§10.2 (the analysis below produces `C₁` built from `e`, `π`, and the dyadic
absorption constant of §10.3 — provisional, tightened or loosened only as
the assembly workstream fixes the arrangement; the *shape* `Q(Q+N)` is
non-negotiable). Notes on the shape decisions:

- **The `φ(q)` weight on the left is deliberate and is exactly what the
  machine-checked `variance_identity_coprime_classes` produces**: summed
  over `q`, the identity's left side *is* the target's left side, with no
  reweighting step. Since `φ(q) ≥ 1` always, this form is strictly stronger
  than Harper's unweighted form term-by-term — Harper's follows by dropping
  the weight. The project proves the stronger statement because it is the
  natural output, not because it is needed.
- **The mean subtracted is `(totient)⁻¹ · characterSum q M N a 1`** — the
  principal-character sum, exactly the literature's
  `φ(q)⁻¹ Σ_{(n,q)=1} aₙ`, since the principal character is the coprimality
  indicator on the window.
- **Edge cases**: at `Q = 1` the only modulus is `q = 1`; the class sum is
  the total sum, the coprime filter is trivial, the deviation is exactly
  zero (one class equals its mean), both sides consistent. `N ≥ 1` is
  required; empty windows make everything zero. These match the machine-
  checked variance identity's behaviour exactly.
- **`C₁` is a uniform constant, not depending on `M, N, Q` or the
  sequence.** No logarithmic factors appear in the target; whether the
  arrangement really closes without them is the subject of §10.2–10.4.

### 10.2 The backward derivation, honestly: where the arrangement is delicate

The assembly chain fixed in §9.2, with the exact loss structure written out
this time. Steps A–C are machine-checked or exact:

- **Step A** (machine-checked, `variance_identity_coprime_classes`):
  the target's left side equals `Σ_{q≤Q} Σ_{χ≠1} ‖S(χ)‖²` exactly.
- **Step B** (machine-checked, `conductorReorganization_holds`, plus a
  small non-principal restriction bookkeeping piece): conductors range over
  `2 ≤ d ≤ Q` (non-principal ⟺ conductor ≥ 2 — needs one small lemma), and
  `Σ_q Σ_{χ≠1} F(χ) = Σ_{2≤d≤Q} Σ*_{χ₀ mod d} Σ_{r≤Q/d} F(changeLevel χ₀)`.
- **Step C** (machine-checked, `norm_sq_characterSum_changeLevel_le`):
  per induced character at modulus `q = dr`,
  `‖S‖² ≤ τ(dr) Σ_{e|dr} ‖Tₑ(χ₀)‖²`.

After A–C:

```
LHS ≤ Σ_{2≤d≤Q} Σ*_{χ₀ mod d} Σ_{r≤Q/d} (τ(dr)/φ(dr)) Σ_{e|dr} ‖Tₑ(χ₀)‖²
```

**The naive rearrangement leaks logarithms, quantitatively.** Isolating per
`(d, χ₀)` and swapping the `e`-sum outward gives weights

```
w(d, e) = Σ_{r ≤ Q/d, e | dr} τ(r)/φ(r)   ≤   (τ(d)/φ(d))·(τ(e')/φ(e'))·Σ_{m} τ(m)/φ(m)
```

after the submultiplicativity splits `τ(dr) ≤ τ(d)τ(r)`, `φ(dr) ≥ φ(d)φ(r)`.
Numerically verified this session (exact sieve computation to `2·10⁵`):
`Σ_{m≤X} τ(m)/φ(m)` grows like `c·(log X)²` (value 215 at `X = 2·10⁵`,
ratio to `log²X` stable at ≈ 1.4), `Σ_{r≤R} r/φ(r) ≈ 1.94·R` (vs the `eR`
bound), `Σ 1/φ(r) ≈ e(1+log R)` shape confirmed, `Σ τ²` far inside
`X(1+logX)⁴`. The chain sums `Σ_{r≤X, L|r} τ(r)/φ(r)` *decrease in `L` but
much slower than `1/L`*. Every arrangement that sums these divisor weights
unconditionally therefore carries a genuine `(log Q)²`-type factor. **This
is a reconstruction finding, not a proof of necessity — but the same
logarithmic weights appear in the additive variance bookkeeping of the
literature, where they are classical.**

**The absorption mechanism, identified**: the logarithms die in the dyadic
decomposition. This is read off the BDH proof's Step 4 verbatim: on the
conductor block `d ∈ (R, 2R]`, the weight factors `(1 + log(Q/d))` and
`1/φ(d)` become `(j+2)/R·(d/φ(d))` with `R = 2^{-j-1}Q`, the character large
sieve applies to the block with `(πNₑ + 4R²)`, and the bookkeeping weights
sum as `Σ_j (j+2)ᵏ/2^j` — *convergent series* (`Σ (j+2)/2^j` finite,
`Σ (j+2)²/2^j` finite) — so the logarithmic bookkeeping factors are absorbed
into explicit constants. In the BDH proof the surviving `log x` comes from
the prime energy `Σ Λ²`, not the bookkeeping; for general sequences there
is no such energy term and the bracket is log-free. The cost: the dyadic
rearrangement couples the conductor blocks to the `e`-dependent windows
`N/e`, and the exact constant propagation is genuinely intricate — this is
the largest single risk of C4, exactly as the Brief-53 audit priced it.

### 10.3 The consumption table (rows = consumption sites; nothing outside it is proved)

Deriving backwards from the arrangement of §10.2:

| row | consumption site | exact estimate needed | uniformity |
|---|---|---|---|
| L3 | splitting `φ(dr)` and `φ(de)`-type products at every weight manipulation | `φ(q₁r) ≥ φ(q₁)φ(r)` for all `q₁, r ≥ 1` | pointwise, exact |
| L1 | bounding `Σ_{r≤R} r/φ(r)` where it appears after the divisor expansion of `r/φ(r)` | `Σ_{r≤R} r/φ(r) ≤ e·R` | all `R ≥ 1`, constant exactly `e` |
| L2 | the per-conductor-block weight `Σ_{r≤Q/d} 1/φ(r)` in the rearranged sum (exactly as in BDH Step 2) | `Σ_{r≤R} 1/φ(r) ≤ e·(1 + log R)` | all `R ≥ 1` |
| L4 | the `τ`-weights after Cauchy–Schwarz separation in the chain sums | `Σ_{m≤N} τ(m)² ≤ N(1+log N)⁴` | all `N ≥ 1` |
| L5 | the dyadic absorption constants | `Σ_{j≤J} (j+2)²/2^j ≤ K` with explicit `K` (finite computation — a crude `K ≤ 26` suffices, exact values computed in the proof) | elementary real series |
| L6 | the chain-sum input `Σ_{m≤X} τ(m)/φ(m)` | derived from L4+L2 by Cauchy–Schwarz or directly multiplicatively: `≤ C₆(1+log X)³` suffices (the cube is absorbable since the dyadic weights `(j+2)³/2^j` still converge) | all `X ≥ 1` |
| L7 | the τ-submultiplicativity and elementary bounds | `τ(mn) ≤ τ(m)τ(n)`, `τ(n) ≤ 2√n`-type | pointwise |

The binding observations: **(i)** L1–L4 are exactly the chapter's Lemma 4.2,
verbatim strengths; L5–L7 are elementary additions the arrangement actually
consumes, not present in the audit's original list — recorded here because
the consumption discipline requires it. **(ii)** No row requires the sharp
large sieve; the character sieve enters afterward as a black box.
**(iii)** The `e`-constant in L1/L2 is Euler's number: the proof bounds
`Π_p(1+1/(p(p-1))) ≤ exp(Σ_{n≥2} 1/(n(n-1))) = e` — telescoping over all
`n ≥ 2`, no analytic input and no use of primality beyond the definition.

### 10.4 The reuse inventory, itemized

**(i) mathlib at the pin.** `Nat.totient` API: the product formula and
coprime multiplicativity — present; `ArithmeticFunction.moebius` and the
convolution infrastructure (`σ`, divisor sums as zeta powers) — present,
inventory-verified in Brief 53 for the Möbius side; `Nat.divisors` sum
machinery — present. **Gap list**: no `r/φ(r) = Σ_{d|r} μ²(d)/φ(d)` (must
be built from the prime-factorization product expansion — moderate), no
`φ(q₁r) ≥ φ(q₁)φ(r)` (small, from the product formula), no
`Σ_{m≤X} 1/m ≤ 1 + log X` in exactly the needed elementary form (mathlib
has harmonic asymptotics; the elementary comparison is a small induction
or integral comparison), no divisor-function square sums anywhere. Nothing
analytic needed.

**(ii) The project's own machinery.** The Briefs 39–42 Selberg-denominator
work: `Σ 6^{ω(d)}` telescoping induction, cop6 chain decompositions —
*structurally different sums* (weights `6^{ω}` over squarefree kernels,
coprimality-to-6 chains); the *techniques* transfer (multiplicative
telescoping over prime factorizations, divisor-chain rearrangement, exact
finite manipulation) but the *results do not* — confirmed per the spec's
safeguard, per-estimate: no Brun/Mertens piece bounds any row of the table
directly. The Brief-45/47 prime-reciprocal inputs are irrelevant here (no
primes in these sums at all — the Euler product in L1's proof is bounded by
telescoping over all `n ≥ 2`, never using primality). **Transfer verdict:
technique yes, results no — each row is proved standalone.**

**(iii) Multiplicative identities machine-checked in the project**: the
Möbius coprimality detector and divisor-swap machinery of Brief 53
(`CoprimeReduction.lean`) transfer directly — the divisor-expansion proof
of L1 is the same pattern. `r/φ(r) = Σ_{d|r} μ²(d)/φ(d)` is the cheap
direct shape — its proof is multiplicative finite algebra exactly parallel
to the Brief-53 detector chain.

### 10.5 The re-estimate, honest

- **L3**: 30–80 lines (product-formula comparison). **L1/L2**: 250–450
  lines together (the divisor expansion `r/φ(r) = Σ_{k|r} μ²/φ(k)` is the
  bulk — multiplicative finite algebra over `Nat.factorization`; then the
  divisor swap, the Euler-product majorization by telescoping, and the
  harmonic comparison). **L4**: 150–300 lines (`τ² ≤ τ₄` pointwise via the
  divisor-pair injection, the four-fold harmonic product bound).
  **L5**: 50–100 lines (finite real series, explicit constant).
  **L6**: 80–150 lines (Cauchy–Schwarz composition of L2/L4, or direct).
  **L7**: 50–100 lines. **Total C3: 600–1200 lines** — consistent with the
  Brief-53 audit's 600–1000 plus the newly-exposed rows.
- **C4 (assembly)**: the dyadic absorption arrangement is reconstructible
  but the exact constant propagation through conductor blocks coupled to
  `e`-dependent windows is the most intricate finite bookkeeping the project
  has attempted — realistically 500–900 lines, and it needs the
  non-principal-conductor restriction lemma and several rearrangement glue
  pieces beyond the table.
- **Verdict**: C3 alone is a full brief-scale workstream; C3+C4 is at the
  outer edge of one brief. **The decision recorded here: proceed with C3
  in WS2 in dependency order; the WS3 entry gate is applied literally —
  assembly begins only if every row is proved at strength, and if the
  arrangement does not close, the deliverable is the audit, the proved
  rows, and the exact remaining gap, per the spec's fracture rule.** This
  is the honest reading, not a workaround: the rows are consumed by any
  correct assembly, including a future one, regardless of how the dyadic
  constants land.

---

## §11 Obligation-register update (Brief 54, after WS2)

**The consumption table of §10.3 is discharged in full.** Every row is a
proved theorem of `PsiQ2/SophieGermain/LowerBound/DivisorArithmetic.lean`,
at exactly the strength fixed, all at standard axioms:

- L1 `sum_div_totient_le_exp_mul` — `Σ_{r≤R} r/φ(r) ≤ e·R`, constant exactly `e`.
- L2 `sum_inv_totient_le_exp_mul_one_add_log` — `Σ_{r≤R} 1/φ(r) ≤ e(1+log R)`.
- L3 `Nat.totient_super_multiplicative` — mathlib, as inventoried.
- L4 `sum_tau_sq_le` — `Σ_{m≤N} τ(m)² ≤ N(1+log N)⁴`, by the cheaper
  submultiplicativity route (no τ₄ machinery).
- L5 `dyadic_series_exact` / `dyadic_series_le_26` — exact closed form
  `22 − (J²+8J+18)/2^J`; absorption constants bounded by 22.
- L6 `sum_tau_div_totient_le` — `Σ_{m≤X} τ(m)/φ(m) ≤ e(1+log X)³` by the
  sanctioned direct multiplicative route.
- L7 `tau_mul_le` — pointwise submultiplicativity.

**Open, unchanged:** the coprime large sieve part 1 — the WS3 entry
condition now holds; the dyadic-absorption assembly of §10.2 (costed at
500–900 lines) is the sole remaining gap before it and the immediate next
workstream. The type-II estimate (`bilinearDistribution_obligation`), the
canonical sharp sieve `N + Q²`, Siegel–Walfisz, and everything downstream
remain exactly as registered in §9. Nothing distributional is proved.

---

## §12 The dyadic-absorption assembly — WS1 derivation and the obstruction analysis (Brief 55)

**Status: derivation attempted in full; the arrangement does not close at the
`Q(Q+N)` shape with the machinery currently visible. This section records the
exact chain, the precise point of failure with numerical evidence, and what
closure would cost. Per the spec's fracture rule, no logarithm-bearing
weakening is or will be formalized.**

### §12.1 The normalization, resolved

The Brief-55 target weights the coprime class variance by `q.totient` — the
`φ(q)` weight, not Harper's `q` weight. This resolves the ambiguity flagged at
the brief's opening in the favorable direction: the machine-checked variance
identity `variance_identity_coprime_classes` (Brief 53) is exactly

```
φ(q)·Σ_{(a,q)=1} ‖Z(q,a) − M_q‖² = Σ_{χ≠χ₀ mod q} ‖S(χ)‖²
```

so summing over `q ≤ Q` converts the target's left side into the **unweighted**
character sum `Λ := Σ_{q≤Q} Σ_{χ≠1} ‖S(χ)‖²` with zero loss and zero extra
factors. No `q/φ` weight ever appears on the character side. (The `q`-weighted
Harper form would be strictly stronger and is not the target.)

### §12.2 The exact chain after steps A/B/C — the part that is solid

Every step in this subsection is either machine-checked or a finite bookkeeping
identity, with no analytic content:

1. **Conductor reorganization** (`conductorReorganization_holds`, Brief 52),
   plus the bookkeeping lemma that nonprincipal characters have conductor
   `d ≥ 2` (the principal character is the only one induced from modulus 1):

   `Λ = Σ_{d=2}^{Q} Σ*_{χ₀ mod d} Σ_{r ≤ Q/d} ‖S(χ₀^{(dr)})‖²` — exact equality.

2. **Imprimitive expansion** (`characterSum_changeLevel_expansion`, Brief 53):
   `S(χ₀^{(dr)}) = Σ_{e|dr} μ(e)χ₀(e)·Tₑ(χ₀)` where
   `Tₑ(χ₀) = Σ_{m : em ∈ [M,M+N)} a(em)·χ₀(m)` is the dilated primitive sum —
   itself a character sum of the coefficient sequence `b(m) = a(em)` supported
   in an interval of length `≈ N/e`. Terms with `(e,d) > 1` vanish exactly
   (`χ₀(e) = 0`), so the effective range is the divisors of `dr` coprime to
   `d`, a subset of the divisors of `r`.

3. **Divisor-weighted Cauchy–Schwarz.** The machine-checked
   `norm_sq_characterSum_changeLevel_le` gives the lossy form with weight
   `τ(dr)`; the refined form dropping vanishing terms first gives

   `‖S(χ₀^{(dr)})‖² ≤ τ(r)·Σ_{e|r} ‖Tₑ(χ₀)‖²`.

4. **Rearrangement** with `r = ek`:

   `Λ ≤ Σ_{d=2}^Q Σ*_{χ₀} Σ_{e ≤ Q/d} W(d,e)·‖Tₑ(χ₀)‖²`,
   `W(d,e) := Σ_{k ≤ Q/(de)} τ(ek)`.

5. **Chain bound** via `tau_mul_le` (L7) and the τ-harmonic input:
   `W(d,e) ≤ τ(e)·Y(1+log Y)²` with `Y = Q/(de)`.
   *Numerical check (Q=1000, d=2): the chain bound overestimates the true `W`
   by a factor 7–10 uniformly — the chain bound is NOT the obstruction.*

### §12.3 The sieve input and the per-block application

The character large sieve (machine-checked, uniform form):
`Σ_{q≤D} (q/φ(q))Σ*‖S_b(χ)‖² ≤ (πN′ + D²)·Σ‖b‖²` for `b` supported in a window
of length `N′`. Applied per dyadic conductor block `d ∈ (R, 2R]` to the dilated
sequence `b(m) = a(em)` (window `Nₑ ≈ N/e`, mass `Mₑ := Σ_m‖a(em)‖²`), using
`d/φ(d) ≥ 1` to introduce the sieve weight for free:

`Σ_{d∈(R,2R]} Σ*‖Tₑ(χ₀)‖² ≤ (πNₑ + 4R²)·Mₑ`.

### §12.4 The scaling analysis — what closes and what does not

Group by `e` first: `Λ ≤ Σ_{e ≤ Q/2} τ(e)·I(e)` with
`I(e) := Σ_{d=2}^{Q/e} Y_d(1+log Y_d)²·B_d(e)`, `Y_d = Q/(de)`,
`B_d(e) = Σ*_{χ₀ mod d}‖Tₑ‖²`. Dyadic blocks in `d`:

**The Q²-part of the sieve bracket closes.** The weighted block sum
`Σ_s Y_s(1+log Y_s)²·4R_s²` with `Y_s·R_s² = (Q/e)·2^s` is geometrically
dominated by its top block (`2^s ≈ Q/e`), where `Y ≈ 1`; the tail decays as
`2^{-t}` against polynomial `(1+t·log 2)²` growth, converging to an absolute
constant times `(Q/e)²`. Summed over `e`:
`Q²·Σₑ τ(e)/e²·Mₑ = Q²·Σₙ ‖aₙ‖²·Σ_{e|n} τ(e)/e² ≤ ζ(2)²·Q²·Σ‖aₙ‖²`,
since `Σ_{e|n} τ(e)/e² ≤ Π_p (1−p⁻²)^{-2} = ζ(2)²` **uniformly in `n`** —
a clean absolute constant. This half of the bracket is exactly the `Q²` part
of the target `Q(Q+N) = Q² + QN`. **No obstruction here.**

**The N-part leaks — this is the obstruction.** The same computation with the
window term `πNₑ ≈ πN/e` gives, per fixed `e`:

`N-part(e) ≤ c·π·(N/e)·(Q/e)·(1+log(Q/e))²·Mₑ`

for an absolute constant `c`. Summing over `e`:

`Λ_N ≤ cπ·QN·Σₙ‖aₙ‖²·Σ_{e|n, e≤Q/2} τ(e)/e²·(1+log(Q/e))²`.

The inner divisor sum is the crux. **Numerical evidence** (Q = 10⁶, worst-case
primorial `n`): the sum converges in the divisor structure but its value is
≈ 420–424 — against `(1+log Q)² ≈ 219.5`. The `e = 1` channel alone
contributes `(1+log Q)²`, and the total is `≈ 2·(1+log Q)²`, growing
quadratically in `log Q` without bound. Every arrangement variant tested —
per-block sieve application, single-shot sieve at level `Q/e`, max-weight
extraction — hits the same wall: the chain weight `W(d,e)` is genuinely of
size `≈ τ(e)·(Q/de)·log(Q/de)` (numerically confirmed: `W/(Y log Y)` ratios
1.0–3.1), the linear-in-`Y` part is unavoidable because the `r`-multiplicity
is a genuine count (unlike BDH, where the primes shortcut makes all `r`-levels
contribute the *same* primitive sum with only `1/φ(r)` damping), and the
logarithmic factor in the τ-chain sum is genuine, not an artifact of the
chain bound.

**This is exactly the fracture the audit predicted and the spec forbids
accepting**: a termwise rearrangement producing `QN(1+log Q)²·Σ‖aₙ‖²` compiles
in principle but is not Harper's part 1.

### §12.5 Why BDH does not transfer, precisely

In the Barban–Davenport–Halberstam proof (read in full this session, section
4.5 of the chapter treatment), the weight per primitive character is
`(1+log(Q/q₁))/φ(q₁)` — logarithmic in the ratio — for two independent reasons,
both unavailable here:

1. The primes shortcut `|ψ(x,χ) − ψ(x,χ*)| ≤ 2ℒ²` makes every induced
   character at every level `q₁r` contribute the *same* primitive sum — the
   `r`-sum is a pure count damped by `Σ 1/φ(r) ≤ e(1+log·)` — no dilation, no
   divisor expansion, no τ-weights.
2. The variance side there carries `1/φ(q)` per character (no external φ
   weight), so super-multiplicativity `φ(q₁r) ≥ φ(q₁)φ(r)` distributes the
   damping across the levels.

Our target's `φ(q)` weight cancels the `1/φ` damping exactly (§12.1), and the
general-sequence induced sums genuinely differ across levels — the dilation
expansion is unavoidable. The structural mismatch is exact, not a matter of
constant care.

### §12.6 What closure would cost — the open arrangement problem

The obstruction is concentrated in one place: the interaction of (a) the
linear `r`-multiplicity count, (b) the τ-chain weights, and (c) the
dilation-coupled windows, specifically in the N-part of the sieve bracket at
small `e`. Closure at the exact `Q(Q+N)` shape requires an arrangement in
which the small-`e` channels do **not** carry the `(1+log Q)²` factor.
Candidate mechanisms not yet exhausted, in order of promise:

1. **Exploiting coprimality-in-`k` structure**: the effective `e` are coprime
   to `d`; a more precise rearrangement grouping `r` by `g = (r,d)`-type data
   before any CS may redistribute the chain weight.
2. **Not reorganizing small-conductor characters at all**: treating moduli
   `q` with small radical part directly through the additive sieve, reserving
   the primitive expansion for a range where the chain weights are genuinely
   small.
3. **The Gauss-weighted route** (the `μ²(r)` structure visible in the
   Bombieri–Davenport remarks for `P`-free sequences): the vanishing of μ² on
   non-squarefree `r` and the Gauss weight `qμ²(r)/φ(qr)` produce genuinely
   different bookkeeping; whether a general-sequence version exists is open.
4. Montgomery's *Topics* (1971), the canonical source, remains access-blocked;
   the arrangement there is unknown to this project.

None of these is a proved obstruction to closure — but none has closed on
paper this session, and the spec's discipline forbids proceeding to proof Lean
without a closed paper derivation.

### §12.7 Honest status

- Machine-checked and consumed-ready: everything in §12.2 (variance identity,
  reorganization, expansion, refined or unrefined CS), the character sieve at
  both constant forms, all of L1–L7.
- Not closed: the bookkeeping arrangement of §12.4 for the N-part at the exact
  `Q(Q+N)` shape.
- Nothing in this section is a theorem-in-progress; no Lean for the assembly
  has been written. The coprime large sieve part 1 remains unproved.

### §12.8 The bounded-scope attack: outcomes (continuation of the WS1 investigation)

Following the reviewer's direction, the coprimality-in-`k` regrouping was tested
symbolically and numerically. Four decisive findings:

**Finding 1 — the theorem is true at the exact shape.** For every adversarial
sequence family tested (point masses, primorial multiples, coprime indicators,
divisor-weighted, gaussian), the ratio `Λ/(Q(Q+N)Σ‖aₙ‖²)` is stable at 0.02–0.06
across doubling scales. No logarithmic growth exists in the truth.

**Finding 2 — the expansion+CS frame cannot close, structurally.** The τ-chain
sum `Σ_{k≤Y}τ(ek)` has genuine size `~τ(e)·Y·log Y` (numerically confirmed:
ratios 1.0–3.1) — the logarithm is intrinsic to the chain, not an artifact of
the chain bound. One power of log survives any refinement of the estimates.
Since the truth has no logarithm, the correct arrangement cannot pass through
per-level divisor expansions at all. Coprimality-in-`k` regrouping (stripping
`d`-prime factors, refining `τ(r)` to `2^{ω(r⁻)}`) improves constants but does
not reduce the logarithmic power — **option 1 is insufficient as a fix**.

**Finding 3 — pointwise induced-vs-primitive comparison is false.**
Cancellation-breaking sequences achieve single-character ratios
`‖S(χ₀^{(dr)})‖²/‖S(χ₀)‖²` of 29–170×. No pointwise inequality exists. But
**averaged over the primitive characters at fixed conductor, the induced mass
is conserved**: mean ratio 0.5–1.2 across `r` for random sequences. The mass
does not grow — it redistributes.

**Finding 4 — the exact character-free form.** Summing the variance identity
over `q` and applying the conductor-partition Parseval per modulus:

`Λ = Σ_{q≤Q} φ(q)·Σ_{(a,q)=1}|Z(q,a)|² − Σ_{q≤Q}|X_q|²`

The first piece is a pure coprime-class object — characters were only a proof
device. The open arrangement problem is now precisely stated: bound the
coprime-class energy through the additive sieve plus finite bookkeeping,
without the divisor expansion. The obstruction is the Ramanujan off-diagonal
mass in finite Fourier inversion on the units group.

**Answers to the four required questions** (coprimality-in-`k` test):
reordering is exact (yes); it does not reduce the log power (no — Finding 2);
multiplicities cannot be bounded uniformly in `Q` within the expansion frame
(no); the shape is not preserved by that method (no). The test is complete and
negative — but it isolated the exact failure point: the per-level CS step, and
it produced the character-free reformulation that any successful arrangement
must exploit.

---

## §13 The classical proof: acquisition, location, and faithful extraction (Brief 56)

### §13.1 Acquisition record (WS1 item 1)

- **Montgomery–Vaughan, *Multiplicative Number Theory II: Primes and Sieves***
  (Cambridge, 2023–24 draft, freely distributed by the authors):
  downloaded 2026-12-22 from `personal.science.psu.edu/rcv4/Vol2/Vol2.pdf`
  into `tmp/mv_vol2.pdf` (gitignored, not committed — copyright).
- Harper's Part III notes (already in the project): re-extracted Theorem 7.2
  with exact positional layout — see §13.3.

### §13.2 What Montgomery–Vaughan Vol. 2 contains — exact references (WS1 item 2)

Chapter 19 "The Large Sieve" (pp. 159–197):

- **Lemma 19.6 (p. 170)**: the additive variance identity —
  `q·Σ_{h=1}^q |Z(q,h) − Z/q|² = Σ_{a=1}^{q-1} |T(a/q)|²` — exact, all
  classes, uniform mean `Z/q`.
- **Theorem 19.7 (p. 171)**: prime-modulus variance
  `Σ_{p≤Q} p·Σ_h (Z(p,h) − Z/p)² ≤ (N+Q²)Z` — the prime-only version.
- **Exercise 19.2.1.1 (p. 179)**: the all-moduli, ALL-classes variance
  `Σ_{q≤Q} q·Σ_{h=1}^q |Z(q,h) − Z/q|² ≤ (N+Q²)·Σ|cₙ|²`,
  via part (a) `Σ_{q≤Q}Σ_{a=1}^{q-1}|T(a/q)|² ≤ (N+Q²)Σ|cₙ|²`. Note: all
  classes `h`, uniform mean `Z/q` — NOT the coprime-class, coprime-mean form.
- **Lemma 19.15 (p. 185)**: the Gauss-expansion transfer —
  `Σ*χ |S(χ)|² ≤ (q/φ(q))·Σ_{(a,q)=1}|T(a/q)|²` for primitive characters.
- **Theorem 19.16 (p. 186)**: the primitive character large sieve at the
  SHARP constant — `Σ_{q≤Q}(q/φ(q))Σ*χ |S(χ)|² ≤ (N+Q²)Σ|cₙ|²`.
- **Exercise 19.2.1.3 (Montgomery 1968, p. 179)**: the Ramanujan-Möbius
  identity `q·Σ_{(a,q)=1}|T(a/q)|² = Σ_h |Σ_{d|q} μ(q/d)·d·Z(d,h)|²` —
  the exact coprime-frequency energy in terms of Möbius-weighted class sums.

Chapter 20 "Primes in arithmetic progressions III":

- **Theorem 20.12 (p. 228)** and **Theorem 20.14 B-D-H (p. 230)**: the
  Barban–Davenport–Halberstam mean square distribution for PRIMES — the
  proof uses the primes-specific input `ψ(x,χ) ≈ ψ(x,χ*)` (equation 20.19)
  and the `Σ_{q≤Q, d|q} 1/φ(q)` damping — neither transferable to general
  sequences, exactly as documented in §12.5.

**Negative finding, exactly stated**: the coprime-class variance for general
sequences in Harper's Theorem 7.2 part 1 shape (coprime classes,
coprime-restricted mean `X_q/φ(q)`) is **not a theorem of Montgomery–Vaughan
Vol. 2**. The book contains the all-classes variant (Exercise 19.2.1.1) and
the primes-specific coprime version (Theorem 20.12), but the general-sequence
coprime-class form with its proof is not present.

### §13.3 Harper's Theorem 7.2, exact statement (layout-verified)

Re-extracted from the notes PDF with positional layout (page 11 of the
elementary-methods notes):

```
Σ_{q≤Q} q · Σ_{(a,q)=1} | Σ_{n≡a(q)} aₙ − (1/φ(q))·Σ_{(n,q)=1} aₙ |²  ≪  Q(Q+N)·Σ|aₙ|²
```

- **Weight: `q`** — multiplying the squared deviation per modulus (the same
  `q` is visible in part 2's hypothesis where it cannot be a summation index).
  NOT `φ(q)`.
- **Mean: `(1/φ(q))·Σ_{(n,q)=1} aₙ`** — the coprime-restricted mean,
  matching the project's `classSumNat`/`characterSum` formulation exactly.
- **Bracket: `≪ Q(Q+N)`** — an implicit constant, no explicit value claimed.
- **Proof: omitted** — "it works exactly like the various proofs we have
  already seen, but translating from exponentials e(na/q) to so-called
  Dirichlet characters which detect the coprimality conditions."

**Consequence for the project**: the Brief-55 §10.1 target with the `φ(q)`
weight is **mis-fixed relative to Harper's statement** — it is the weaker
form. The `q`-weighted form, converted by the machine-checked variance
identity, gives per modulus `q·Σ_coprime|Z−M|² = (q/φ(q))·Σ_{χ≠1}‖S(χ)‖²`
— a genuinely harder object carrying the unbounded `q/φ(q)` factor.
Part 2's hypothesis (the equidistribution assumption) is also `q`-weighted,
so the type-II machinery consumes the `q`-weighted part 1 — the consumption
evidence is consistent with the `q` weight, not the `φ(q)` weight.

## §13 WS1 continued — the escalation completed, and a structural bombshell

*Acquisition and location record, second half. Every source below was opened
and read at the specific statements cited.*

### §13.4 Sources ruled out, with exact contents

**Montgomery–Vaughan Vol. 2** (`tmp/mv_vol2.pdf`, ch. 19–20): the additive
coprime large sieve `Σ_{q≤Q} Σ*_{a mod q} |T(a/q)|² ≤ (N+Q²)Σ|cₙ|²` is proved
in full (§19.1–19.2, via the spaced-points kernel argument), and the primitive
character sieve `Σ_{q≤Q} (q/φ(q))Σ*|S(χ)|² ≤ (N+Q²)Σ|cₙ|²` is Theorem 19.16
via Gauss sums. The variance treatment (§19.2, Lemma 19.6, Theorem 19.7) is
**prime-modulus only**; the composite-modulus imprimitive bookkeeping is
relegated to exercises (19.2.1.3 gives the Montgomery 1968 Möbius-divisor
identity as an exercise, no proof). **The general-sequence coprime variance
form is not present.** Chapter 20 (§20.4, Theorem 20.12) treats BDH for primes
via the primes shortcut throughout.

**Vaughan's survey** (`tmp/mv_largesieve.pdf`, "5. The Large Sieve") and his
Math 571 slides (`tmp/vaughan_ch5.pdf`, Feb 2025): identical terrain —
additive coprime sieve (Theorem 3, complete proof via Fejér kernel smoothing),
primitive character sieve (Theorem 4), maximal variants for BV. No variance
form for general sequences.

**Koukoulopoulos GSM 203 preliminary version** (`tmp/koukoulopoulos.pdf`,
officially distributed with AMS permission): Chapter 25 frames exactly the
project's problem ("the behaviour of Σ cₙ1[n≡j mod q] as j varies") and
explains precisely why only reduced residues/primitive characters can be
summed (the repetition problem, p. 260). Theorem 25.11 additive large sieve
`≤ (N+1/δ)‖c‖²`, Theorem 25.14 the coprime additive form `≤ (N+Q²)‖c‖²`,
Theorem 25.15 the primitive multiplicative form via Gauss sums and
multiplicative Parseval (eq. 25.25: `(q/φ(q))Σ*|S(χ)|² ≤ Σ*|S+(a/q)|²`).
Theorem 25.16 the arithmetic/sifting form. Chapter 26 (BV) is primes-specific
throughout (Vaughan's identity, type I/II). **The coprime variance form for
general sequences is not present.**

**Harper's notes** (`tmp/harper2.pdf`): Theorem 7.2 stated exactly (see the
weight resolution above), **proof omitted**; references given are Davenport,
Friedlander–Iwaniec *Opera de Cribro*, Iwaniec–Kowalski — none of which, on
the evidence above and below, proves the form either.

**Montgomery 1978 survey** (*The analytic principle of the large sieve*,
Bull. AMS 84(4)): the snippet indexed online shows the same prime-modulus
variance restriction discussion as MV ch. 19; the AMS site is bot-walled but
the content is known to be the ancestor of MV ch. 19.

### §13.5 The structural key — located and read in full

**Harper–Soundararajan 2016** (*Lower bounds for the variance of sequences in
arithmetic progressions*, arXiv:1602.01984, `tmp/hls_variance.pdf`) — a lower
bounds paper, but its §2 contains the exact structural object the project
isolated numerically in Brief 55, fully proved for **general** sequences:

- **Definition (14)**: `H(q;A) := Σ_{(a,q)=1}|A(a/q) − (1/φ(q))Σₙ aₙc_q(n)|²
  = Σ_{(a,q)=1}|A(a/q)|² − (1/φ(q))|Σₙ aₙc_q(n)|²` — the variance of the
  additive exponential sums at coprime points, where `c_q` is Ramanujan's sum.
- **Proposition 4** (proved in full, self-contained, ~1 page):
  `qV(q;A) = Σ_{d|q} H(d;A)`, equivalently `H(q;A) = Σ_{d|q} dV(d;A)μ(q/d)`
  — variance at level q is the divisor-lattice sum of coprime additive
  energies; the proof is the Ramanujan orthogonality identity of their Lemma 1
  plus finite rearrangement. No characters anywhere.
- **The crucial literature acknowledgment** (p. 4): earlier character-based
  arguments connecting variance to exponential sums "**can only be made to
  work (straightforwardly) when aₙ = Λ(n) or for other sequences without small
  prime factors**". This confirms in print the project's Brief-55 central
  finding: the character/dilation route is structurally blocked for general
  sequences, and the correct frame is the character-free additive one.

Note carefully: their `V(q;A)` is the fully h-stratified variance (sum over
`h|q`, `(a,q)=h`); the coprime piece is the `h=1` part.

### §13.6 The bombshell: Harper's part 1 is elementary

While re-verifying the exact statement for the extraction, the following was
discovered and then verified both algebraically and numerically.

**Claim.** Harper's Theorem 7.2 part 1 — the exact `q`-weighted statement
extracted above — is provable in five lines with **constant 1** and no sieve
content whatsoever:

```
Σ_{q≤Q} q·Σ_{(a,q)=1} |Z(q,a) − M_q|²  ≤  Q(Q+N)·Σₙ |aₙ|²
```

*Proof.* (i) Expanding the square and using `Σ_{(a,q)=1} Z(q,a) = φ(q)M_q`:
`Σ_{(a,q)=1}|Z(q,a)−M_q|² = Σ_{(a,q)=1}|Z(q,a)|² − φ(q)|M_q|² ≤ Σ_{(a,q)=1}|Z(q,a)|²`.
(ii) Each coprime class `a mod q` meets the window `(M, M+N]` in at most
`N/q + 1` integers; Cauchy–Schwarz per class: `|Z(q,a)|² ≤ (N/q+1)·Σ_{n≡a(q)}|aₙ|²`.
(iii) The coprime classes partition the coprime `n` (since `n≡a(q)` with
`(a,q)=1` forces `(n,q)=1`): `Σ_{(a,q)=1}|Z(q,a)|² ≤ (N/q+1)·Σ_{(n,q)=1}|aₙ|²
≤ (N/q+1)·Σₙ|aₙ|²`. (iv) Multiply by `q`: `qV(q) ≤ (N+q)·Σₙ|aₙ|²`. (v) Sum:
`Σ_{q≤Q}(N+q) = QN + Q(Q+1)/2 ≤ QN + Q² = Q(Q+N)`. ∎

*Numerical verification.* 400 adversarial trials (random Gaussian, sparse
point masses, small-primorial multiples, single-AP concentrations; N=40, Q=25)
produced no violation; worst observed ratio of LHS to the trivial bound 0.164.
The per-modulus inequality `qV(q) ≤ (N+q)·Σ_{(n,q)=1}|aₙ|²` was verified
directly for every `q ≤ 25` on random instances. Point-mass sequences achieve
ratio ≈ 0.12 of the trivial bound — the correct order — so the trivial bound
is tight up to constants for that family.

**Reconciliation with the literature.** There is no contradiction with the
depth of the BDH/Montgomery/Hooley literature: that literature is about
*specific* sequences (primes, divisor functions) where the variance is
measured against a much smaller scale and the entire content is *beating* the
trivial bound (for primes, `ΣΛ² ~ x log x` makes the trivial bound
`Q(Q+x)x log x` while the truth is `Qx log x` — a saving of the full factor
`(Q+x)`). For a *general* sequence with no structure, the trivial
Cauchy–Schwarz bound IS the correct order of the universal upper bound, and
Harper's `≪ Q(Q+N)Σ|aₙ|²` is exactly that trivial bound. Compare the additive
large sieve itself: per-point trivial bounds give `~Q²N·Σ|c|²` while the sieve
gives `(N+Q²)Σ|c|²` — there the sieve beats triviality by a factor of `N`,
which is why the additive sieve is deep. In the variance form, the per-class
structure means triviality already has the right order — the depth dissolves.
Harper's part 1 is the trivial baseline; **the genuine sieve content of his
Theorem 7.2 lives entirely in part 2** (the improvement `N → N log³Q/R` under
the equidistribution hypothesis), which is where the character machinery is
actually needed.

### §13.7 Consequences for the project, stated plainly

1. **The Brief-55 fracture was an artifact of the chosen proof path, not of
   the theorem.** The character/dilation arrangement was never needed for
   part 1; its logarithmic obstruction is real (Brief-55 Finding 2 stands) but
   irrelevant, because the theorem does not require that arrangement.
2. **The target of Briefs 53–55 was correct in shape but the machine-checked
   machinery aimed at the hard direction.** The coprime reduction (C1/C2, the
   variance identity) is exact mathematics and remains correct — but it is not
   needed for the elementary proof. The consumption question is re-opened:
   does anything in the type-II chain consume the character-sum form
   specifically, or only the variance inequality itself? (WS3 must answer this
   from the consumption evidence, not from compilability.)
3. **Part 2 is where the real problem now sits.** Its statement improves the
   `N`-part by `log³Q/R` under a pointwise equidistribution hypothesis — this
   is not reachable by any trivial argument, and the character-free frame of
   Harper–Soundararajan (variance ↔ coprime additive energies via divisor
   Möbius inversion, then the additive large sieve, which IS proved in every
   source above) is the classical route. The Ramanujan correction terms in
   `H(d;A)` and the stratification over `h|q` are the genuine finite
   bookkeeping.
4. Nothing in this section is a proof artifact; the algebra above is recorded
   as literature-facing analysis, exactly as the brief's no-proof gate
   requires. Whether the elementary proof is what Harper intended is
   irrelevant to its correctness — his proof note ("works exactly like the
   various proofs… Dirichlet characters") describes a needlessly complicated
   path for part 1, but is accurate for part 2, where his mind clearly was.

### §13.8 WS1 item 3 — Harper's consumption sites, read in full

*Proposition 7.4 and the sketch proof in `tmp/harper2.pdf` pp. 13–15, read at
the exact lines.*

**The chain.** Proposition 7.4 bounds the type-II bilinear deviation
`max_{(a,q)=1}|Σ_{uv≡a(q)}uv − (1/φ(q))Σ_{(uv,q)=1}uv|` summed over `q ≤ Q`,
by `(Q + √(QU)log²(QUV) + √(UV)log³Q/R)·‖u‖₂‖v‖₂` (weaker form, sufficient
for BV). The proof structure:

1. The coprime class `uv ≡ a (q)` is reparametrized as `u ≡ h (q)`,
   `v ≡ ah⁻¹ (q)` with `(h,q)=1` — exact, a bijection on coprime classes.
2. Triangle inequality in `u`, then Cauchy–Schwarz separating the `u`-sum and
   the `v`-sum.
3. **The `v`-sum consumes Theorem 7.2 part 2** per dyadic block
   `q ∈ (Q/2^{j+1}, Q/2^j]` — each block bounded `(Q/2^j + V log³Q/R)·‖v‖²`,
   the geometric sum over `j` producing one extra logarithm
   (`V log⁴Q/R` overall).
4. **The `u`-sum consumes Theorem 7.2 part 1** — as a black box. The exact
   text: "The first term can be bounded using the first part of the Coprime
   Large Sieve, similarly as above, showing it is `(Q + U log Q)·Σ|u|²`".
   The mean term is bounded trivially by `U log Q·‖u‖²` using
   `Σ_{q≤Q} 1/φ(q) ≪ log Q` (the project's L2 row — confirming the Brief-54
   consumption table correctly identified this input).

**The critical consumption verdict.** Part 1 is consumed **purely as the
variance inequality itself** — a black-box analytic input. Nothing in the
type-II chain consumes the character-sum form `Σ_{χ≠χ₀}‖S(χ)‖²`, the
primitive/primitive decomposition, or any piece of the proof internals. Harper
does note that the *stronger* form of Proposition 7.4 "would require us to
look inside the proof of Theorem 7.2" — but (a) he is explicit that the weaker
form suffices for Bombieri–Vinogradov, and (b) the internals needed are those
of the proof of part **2** (the equidistribution-improved variant), not of
part 1.

**Consequence.** The elementary Cauchy–Schwarz proof of part 1 recorded in
§13.6 is *fully sufficient for the entire consumption chain* — no large sieve,
no characters, no dilation machinery is needed downstream of part 1 anywhere
in Harper's notes. The genuine analytic depth of the route to Bombieri–
Vinogradov through these notes is exactly Theorem 7.2 part 2.

## §13.9 WS2 — the faithful extraction

*Per the spec: the complete proof written out line by line in project
notation, every index, weight, range and constant written down, and the four
reading-guide questions answered explicitly. The extraction's central fact is
not what the brief premise assumed: no sieve-based classical proof of part 1
exists in any accessible source, because the statement is elementary. What
follows is the complete proof — five lines — exactly as verified, followed by
the four answers.*

### §13.9.1 The exact statement (read, not recalled)

Re-extracted from `tmp/harper2.pdf` p. 11 with positional fidelity this
session:

**Theorem 7.2 part 1 (Harper), verbatim.** Let `Q ≥ 1`, `M ∈ ℤ`, and
`A = (aₙ)_{M<n≤M+N}` any sequence of complex numbers. Then

```
Σ_{q≤Q}  q · Σ_{1≤a≤q, (a,q)=1} | Z(q,a) − (1/φ(q))·Σ_{M<n≤M+N, (n,q)=1} aₙ |²
     ≪  Q(Q+N) · Σ_{M<n≤M+N} |aₙ|²
```

where `Z(q,a) := Σ_{M<n≤M+N, n≡a (mod q)} aₙ`. The weight is `q` (plain) —
confirmed by the layout extraction; the mean is the coprime-class mean
`M_q := (1/φ(q))Σ_{(n,q)=1} aₙ`; the bracket is exactly `Q(Q+N)`; the constant
is implicit (`≪`); uniformity is in all of `M, N, Q` and the sequence.

### §13.9.2 The complete proof, line by line

**Step 1** (variance expansion, exact). For each `q`:

```
Σ_{(a,q)=1} |Z(q,a) − M_q|²
  = Σ_{(a,q)=1} |Z(q,a)|²  −  2·Re( M̄_q · Σ_{(a,q)=1} Z(q,a) )  +  φ(q)·|M_q|²
  = Σ_{(a,q)=1} |Z(q,a)|²  −  φ(q)·|M_q|²
  ≤ Σ_{(a,q)=1} |Z(q,a)|² ,
```

using `Σ_{(a,q)=1} Z(q,a) = Σ_{(n,q)=1} aₙ = φ(q)·M_q` — the coprime classes
are summed over exactly the coprime integers because `n ≡ a (q)` with
`(a,q)=1` forces `(n,q)=1` — so the cross-term is `−2φ(q)|M_q|²` and the
completing term `+φ(q)|M_q|²` nets `−φ(q)|M_q|² ≤ 0`, which is discarded.

**Step 2** (per-class Cauchy–Schwarz). For each coprime class `a`, the class
`n ≡ a (mod q)` meets the window `(M, M+N]` in at most `⌊N/q⌋ + 1 ≤ N/q + 1`
integers (any residue class meets any interval of length `N` in at most
`⌈N/q⌉` points). Hence

```
|Z(q,a)|²  =  | Σ_{n≡a(q)} aₙ |²  ≤  (N/q + 1) · Σ_{n≡a(q)} |aₙ|² .
```

**Step 3** (class partition, exact). The coprime classes `a mod q` partition
the coprime integers `n` of the window:

```
Σ_{(a,q)=1} Σ_{n≡a(q)} |aₙ|²  =  Σ_{(n,q)=1} |aₙ|²  ≤  Σ_{M<n≤M+N} |aₙ|² ,
```

so `Σ_{(a,q)=1} |Z(q,a)|² ≤ (N/q+1)·Σₙ |aₙ|²`.

**Step 4** (the q-weight, exact). Multiplying Step 3 by `q`:

```
q · Σ_{(a,q)=1} |Z(q,a) − M_q|²  ≤  q·(N/q+1)·Σₙ|aₙ|²  =  (N+q)·Σₙ|aₙ|² .
```

**Step 5** (summation, exact). Summing over `q = 1, …, Q`:

```
Σ_{q≤Q} q·V(q)  ≤  ( N·Q + Q(Q+1)/2 )·Σₙ|aₙ|²  ≤  (NQ + Q²)·Σₙ|aₙ|²
               =  Q(Q+N)·Σₙ|aₙ|² .                                            ∎
```

Constant: **1**, with the sharper explicit form `NQ + Q(Q+1)/2`. No large
sieve, no characters, no coprimality detection, no divisor expansions, no
truncation — nothing beyond finite Cauchy–Schwarz and the class partition.

*Numerical verification (this session, reproducible)*: 400 adversarial trials
at `(N,Q) = (40,25)` — gaussian, sparse point masses, small-primorial
multiples, single-AP concentrations — no violation, worst ratio to the trivial
bound `0.164`; the per-modulus inequality of Step 4 verified directly for
every `q ≤ 25`; the point-mass family realizes ratio `≈ 0.12`, confirming the
trivial bound is attained up to a constant factor (the bound cannot be
improved uniformly by more than a constant).

### §13.9.3 The four reading-guide questions, answered verbatim

**Q1. Where does mass-averaging happen before truncation?**
*Answer: nowhere — there is no truncation, because the proof never leaves the
class-sum frame.* The character-averaged induced-mass conservation of §12.8
Finding 3 is a true phenomenon (numerically confirmed, mean ratio 0.5–1.2) but
it belongs to the character frame, which the correct proof of part 1 does not
use at all. In the literature's treatment of the *refined* questions (where
one goes below the trivial scale), mass-averaging happens in exactly one
place: the additive large sieve itself, applied once to the whole family of
coprime additive energies rather than level by level — see
Harper–Soundararajan Proposition 4, where `qV(q;A) = Σ_{d|q} H(d;A)` with
`H(d;A)` the coprime additive energy at level `d`, so summing over `q ≤ Q`
collects into `Q`-weighted additive energies and the additive sieve
`Σ_{d≤Q}Σ*_{a}|A(a/d)|² ≤ (N+Q²)Σ|aₙ|²` applies to all levels simultaneously.
That is the only averaging-before-truncation mechanism in any source read,
and it is needed only for the refined (below-trivial) bounds, not for part 1.

**Q2. How is coprimality detected without per-level divisor expansions?**
*Answer: it is not detected at all — there is nothing to detect.* The coprime
classes mod `q` partition the coprime integers directly (Step 3); no
multiplicative structure of `q` enters; no Möbius expansion
`1[(n,q)=1] = Σ_{e|(n,q)} μ(e)` ever appears. This is exactly why the
intrinsic logarithm of §12.8 Finding 2 — which is real, and kills every
arrangement passing through per-level divisor expansions — is irrelevant:
the correct proof has no divisors in it. In the character-free literature
frame (Harper–Soundararajan), coprimality enters through Ramanujan sums
`c_q(n) = Σ_{d|(q,n)} μ(q/d)·d` — an exact finite kernel, not an expansion of
the sequence — and the bookkeeping closes through the divisor-lattice Möbius
inversion of Proposition 4, again for the refined bounds only.

**Q3. The exact statement proved.**
The weight is `q` (plain), read positionally from the PDF, not recalled. The
bracket is exactly `Q(Q+N)`. Uniformity: all `M ∈ ℤ`, `N, Q ≥ 1`, all complex
sequences. The constant is implicit in Harper and explicit (`1`) in the
elementary proof. Reconciliation with the project's history: the Brief-55
§10.1 target was fixed with the `φ(q)` weight — strictly weaker than Harper's
since `φ(q) ≤ q`, and the elementary proof covers it as well
(`φ(q)V(q) ≤ qV(q) ≤ (N+q)Σ|aₙ|²` termwise). The machine-checked
`variance_identity_coprime_classes` matches the `φ(q)`-weighted form — it is
exact mathematics, but it is not needed for the elementary proof of either
weight, and it does not directly produce the `q`-weighted form without the
unbounded `q/φ(q)` factor (which is precisely where the Brief-55 arrangements
died — unnecessarily, as it now turns out).

**Q4. Constant visibility.**
The bracket is exactly `Q(Q+N)`-shaped; the elementary proof delivers the
fully explicit `NQ + Q(Q+1)/2`, constant 1 throughout; no constants hide in
the proof because there is nothing in the proof that could hide them. Harper's
`≪` is consistent with constant 1. The sharper uniform truth is smaller by a
constant factor (numerically `≈ 0.02–0.16` of the trivial bound across
adversarial families), but no uniform improvement in order is possible —
point masses realize the order.

### §13.9.4 What the classical literature actually contains — the honest map

- **The elementary proof above does not appear in any source read.** It is
  the project's own extraction-time verification, recorded here per the
  spec's demand for a complete inequality chain. The brief's premise — that a
  sieve-based canonical proof text exists to be read — is false in a stronger
  sense than access-blocking: the text does not exist because the statement
  needs none.
- **What exists instead**: (a) the additive coprime large sieve, proved
  completely in MV Vol. 2 §19.1–19.2, Koukoulopoulos Theorem 25.11/25.14,
  Vaughan Theorem 3 — input to everything refined; (b) the character-free
  variance ↔ additive-energy frame of Harper–Soundararajan 2016 §2
  (Proposition 4, Lemma 1), proved completely, descending from Hooley [14]
  §4 — the machinery for going *below* the trivial scale for structured
  sequences; (c) the deep primes-specific literature (Montgomery 1970,
  Hooley's series, the survey arXiv:2605.18996 read this session) which is
  entirely about beating the trivial scale for `Λ`.
- **Vaughan [1998a, 1998b]** (*On a variance associated with the distribution
  of general sequences in arithmetic progressions I, II*, Phil. Trans. R.
  Soc. Lond. A 356) are the canonical general-sequence variance papers;
  they are paywalled and were not read. The survey's account indicates their
  content is the refined structure (asymptotic main terms, below-trivial
  behaviour for classes of sequences), not the universal upper bound —
  consistent with the upper bound being elementary. **This is the one
  remaining location uncertainty**, recorded per the spec: if any text in the
  literature states the trivial upper bound explicitly with attribution, it
  would be in these two papers. Resolving it is not necessary for WS3, since
  the elementary proof stands on its own correctness regardless of priority.

## §13.10 WS3 — the re-targeting audit

*WS2 produced a complete mathematical extraction — the full inequality chain
of §13.9.2 with every index, weight, range and constant written down — so the
WS3 entry condition is met. Nothing in this section is decided for
compilability; every decision is tied to consumption evidence or to the
extracted literature statement.*

### §13.10.1 The consumption-side weight requirement — `q`, with evidence

The evidence assembled in WS1 item 3 (§13.8) and the positional re-extraction
(§13.9.1):

1. **Harper's statement itself is `q`-weighted** — read positionally from the
   PDF, not recalled: `Σ_{q≤Q} q·Σ_{(a,q)=1} |…|²`.
2. **Harper's part-2 hypothesis is `q`-weighted** — the pointwise
   equidistribution assumption is stated at coprime classes with the same
   normalization, and part 2's conclusion carries the same `q` weight on the
   left.
3. **The type-II consumption uses part 1 as a black-box variance inequality**
   (the exact text: "The first term can be bounded using the first part of
   the Coprime Large Sieve, similarly as above") — nothing downstream
   consumes the character form, the `φ`-weighted form, or any proof
   internals. Since `q ≥ φ(q)` termwise, the `q`-weighted part 1 implies the
   `φ`-weighted one for free, so consuming the `q`-weighted form is
   consistent with everything downstream.

**Decision: the re-fixed target is `q`-weighted, matching the literature
verbatim.** Note that under the elementary arrangement this decision carries
no cost — the elementary proof delivers the `q`-weighted form directly, so
for once the evidence-based choice and the easy choice coincide.

### §13.10.2 The before/after evidence — the §10.1 target was mis-fixed

*Before* (Brief-55 §10.1, never registered in Lean): the `φ(q)`-weighted
target, chosen — as the audit text itself records — "because the
machine-checked `variance_identity_coprime_classes` produces" it. That is a
compilability-driven fixing. It is strictly weaker than Harper's statement
term-by-term (`φ(q) ≤ q`), and the brief-55 struggle against the `q/φ(q)`
conversion factor — the entire fracture — was the price of trying to close
the gap through characters.

*After* (this brief): the `q`-weighted target, Harper's verbatim statement,
registered as `coprimeVarianceLargeSieve_obligation` in
`lean/PsiQ2/SophieGermain/LowerBound/CoprimeVarianceObligation.lean` —
compile-only, no proof, alongside the frozen register. The constant is the
explicit `1` with bracket `Q·(Q+N)`, which the elementary proof delivers in
the sharper form `NQ + Q(Q+1)/2`; nothing frozen is contradicted (the §10.1
target existed only in documentation), and the `φ`-weighted statement remains
true, following termwise.

### §13.10.3 The arrangement plan and the honest cost

The extracted proof mapped onto the project's machinery:

**Consumed: nothing from Briefs 53–54.** The elementary arrangement uses
exactly four ingredients:

1. **The variance expansion** `Σ_{(a,q)=1}|Z−M|² = Σ|Z|² − φ(q)|M_q|²` —
   finite algebra over the coprime-class finset; the reindexing infrastructure
   of `units_filter_eq_image_coprime`/`sum_units_eq_sum_coprime_range` (Brief
   53) is adjacent and partially reusable, but the character machinery built
   on top of it is not needed.
2. **Per-class Cauchy–Schwarz** `|Z(q,a)|² ≤ (N/q+1)·Σ_{n≡a}|aₙ|²` — mathlib's
   finite-sum Cauchy–Schwarz plus the class-cardinality count. The counting
   input is the same family of fact as Brief 54's
   `Ioc_filter_dvd_card_eq_div` usage (classes in windows), but the Brief-54
   *rows* themselves (L1–L7 divisor sums) are not consumed.
3. **The coprime-class partition** — coprime classes mod `q` partition the
   coprime integers of the window; finite reindexing.
4. **The final summation** `Σ_{q≤Q}(N+q) = NQ + Q(Q+1)/2 ≤ Q(Q+N)` — finite
   arithmetic.

**Orphaned (sunk cost, stated plainly):** the entire character-side edifice —
`variance_identity_coprime_classes` and its supporting C1 machinery
(Möbius detectors, coprime-class reindexing as a character tool), the C2
imprimitive expansion chain (`changeLevel` dilation, the τ-weighted
Cauchy–Schwarz), the conductor reorganization, the character transfer, and
every Brief-54 divisor row L1–L7 — is exact, correct, machine-checked
mathematics that **no step of the correct arrangement of part 1 consumes**.
It remains in the library as proved mathematics; it is not dead weight in the
library sense, but it is dead weight for this target, and the project records
that without flinching. Its relevance to part 2 (where character or
character-free sieve content genuinely lives) is a question for the brief
that scopes part 2 — the character-free Harper–Soundararajan frame suggests
even part 2 may not need it.

**The glue that is missing** (the actual remaining cost):
- the class-cardinality count in `Finset` form (`card{n ∈ Ico M (M+N) :
  n ≡ a (mod q)} ≤ N/q + 1`), careful with nat/real division — the trap
  documented in Brief 54;
- the windowed class-sum/`%`-congruence reindexing linking `classSumNat` to
  the cardinality count (partially present);
- the coprime-partition sum identity over the window;
- the real-arithmetic assembly, including the variance expansion for
  complex-valued sums with the coprime mean in principal-character form.

**Honest cost estimate: 400–800 lines, one brief-scale workstream** —
finite algebra and real analysis glue, no new mathematics, no analytic input.
The dominant risk is the usual one: reindexing friction and nat/real cast
friction, not depth. Compare the 1900–3100 lines costed in Brief 53 for the
character route — the correct arrangement is cheaper by a factor of three or
more *and* closes the exact literature statement rather than a weakening.

### §13.10.4 What is deliberately not registered

- **No part-2 obligation.** Part 2 (the `log³Q/R` improvement under
  equidistribution) is out of scope per the spec, and its correct frame
  (character-free, through Ramanujan kernels and the additive sieve) is not
  yet costed. Registering a target for it now would be exactly the
  pretend-representation the spec forbids.
- **No weakening of the frozen register.** The frozen
  `characterLargeSieve_obligation` and its siblings stand unchanged; they are
  the primitive character sieve interface, a different theorem.

## §11a Obligation-register update (Brief 56, after WS3)

**Newly registered, unproved, compile-only:**

- `coprimeVarianceLargeSieve_obligation`
  (`PsiQ2/SophieGermain/LowerBound/CoprimeVarianceObligation.lean`) — the
  re-fixed coprime variance large sieve part 1: Harper's Theorem 7.2 part 1
  verbatim, `q`-weighted, explicit constant 1, bracket `Q·(Q+N)`. *Discharged
  by*: the elementary arrangement of §13.9.2 (costed 400–800 lines of finite
  algebra glue — the next brief's center of gravity). This obligation
  **replaces in intent** the never-registered Brief-55 §10.1 target, which
  was mis-fixed at the `φ(q)` weight for compilability reasons; since §10.1
  existed only in documentation, nothing frozen is contradicted.

**Unchanged open register:** the type-II estimate
(`bilinearDistribution_obligation`), the canonical sharp sieve `N + Q²`
(`largeSieve_obligation`), Siegel–Walfisz, and everything downstream remain
exactly as registered in §9. The frozen character-sieve obligations of Brief
51 stand discharged by Brief 52 exactly as before; the Brief-53/54 machinery
remains proved, and is now recorded as orphaned for the part-1 target —
exact mathematics the correct arrangement does not consume.

**Nothing distributional is proved. Nothing in this brief is a theorem.**

## §11b Obligation-register update (Brief 57, after WS3)

**Discharged:**

- `coprimeVarianceLargeSieve_obligation` — now proved exactly as written by
  `coprimeVarianceLargeSieve_holds`
  (`PsiQ2/SophieGermain/LowerBound/CoprimeVarianceProof.lean`). The proof is
  the elementary arrangement of §13.9.2 verbatim: counting Cauchy–Schwarz per
  class at the exact count `N/q + 1` (block induction, no division algebra),
  the coprime-class partition, the exact variance expansion, finite
  summation — constant exactly 1, sharper form `NQ + Q(Q+1)/2`. No sieve
  machinery anywhere in the proof; it is an elementary inequality about
  arbitrary coefficient sequences, not a distribution estimate. The frozen
  statement was not edited, restated, or weakened; its support hypothesis is
  unused, as registered.

**Unchanged open register:** the type-II estimate
(`bilinearDistribution_obligation`), the canonical sharp sieve `N + Q²`
(`largeSieve_obligation`), Siegel–Walfisz, and everything downstream remain
exactly as registered in §9. Harper's Theorem 7.2 **part 2** — the
equidistribution-conditional improvement, where the genuine sieve content
lives — remains untargeted and is the next mathematical phase; the character
machinery of Briefs 51–54, orphaned for part 1, has its prospective
consumption site there.


---

# §14 Brief 58 — the deep-half extraction: Harper 7.2 part 2 and Proposition 7.4

*Extraction brief, not a proof brief. Nothing in this section is a theorem of
the project; nothing distributional is proved here or claimed. Every statement
below is literature extraction with exact page positions, project-notation
renderings of what the literature contains, or honestly-marked template-level
analysis. The distinction between the three is maintained throughout.*

## §14.1 The statements, verbatim, positionally confirmed

All positional confirmations below are from `tmp/harper2.pdf` (Harper,
*Elementary analytic methods, lecture notes 2*) rendered at 150 dpi, pages
8–15 (PDF pages 9–16); the flattened text extraction is ambiguous at exactly
the weight positions, so the page images are the authority.

**Theorem 7.2 (Large Sieve Inequality, Coprime Version)** [p. 12]. Let
`Q ≥ 1`, `M ∈ ℤ`, `(aₙ)_{M<n≤M+N}` any sequence. Part 1:

```
Σ_{q≤Q} q · Σ_{(a,q)=1} | Z(q,a) − (1/φ(q)) · Σ_{(n,q)=1} aₙ |²  ≪  Q(Q+N) · Σ |aₙ|²
```

where `Z(q,a) = Σ_{M<n≤M+N, n≡a(q)} aₙ`. — **Part 2**: if `2 ≤ R ≤ Q` and

```
| Z(r,a) − (1/φ(r)) · Σ_{(n,r)=1} aₙ |  ≤  √( N · Σ_{M<n≤M+N} |aₙ|² ) / R⁴      ∀(a,r)=1, ∀r ≤ Q
```

then

```
Σ_{q≤Q} q · Σ_{(a,q)=1} | Z(q,a) − (1/φ(q)) Σ_{(n,q)=1} aₙ |²  ≪  Q(Q + N log³Q / R) · Σ |aₙ|².
```

**Proof of Theorem 7.2** [p. 12, verbatim]: *"The proof is omitted [[and
therefore non-examinable, of course]] to save time — it works exactly like the
various proofs we have already seen, but translating from exponentials
`e(na/q)` to so-called Dirichlet characters which detect the coprimality
conditions."*

**Remark 7.3** [p. 12, verbatim, key content]: *"In the second part we ask for
a bound that is valid for all `r ≤ Q`, rather than just `r ≤ R`, but in fact
the bound is trivial for `r` large enough since (if `N ≥ r`) we have*

```
| Σ_{n≡a(r)} aₙ | ≤ √( (Σ|aₙ|²)(Σ_{n≡a(r)} 1) ) ≪ √( N·Σ|aₙ|² / r )
```

*by the Cauchy–Schwarz inequality."* — the triviality threshold: the input is
non-vacuous only where `√(NΣ/r)` exceeds `√(NΣ)/R⁴`, i.e. roughly `r < R⁸`
(loose, Harper's own bookkeeping; the mean subtraction is ignored in the
remark).

**Proposition 7.4** [p. 13, verbatim]. Let `2 ≤ R ≤ Q`, `(αᵤ)_{1≤u≤U}`,
`(βᵥ)_{1≤v≤V}` any sequences. Suppose

```
| Σ_{v≤V, v≡a(r)} βᵥ − (1/φ(r)) Σ_{v≤V, (v,r)=1} βᵥ |  ≤  √( V·Σ_{v≤V}|βᵥ|² ) / R⁴     ∀(a,r)=1, ∀r ≤ Q.
```

Then

```
Σ_{q≤Q} max_{(a,q)=1} | Σ_{u≤U,v≤V, uv≡a(q)} αᵤβᵥ − (1/φ(q)) Σ_{u≤U,v≤V,(uv,q)=1} αᵤβᵥ |
   ≪ ( Q + √(U+V)·log²(QUV) + √(UV)·log³Q/√R ) · √( Σᵤ|αᵤ|² · Σᵥ|βᵥ|² ).
```

**The weak/strong caveat** [p. 13, verbatim]: *"(We shall prove the weaker
bound `≪ (Q + √Q·√(U+V)·log²(QUV) + √(UV)·log³Q/√R)·√(Σ|α|²Σ|β|²)`, which
would suffice to prove the Bombieri–Vinogradov theorem with the sum over
`q ≤ √x/log^B x` replaced by a sum over `q` up to a small power of `x`. The
proof of the stronger bound would require us to look inside the proof of
Theorem 7.2, which we omitted.)"*

**Remark 7.5** [p. 13]: with `UV ≈ x` and coefficients of average size ~1, the
bound is roughly `≪ (Q + √(U+V)log²(Qx) + (√x·log³Q/√R))·√x` — so `Q` a bit
less than `√x`, `U,V` a bit less than `x`, `R` not too small gives a bit less
than `x` — the BV-shaped saving.

## §14.2 The additive template — Harper's Lemma 6.9 and Lemma 6.10, extracted line by line

These are the proofs Harper instructs the reader to imitate. They are written
out in full in the notes [pp. 8–10, positionally confirmed] and are extracted
here completely; they are the only complete version of the mechanism that
exists anywhere in the accessible literature.

**The sieve input — Corollary 5.6** [p. 3, verbatim]: for `Q ≥ 1` and any
complex `(aₙ)_{M<n≤M+N}`,

```
Σ_{q≤Q} Σ_{(a,q)=1} |S_A(a/q)|²  ≤  (Q² + 2πN) · Σ_{M<n≤M+N} |aₙ|²
```

where `S_A(θ) = Σₙ aₙ e(nθ)`. Proof: the points `a/q` with `(a,q)=1`, `q ≤ Q`
are `1/Q²`-spaced (if `a/q ≠ b/r` then `|a/q − b/r| = |ar−bq|/(qr) ≥ 1/(qr) ≥
1/Q²` mod 1), so Theorem 5.4 (the spaced-points large sieve, `(δ⁻¹ + 2πN)`,
itself proved in the notes in full via Fourier analysis) applies verbatim.
**This is the additive coprime large sieve — exactly the shape of the
project's Theorem 20** (project constant `πN + Q²` relaxed-proved; Harper's
`2πN + Q²`; the constant difference is inessential everywhere it is consumed
below, since all uses are inside `≪`).

**Lemma 6.9** [p. 8–9, verbatim statement]: for any sequence,

```
Σ_{q≤Q} q · Σ_{a=1}^{q} | Z(q,a) − X/q |²  ≤  Q(8Q + 2πN) · Σ|aₙ|²
```

where `X = Σₙ aₙ` (the FLAT mean `X/q` — all classes, not just coprime).
Extracted proof, line by line:

1. **Per-modulus Parseval identity** [p. 9]: "The same proof as in Theorem
   6.1 shows that for any `q ≤ Q`":
   ```
   q·Σ_{a=1}^q |Z(q,a) − X/q|²  =  q·( Σ_{a=1}^q |Z(q,a)|² − |X|²/q )  =  Σ_{a=1}^{q-1} |S_A(a/q)|².
   ```
   The first equality is the variance expansion `Σ|Z − X/q|² = Σ|Z|² −
   2(X/q)ΣZ + q(X/q)² = Σ|Z|² − |X|²/q` (using `Σ_a Z(q,a) = X`, real-case
   display; the complex case is the same with conjugates). The second is
   discrete Parseval: `q·Σ_{a mod q}|Z(q,a)|² = Σ_{a=0}^{q-1}|S_A(a/q)|²`,
   and the zero frequency contributes `|S_A(0)|² = |X|²`, leaving frequencies
   `a = 1, …, q−1`.
2. **Lowest-terms regrouping** [p. 9]: the frequency sum is over ALL `a`, not
   coprime `a`; writing each fraction `a/q` in lowest terms,
   ```
   Σ_{a=1}^{q-1} |S_A(a/q)|²  =  Σ_{r|q, r≠1} Σ_{(b,r)=1} |S_A(b/r)|².
   ```
   **Critical structural fact: the same exponential sum `S_A(b/r)` appears —
   unchanged — at every modulus `q` that is a multiple of `r`.** The `r = 1`
   term is absent because it is exactly the zero frequency, already removed
   with the mean.
3. **Multiplicity bookkeeping** [p. 9]: summing over `q ≤ Q` and exchanging,
   each primitive fraction `b/r` appears once per multiple `q` of `r` with
   `q ≤ Q` — at most `Q/r` times:
   ```
   Σ_{q≤Q} Σ_{r|q,r≠1} Σ_{(b,r)=1} |S_A(b/r)|²  ≤  Σ_{2≤r≤Q} (Q/r) · Σ_{(b,r)=1} |S_A(b/r)|².
   ```
4. **Dyadic sieve input** [p. 9]: for `R ≤ r ≤ 2R` (one dyadic shell),
   `(Q/r) ≤ Q/R` and the coprime-point sum is bounded by Corollary 5.6 at
   level `2R`:
   ```
   Σ_{R≤r≤2R} (Q/r) Σ_{(b,r)=1} |S_A(b/r)|²  ≤  (Q/R)((2R)² + 2πN) Σ|aₙ|²  =  Q(4R + 2πN/R) Σ|aₙ|².
   ```
5. **Dyadic summation** [p. 9]: summing over `R = 2^j ≤ Q`,
   ```
   Q·( 4·Σ_{2^j≤Q} 2^j + 2πN·Σ_{2^j≤Q} 1/2^j )·Σ|aₙ|²  ≤  Q(8Q + 2πN)·Σ|aₙ|²
   ```
   — geometric series: `Σ2^j ≤ 2Q`·(the doubling end), `Σ1/2^j ≤ 1`. ∎

The notes then observe [p. 9] that Lemma 6.9 is much weaker than the
prime-modulus theorem because of the `2πQN` term: a sequence badly
distributed to one small modulus `r` is badly distributed modulo every
multiple of `r` — the propagation phenomenon in its negative form — and Lemma
6.10 is exactly the repair, using small-moduli equidistribution as input.

**Lemma 6.10** [pp. 9–10, verbatim statement]: same setup; also `2 ≤ R ≤ Q`
and suppose the EQUIDISTRIBUTION INPUT

```
| Z(r,a) − X/r |  ≤  |X|/R²      ∀1 ≤ a ≤ r, ∀r ≤ R
```

(note: ALL classes `1 ≤ a ≤ r`, no coprimality; deviation relative to the
flat mean, scaled in `|X|`, at strength `R²`; moduli only up to `R`). Then

```
Σ_{q≤Q} q·Σ_{a=1}^q |Z(q,a) − X/q|²  ≪  Q(Q + N/R)·Σ|aₙ|².
```

Extracted proof, line by line [p. 10]:

1. **Split the primitive fractions at `r = R`**: "Following the proof of
   Lemma 6.9, but separating out those `r ≤ R` and then summing over values
   `2^j` starting from `R` rather than from 2":
   ```
   Σ_{q≤Q} q·Σ_a |Z(q,a) − X/q|²  ≪  Σ_{2≤r≤R} (Q/r) Σ_{(b,r)=1}|S_A(b/r)|²  +  Q(Q + N/R)·Σ|aₙ|²
   ```
   — the large-`r` part is Lemma 6.9's machinery verbatim, except the dyadic
   geometric series now starts at `R`: `Σ_{2^j ≥ R} 2^j` still costs `≪ Q`
   (dominated by the top shell) but `N·Σ_{2^j≥R} 2^{-j} ≪ N/R` — **this is
   where the `N/R` saving comes from: the large-moduli contribution is small
   because small moduli are simply excluded from the regrouping.**
2. **Small-`r` primitive sums via the input — the geometric-cancellation
   engine** [p. 10]: for `r ≤ R`, `(b,r)=1`, regroup the exponential sum by
   classes and insert the input:
   ```
   S_A(b/r) = Σₙ aₙ e(nb/r) = Σ_{a=1}^r e(ab/r)·Z(r,a) = Σ_{a=1}^r e(ab/r)·( X/r + O(|X|/R²) ).
   ```
   The main term vanishes EXACTLY: `Σ_{a=1}^r e(ab/r)·(X/r) = (X/r)·0 = 0` —
   the full period of a non-zero frequency sums to zero, geometric series,
   using `(b,r)=1` so `b/r` is nonintegral. Hence
   ```
   |S_A(b/r)|  ≤  Σ_{a=1}^r |X|/R²  =  r·|X|/R²  ≤  |X|/R.
   ```
3. **Small-`r` aggregation** [p. 10]:
   ```
   Σ_{2≤r≤R} (Q/r) Σ_{(b,r)=1} |S_A(b/r)|²  ≤  Σ_{2≤r≤R} (Q/r)·r·|X|²/R²  ≤  Q·|X|²/R
   ```
   — `φ(r) ≤ r` primitive fractions per modulus, multiplicity `Q/r`, each
   term `≤ |X|²/R²`; the `r` cancels and `Σ_{r≤R} 1 = R` gives one net factor.
4. **Cauchy–Schwarz conversion** [p. 10]: `|X|² = |Σaₙ|² ≤ N·Σ|aₙ|²`, so the
   small-`r` total is `≪ (QN/R)Σ|aₙ|²` — "acceptable". ∎

**Template summary, the five moving parts**: (T1) variance-Parseval per
modulus; (T2) lowest-terms regrouping with UNCHANGED primitive objects;
(T3) multiplicity `Q/r` per conductor; (T4) dyadic additive sieve at large
conductors, geometric series giving `N/R` when the shells start at `R`;
(T5) exact cancellation of the input's main term at small conductors, the
deviation surviving pointwise, converted by one Cauchy–Schwarz. The engine is
T5; the saving is T4; the cost is T3.

## §14.3 WS1 item 2 — the classical literature at the propagation mechanism: what each source contains

The question put to each source was specific: how does equidistribution at
small moduli propagate into the improved variance bound at all moduli — the
splitting, the sieve input at each range, the exact source of the `log³Q/R`
factor — for a GENERAL sequence. Every source below was opened and read at
the relevant mechanism.

**Koukoulopoulos, GSM 203 (preliminary author PDF, local), ch. 25–26.** The
closest classical treatment. Contents at the mechanism:

- **Theorem 25.15** [multiplicative large sieve]: `Σ_{q≤Q} (q/φ(q)) Σ*_{χ mod q}
  |S×(χ)|² ≤ (Q² + 2πN)·Σ|cₙ|²`-shape — primitive characters only — the
  character-side sieve input. (Exact shape verified in Brief 52's extraction;
  the project's machine-checked version exists.)
- **Theorem 26.4** [p. 281]: for `χ` of modulus `q ≤ (log x)^C`, `max_{y≤x}
  |Σ_{n≤y} Λ♭(n)χ(n)1_{(n,r)=1}| ≪_{A,C} x/(log x)^A` — the SMALL-CONDUCTOR
  input, primes-sequence-specific, proved by "a modification of the second
  part of the proof of Theorem 24.3 … use Corollary 13.4. We leave the
  details as an exercise." **Note the shape: the coprimality restriction
  `1_{(n,r)=1}` is INSIDE the small-conductor input.**
- **The conductor split** [pp. 282–283, extracted verbatim]: the deviation
  expands by orthogonality, `max_a|Δ(q,a)| ≤ (1/φ(q))Σ_{χ≠χ₀}|S(χ)|`; each
  `χ` induced by primitive `ξ` mod `d`, `d|q`, with the exact identity
  `χ(n) = 1_{(n,q)=1}ξ(n) = 1_{(n,q/d)=1}ξ(n)` (the coprimality at `d` is
  already encoded in `ξ`); small conductors `d ≤ (log x)^C` are absorbed by
  Theorem 26.4 — at most `(log x)^{2C}` pairs `(d,ξ)`; large conductors are
  regrouped `q = dr` using `φ(q) ≥ φ(d)φ(r)` into `Σ_{r≤Q} Tr(x,Q)/φ(r)`
  where `Tr` is the conductor-filtered primitive-character sum.
- **Theorem 26.6** [p. 283, verbatim]: for `f`, `g` supported on `[1,M]`,
  `[1,N]`,
  ```
  Σ_{q≤Q} Σ*_{χ mod q} (q/φ(q)) max_{y≤x} |Σ_{n≤y} (f∗g)(n)χ(n)|
     ≪ (√(MN) + √(MQ) + √(NQ) + Q²)·(log x)·‖f‖₂‖g‖₂
  ```
  — **the general-sequence type-II bilinear first-moment template, fully
  proved in the book**: Cauchy–Schwarz to two second moments, Perron's
  formula for the max and the convolution indicator, the multiplicative
  large sieve on each variable. This is a general-sequence result, but it is
  a FIRST-moment bilinear estimate — it does not itself contain any
  equidistribution-propagation variance mechanism; the saving over trivial
  comes from the bilinear structure, not from small-moduli input.
- **Remark 26.5** [p. 281, verbatim]: *"bilinear methods will handle
  characters of large conductor, but we have to resort to the Siegel–Walfisz
  theorem … to handle characters of small conductor."* — the architecture in
  one sentence.

**Verdict**: the propagation mechanism is present in full — but organized
per-application for the specific sequence `Λ♭`, with the small-conductor
input being a primes-specific theorem, not a hypothesis on a general
sequence. There is no general-sequence variance improvement theorem. The
`log` shape of the book's assembly is `(log x)`-powers from the SW input
range, not `log³Q/R`.

**Davenport, *Multiplicative Number Theory* (3rd ed., local PDF), §27–28.**
Vaughan's elementary proof of Bombieri's theorem. Contents at the mechanism
[pp. 161–168, extracted]:

- The reduction: with `E(x;q,a) = ψ(x;q,a) − x/φ(q)`, `E*`,
  the theorem follows from the primitive-character first-moment bound
  `Σ_{q≤Q} (1/φ(q))·max_y|ψ′(y,χ)| ≪ (x + x^{1/2}Q + x^{1/2}Q²)(log Qx)⁴`.
- **The induced-character correction** [p. 163, verbatim]: if `χ` mod `q` is
  induced by primitive `χ₁` mod `q₁`,
  ```
  ψ(y,χ₁) − ψ(y,χ) = Σ_{p|q} χ₁(pᵏ)log p   (sum over prime powers)
  ```
  bounded trivially by `(log qy)²` — **the primes shortcut, in exactly the
  form Brief 56 documented: for the von Mangoldt sequence the
  induced/imprimitive correction is a sum over the prime divisors of `q`
  only, because the sequence itself vanishes off prime powers.** Nothing in
  this step generalizes to arbitrary sequences; for a general sequence the
  correction is the full Möbius-dilation expansion (the project's Brief-53
  machinery).
- **The conductor regrouping** [p. 163]: primitive `χ` mod `q` induces to
  multiples `kq`, `Σ_{k≤Q/q} 1/(kq)`-type weights controlled by
  `φ(kq) ≥ φ(k)φ(q)` — elementary.
- The assembly [pp. 165–168]: Vaughan's identity decomposition `S₁…S₄`,
  large sieve for large conductors, Pólya–Vinogradov for type-I pieces —
  primes-specific throughout.
- The reference for the large-sieve zero-density lineage: Montgomery,
  *Topics in multiplicative number theory*, ch. 12 — access-blocked, as
  recorded in Brief 56.

**Verdict**: same architecture, same primes specificity. No general-sequence
propagation theorem.

**Montgomery–Vaughan, Vol. 2 (local PDF), ch. 19–20.** Re-examined at the
variance discussion: **Lemma 19.6** [extracted in full] is the variance–
Parseval identity `q·Σ_{h=1}^q|Z(q,h) − Z/q|² = Σ_{a=1}^{q-1}|T(a/q)|²` "for
arbitrary complex numbers `cₙ`" — the additive-template piece T1 in
textbook form, general-sequence but unconditional-identity only. Chapter 20's
BV proof uses Siegel–Walfisz through the primes major-arc structure; the
variance/BDH material is primes-specific; composite-modulus bookkeeping is
in exercises, as recorded in Brief 56. The bibliography [pp. 562–563]
confirms the variance literature: Vaughan 1998a/b "On a variance associated
with the distribution of general sequences in arithmetic progressions I/II"
(paywalled) — these concern variance ASYMPTOTICS/refinements, not
equidistribution-conditional large-sieve improvement; Hooley's k-free
variance paper — sequence-specific.

**Verdict**: no general-sequence propagation theorem.

**Harper–Soundararajan 2016** (arXiv:1602.01984, read in Brief 56): the
Ramanujan/divisor-lattice identity `qV(q;A) = Σ_{d|q}H(d;A)` for general
sequences — a structural rearrangement of the variance itself, with no
equidistribution-conditional improvement either.

**Bombieri 1965 / Montgomery 1968 / Montgomery's Topics**: access-blocked or
not acquired; per all secondary evidence their general machinery is the
arithmetic large sieve (sieving hypotheses direction) or the primes
application, not the general-sequence equidistribution propagation.

### §14.3.1 The literature verdict, stated plainly

**No accessible source writes the proof of the general-sequence
equidistribution-conditional coprime variance theorem.** The theorem as
stated is Harper's pedagogical abstraction; its proof is omitted even in
Harper's own notes, with the instruction to imitate Lemma 6.10 "translating
from exponentials to Dirichlet characters." The mechanism exists in the
literature in exactly two forms: (a) complete, for the additive all-class
analog (Harper 6.9/6.10, extracted in §14.2); (b) complete but
sequence-specific, inside the classical Bombieri–Vinogradov proofs
(Koukoulopoulos ch. 26, Davenport §28), where the small-conductor input is a
theorem about primes and the induced-character correction exploits the
primes support. The translation step (a) → coprime general sequence is
asserted in one sentence and written nowhere. This is the unresolved fact,
with the evidence; it is not an access problem — the sources were opened and
the proof is not there.

## §14.4 The translation inventory — what "translating to Dirichlet characters" actually requires

Harper's one-sentence instruction, expanded into its actual content against
the template of §14.2. Each piece is listed with its exact classical status
and its exact project status. **This subsection is an inventory, not a proof:
where the literature writes nothing, the inventory says so rather than
filling the gap.**

**Piece 1 — the variance expansion (replacing T1).** The coprime variance
expands over Dirichlet characters rather than additive frequencies:
`φ(q)·Σ_{(a,q)=1}|Z(q,a) − M_q|² = Σ_{χ≠χ₀ mod q}|S(χ)|²` where
`S(χ) = Σₙ aₙχ(n)`. Classical status: standard (the same orthogonality
computation as MV Lemma 19.6 with the unit group replacing the additive
group). **Project status: machine-checked** (Brief 53, the variance identity,
exactly this shape).

Consequence for the q-weighted target:
`q·V(q) = (q/φ(q))·Σ_{χ≠χ₀}|S(χ)|²` — **the `q/φ(q)` weight reappears**, as
it must: the primitive-character large sieve is natively `q/φ(q)`-weighted
(Theorem 25.15 shape). The q-weight of Theorem 7.2 is exactly what the
character frame produces — independent corroboration of Brief 56's
positional weight reading.

**Piece 2 — the conductor regrouping (replacing T2).** Characters mod `q`
decompose by conductor: each nonprincipal `χ` mod `q` is induced by a unique
primitive `χ*` mod `d`, `d|q`, `d > 1`. Classical status: standard, written
in every source above. **Project status: machine-checked** (Brief 53/54:
conductor reorganization, `changeLevel` machinery). — **But the structural
difference from the additive case is exact and load-bearing**: in the
additive template the regrouped objects `S_A(b/r)` are literally unchanged
across moduli; in the character case the induced sum `S_q(χ)` is NOT the
primitive sum `S_d(χ*)` — it is the primitive sum with the coprimality
restriction at `q` imposed, and the exact relationship is the Möbius
dilation expansion `S_q(χ) = Σ_{e|q} μ(e)χ*(e)·T_e(χ*)` with `T_e` the
dilated sums (project machine-checked, Brief 53). **This difference is the
entire content of the translation**: it is why the coprime theorem has a
`log³Q` the additive lemma does not, and it is precisely the step no source
writes for general sequences.

**Piece 3 — the cancellation engine (replacing T5).** For primitive `χ*` mod
`d`, insert the equidistribution input: `S(χ*) = Σ_{(a,d)=1} χ*(a)·Z(d,a)` —
valid because `χ*` vanishes off coprime classes — then
`S(χ*) = M_d·Σ_{(a,d)=1}χ*(a) + Σχ*(a)·dev(d,a)`. The main-term cancellation
is character orthogonality `Σ_{(a,d)=1}χ*(a) = 0` for nonprincipal `χ*` —
the exact analog of the geometric-series cancellation, and **unlike the
dilation bookkeeping this step is exact and writes itself**. Pointwise:
`|S(χ*)| ≤ φ(d)·max_a|dev(d,a)| ≤ φ(d)·√(NΣ)/R⁴`. Classical status: standard
orthogonality. Project status: the character sum decomposition into classes
is machine-checked (Brief 53, the class-decomposition family).

**Piece 4 — the small-conductor dilation pieces.** The primitive sum at
conductor `d` is bounded by Piece 3, but the induced sums at moduli `q = dm`
involve the dilation pieces `T_e(χ*)` for `e|m`, which are character sums of
the e-dilated subsequence. **What constrains them is exactly the arrangement
question no text writes.** The structural facts available: (a) the e-dilated
sequence in classes mod `d` is the original sequence in classes mod `ed`
(with divisibility side-conditions), so the input at moduli up to `Q`
indirectly constrains dilates with `ed ≤ Q`; (b) the trivial Cauchy–Schwarz
bound on each piece loses nothing but constants and divisor-multiplicity
factors — and there is `log³Q` of slack to absorb them; (c) in the primes
literature this step is void (the support shortcut) or absorbed into the
input itself (Koukoulopoulos' Theorem 26.4 includes the coprimality
restriction in its statement). Which arrangement closes at exactly `log³Q`
is not written anywhere. — **This is the precise gap, named.**

**Piece 5 — the large-conductor sieve input (replacing T4).** Primitive
characters of large conductor are bounded in mean square by the
primitive-character large sieve — **project machine-checked** (Brief 52, the
multiplicative large sieve, Theorem 25.15's shape family) — applied per
dyadic shell exactly as in T4. The geometric-series saving at shells
starting from `R`-scale works identically. Classical status: Theorem 25.15.
No gap here at the level of the sieve input itself; the glue is the
weight-and-multiplicity bookkeeping of Piece 2.

**Piece 6 — the aggregation arithmetic.** The additive template's
aggregation `(Q/r)·r·|X|²/R² ≤ Q|X|²/R` has its character analog with
`φ`-factors in place of class counts and `√(NΣ)/R⁴` in place of `|X|/R²`;
the final Cauchy–Schwarz conversion is unchanged. No gap in principle; the
exact constant and log bookkeeping is unwritten.

### §14.4.1 The `log³Q` question, at template level

**The following is template-level analysis, honestly marked — no text writes
it, and it is recorded as a finding about the shape of the missing step, not
as a derivation.** The three logarithms plausibly resolve as: one from the
divisor-multiplicity of the dilation expansion (the number of pieces `e|q`
per induced character, log-scale on average over `q`); one from the dyadic
summation over conductor shells; one from the `q/φ`-weight bookkeeping
summed over multiples (`Σ1/φ` ≪ log — the project's machine-checked L2 is
exactly this arithmetic). This accounting is consistent with everything
extracted but is confirmed by no text. Whether the arrangement closes at
exactly `log³` — or needs more slack, or less — is the content of the missing
proof. **Notably, Harper's exponent may itself be unoptimized: the notes are
pedagogical, the statement non-examinable, and no sharpness claim is made.**

## §14.5 WS1 item 3 — the two reading-guide questions, answered verbatim

**(i) Where exactly does the character large sieve enter — which of the
project's theorems is consumed?** At the primitive characters of large
conductor, per dyadic shell, in mean square — exactly the primitive-character
multiplicative large sieve, i.e. **the project's Brief-52 machine-checked
sieve is the consumed input** (the `q/φ(q)`-weighted primitive sum, Theorem
25.15 shape). In the additive template the corresponding input is Corollary
5.6 — **the project's Theorem 20 shape** — and in the coprime translation it
is the character sieve that plays the role. The additive sieve is not
directly consumed by the character mechanism as Harper frames it. (The
Ramanujan/divisor-lattice alternative of Harper–Soundararajan — the additive
route — is recorded in §14.8 as a structural finding, undeveloped.)

**(ii) What exactly is the shape of the small-moduli equidistribution
input — the future Siegel–Walfisz interface?** Pinned precisely from the
positional extraction: **pointwise**, at **every coprime class** `(a,r)=1`
individually (not averaged), for **all moduli `r ≤ Q`** in the hypothesis as
stated — but effectively only for `r` below the triviality threshold
`r ≲ R⁸` of Remark 7.3 — with deviation measured **against the coprime mean**
`(1/φ(r))Σ_{(n,r)=1}aₙ` and scaled as **`√(N·Σ|aₙ|²)/R⁴`** — root-mass units,
fourth-power strength in `R`. The consumption passes through character
orthogonality (Piece 3), so the input is consumed in exactly this shape — no
coprimality-restricted dilate inputs appear in Harper's hypothesis, unlike
Koukoulopoulos' Theorem 26.4 shape where the coprimality restriction is
inside the input. **The interface arithmetic**: Siegel–Walfisz-strength
input exists classically at moduli `r ≤ (log x)^A` for arbitrary fixed `A`;
the mechanism's effectiveness threshold `r ≲ R⁸` therefore permits `R` at
most a fixed log-power, whence the `log³Q/R` saving is a log-power saving —
exactly the shape of Bombieri–Vinogradov's `log^B x` range loss. This is the
arithmetic the project needs pinned, and it is now pinned.

## §14.6 WS2 item 1 — Harper's Proposition 7.4 proof, extracted line by line

The proof IS written in the notes [pp. 13–15, positionally confirmed] — for
the weaker bound, as a "sketch" that is in fact complete at the level of
detail of the surrounding text. Extracted in full:

**Step 1 — worst-class reduction** [p. 13]. For each `q ≤ Q` let `a_q` be the
coprime class mod `q` at which the inner maximum is attained; the target sum
is then written with `a_q` in place of the max. Finite, exact.

**Step 2 — the convolution decomposition** [p. 13, verbatim mechanism]:
`uv ≡ a_q (mod q)` with `(a_q,q)=1` forces `(u,q)=1`; writing `u ≡ h (mod q)`
the condition becomes `v ≡ a_q·h⁻¹ (mod q)` with `(h,q)=1`, bijective in `h`.
The double sum rewrites exactly as a sum over `(h,q)=1` of class pairs
`(u ≡ h, v ≡ a_qh⁻¹)`. Finite, exact — no analytic content.

**Step 3 — triangle and Cauchy–Schwarz separation** [p. 14]. Pulling `|αᵤ|`
out by the triangle inequality, then Cauchy–Schwarz in the `(q,h)`-sum:

```
total ≤ √( Σ_{q≤Q} Σ_{(h,q)=1} ( Σ_{u≤U, u≡h(q)} |αᵤ| )² )  ×  √( Σ_{q≤Q} Σ_{(h,q)=1} | devᵥ(q, a_qh⁻¹) |² )
```

where `devᵥ(q,c) = Σ_{v≡c(q)}βᵥ − (1/φ(q))Σ_{(v,q)=1}βᵥ`. Exact finite algebra.

**Step 4 — the v-part: consumption of Theorem 7.2 part 2** [p. 14, verbatim].
As `h` runs over coprime classes mod `q`, so does `a_qh⁻¹` (bijection), so
the inner sum over `h` is exactly the coprime-class variance sum at modulus
`q` — except for the missing `q`-weight. On the dyadic range `Q/2 < q ≤ Q`,
`1 ≤ (2/Q)·q`, so

```
Σ_{Q/2<q≤Q} Σ_{(h,q)=1} |devᵥ|²  ≤  (2/Q)·Σ_{Q/2<q≤Q} q·Σ_{(h,q)=1} |devᵥ|²  ≪  (Q + V log³Q/R)·Σᵥ|βᵥ|²
```

by Theorem 7.2 part 2 applied at level `Q` (the `2/Q` multiplication absorbs
into the first term's scaling — the extraction notes the displayed bound is
`(Q + V log³Q/R)Σ|βᵥ|²` for the dyadic piece). **This is the exact point
where the q-weight of Theorem 7.2 is consumed — proof-level corroboration of
Brief 56's weight decision.** Summing the dyadic pieces
`Q/2^{j+1} < q ≤ Q/2^j` over `0 ≤ j ≤ log₂Q`: the first terms give a
geometric sum `≪ Q`; **the second terms each cost `V log³(Q/2^j)/R` and there
are `log Q` pieces — hence `V log⁴Q/R` in this sketch's bookkeeping** [p. 14,
verbatim: `(Q + V log⁴Q/R)Σ|βᵥ|²`]. The log⁴-vs-log³ discrepancy against the
proposition statement is visible in the text itself; the statement's `log³`
with `√R` in place of `R` reflects a parameter rebalancing the sketch does
not perform (recorded exactly as it stands, per the extraction standard).

**Step 5 — the u-part: split into deviation and mean** [p. 14]:

```
Σ_{q≤Q} Σ_{(h,q)=1} ( Σ_{u≡h(q)} |αᵤ| )²  ≪  Σ_{q,h} ( |cls(u)| − (1/φ(q))Σ_{(u,q)=1}|αᵤ| )²  +  Σ_{q,h} ( (1/φ(q))Σ_{(u,q)=1}|αᵤ| )²
```

(a deviation/mean split of the NONNEGATIVE sequence `|αᵤ|` — note the classes
here are all `h` coprime, and the mean is the coprime mean of `|α|`).

**Step 6 — the mean term: elementary totient bookkeeping** [pp. 14–15,
verbatim]. The `h`-sum gives `φ(q)` copies:

```
Σ_{q≤Q} (1/φ(q))·( Σ_{(u,q)=1} |αᵤ| )²  ≤  Σ_{q≤Q} (1/φ(q))·U·Σᵤ|αᵤ|²  ≪  U·log Q·Σᵤ|αᵤ|²
```

where Cauchy–Schwarz `(Σ_{(u,q)=1}|αᵤ|)² ≤ U·Σ|αᵤ|²` is per-modulus and the
crucial input is `Σ_{q≤Q} 1/φ(q) ≪ log Q`, proved in the text elementarily:
`1/φ(q) = (1/q)∏_{p|q}(1−1/p)⁻¹ ≪ (1/q)∏_{p|q}(1+1/p) ≤ (1/q)Σ_{d|q}1/d`,
then `Σ_q (1/q)Σ_{d|q}1/d = Σ_{d≤Q} 1/d² · Σ_{m≤Q/d} 1/m ≪ log Q`. —
**Exactly the arithmetic of the project's machine-checked Brief-54 divisor
lemmas (L1/L2 family)** — the project HAS this input.

**Step 7 — the deviation term: consumption of Theorem 7.2 part 1** [p. 15,
verbatim]: "The first term can be bounded using the first part of the
Coprime Large Sieve, similarly as above, showing it is
`≪ (Q + U log Q)Σᵤ|αᵤ|²`." — the dyadic q-weight multiplication trick of
Step 4 applied to part 1 of Theorem 7.2, with the dyadic summation now
costing one logarithm (hence `U log Q`). **This is the exact consumption
site of part 1 — the project's machine-checked Theorem 22** (constant-1
sharp form more than suffices inside `≪`).

**Step 8 — assembly** [p. 15, verbatim]:

```
total ≪ √( (Q + U log Q)Σ|α|² · (Q + V log⁴Q/R)Σ|β|² )
      ≪ ( Q + √(QU log Q) + √(QV log⁴Q/R) + √(UV log⁵Q/R) ) · √(Σ|α|²Σ|β|²)
```

"which is good enough for the weaker bound that we said we would prove." ∎

### §14.6.1 The weak/strong question, answered with evidence

**The weaker bound suffices only for the small-power range of `q`; the full
BV range needs the strong bound.** Evidence, verbatim [p. 13]: the weaker
bound "would suffice to prove the Bombieri–Vinogradov theorem **with the sum
over `q ≤ √x/log^B x` replaced by a sum over `q` up to a small power of
`x`**". The arithmetic: in the weaker bound the middle term is
`√Q·√(U+V)·log²`; at the BV edge `Q ≈ √x` with `U,V` near `x`-scale this term
is of order `x^{3/4}`·polylog·(mass factors) — acceptable only when `Q` is a
small power of `x`; the strong bound removes the `√Q` factor and reaches the
full range. Harper's reason the strong bound is out of reach of the sketch,
verbatim: "The proof of the stronger bound would require us to **look inside
the proof of Theorem 7.2**, which we omitted." — i.e. the strong form does
NOT follow from part 2 as a black box; it requires the internal structure of
the missing proof (the bilinear second-moment treatment applied to both
variables symmetrically, in the manner of Koukoulopoulos' Theorem 26.6,
rather than the crude mean/deviation split of Step 5).

## §14.7 WS2 item 2 — the frozen `bilinearDistribution_obligation` fidelity verdict

The frozen obligation (`CharacterObligations.lean`, verbatim in §9) is
compared against what the extracted proofs deliver, point by point:

1. **Shape and strength**: the obligation targets Harper's **strong** form
   exactly — `Q + √(U+V)·log²(QUV) + √(UV)·log³Q/√R` — matching the
   proposition as STATED. ✓ faithful to the literature statement.
2. **Consumability through Harper's proof**: **fails as stated** — Harper's
   written proof delivers only the weaker bound, and the strong bound
   requires the internals of Theorem 7.2's proof, which is written nowhere.
   A black-box discharge of Theorem 7.2 part 2 would NOT suffice even if
   part 2 were fully formalized: the consumption is proof-internal. This is
   a finding, stated plainly per the spec.
3. **The alternative classical path exists and is fully written**:
   Koukoulopoulos' Theorem 26.6 machinery — general-sequence, first-moment,
   bilinear, fully proved in the book — provides a different discharge route
   for the same obligation: expand the class deviation over characters
   (orthogonality, finite), split conductors, bound large conductors by the
   26.6-form bilinear sieve estimate and small conductors by the
   equidistribution input. This path does not pass through Harper's 7.4 at
   all, and every piece of it is written in the accessible literature — but
   for the bilinear large-sieve core only; the small-conductor input passage
   is the same translation gap as in §14.4 Piece 4.
4. **The `log³` vs `log^{3/2}` question**: verified at proof level now, not
   just statement level — the written proof's own bookkeeping produces
   `log⁴`/`log⁵` forms (Steps 4 and 8), reconciled with the statement's
   `log³` only through parameter rebalancing the text does not perform.
   The frozen obligation's `log³` matches the proposition STATEMENT; whether
   the underlying mathematics delivers `log³` exactly is part of the same
   missing-proof question — the obligation's existential constants `C₁ C₂
   C₃` correctly absorb this uncertainty at the interface.
5. **The hypothesis shape**: the obligation's input matches Harper's exactly
   (pointwise, all coprime classes, `r ≤ Q`, coprime mean, `R⁴` strength in
   root-mass units). ✓ verified verbatim.

**Verdict, stated plainly**: the frozen obligation is faithful to the
literature statement. It is NOT consumable through any proof that exists in
the accessible literature as written — the strong form needs either the
unwritten internals of part 2 or the 26.6-path assembly whose
equidistribution-input passage is the same unwritten translation. This is
the unresolved fact at the exact point of consumption; it is not a defect of
the obligation — the obligation correctly states the literature's claim.

## §14.8 A structural finding, recorded undeveloped — the additive route

Harper–Soundararajan's Proposition 4 (`qV(q;A) = Σ_{d|q}H(d;A)`, read in full
in Brief 56) rearranges the coprime variance into additive coprime energies
`H(d)` at the DIVISORS — and coprime additive energies are exactly what
Corollary 5.6 / the project's Theorem 20 bounds. **If the equidistribution
propagation can be arranged on the additive side through this identity, no
Dirichlet characters enter the part-2 mechanism at all.** This is a
candidate arrangement observed during extraction — recorded as a finding per
the hard gate, not developed, not costed. Its status: the small-moduli input
would need to propagate into the additive energies through the same
cancellation engine (T5 has an additive unit-group analog); the obstruction
mapped in Brief 55/56 (the Ramanujan off-diagonal mass) sits exactly here.
Nothing more is claimed.

## §14.9 WS2 item 3 — the consumption map onto project theorems

| extracted step | consumes | project status |
|---|---|---|
| 7.4 Step 1 worst-class reduction | nothing — finite algebra | would be glue |
| 7.4 Step 2 convolution decomposition | nothing — finite bijection | would be glue |
| 7.4 Step 3 triangle/CS separation | nothing — finite algebra | would be glue |
| 7.4 Step 4 v-part dyadic variance | **Theorem 7.2 part 2** — the unwritten proof | no target registered |
| 7.4 Step 5 deviation/mean split | nothing — finite algebra | would be glue |
| 7.4 Step 6 mean term | `Σ_{q≤Q}1/φ(q) ≪ log Q` | **machine-checked, Brief 54 (L2 family)** |
| 7.4 Step 7 u-part deviation | **Theorem 7.2 part 1** | **machine-checked, Brief 57 (Theorem 22)** |
| part-2 Piece 1 variance expansion | variance identity | machine-checked, Brief 53 |
| part-2 Piece 2 conductor regrouping | conductor reorganization + dilation expansion | machine-checked, Briefs 53/54 |
| part-2 Piece 3 cancellation engine | character orthogonality + class decomposition | orthogonality in mathlib; decomposition machine-checked |
| part-2 Piece 4 dilation pieces | **NOTHING — the precise gap** | the unwritten arrangement |
| part-2 Piece 5 large-conductor sieve | primitive-character large sieve | machine-checked, Brief 52 |
| part-2 Piece 6 aggregation | divisor/totient arithmetic | machine-checked, Brief 54 (L1–L7 family) |

The orphan accounting, honestly: for the part-2 mechanism as Harper frames
it, essentially ALL of the Brief 51–54 machinery has consumption sites —
the character sieve (Piece 5), the variance identity (Piece 1), the
conductor reorganization and dilation expansion (Piece 2), the divisor
arithmetic (Piece 6 and 7.4 Step 6). The machinery is orphaned no longer —
IF the character route is taken. The one missing piece is exactly Piece 4:
the small-conductor dilation arrangement, which exists in no text.

## §14.10 Additional literature evidence — the general-sequence variance landscape

Two items beyond the spec's candidate list, checked in one bounded step and
recorded for completeness:

**Harper 2024** (arXiv:2412.19644, *Simple BDH type asymptotics for general
sequences*, 23 pp., downloaded and read at the introduction). The state-of-
the-art survey of the general-sequence variance literature, by the same
author: the "axiomatic" general-sequence treatments (Vaughan 1998 [24],
Hooley's Criterion U and successors) assume **infinitary** equidistribution
hypotheses — `A(z;q,a) = zf(q,(a,q)) + O(z/Ψ(z))` for ALL `z ≥ 1` and all
moduli simultaneously — and derive variance **asymptotics** (main terms plus
error terms), a different mathematical object from Harper 7.2 part 2's
finite-window large-sieve improvement. The paper's own upper-bound methods
are described as elementary (corroborating the Brief-56 direction). The
equidistribution-conditional improvement in finite-window root-mass shape —
the exact form the project needs — appears nowhere here either.

**Hooley's BDH survey lineage** (hrj.episciences.org, surface-checked):
sequence-specific variance refinements throughout, consistent with the
verdict.

The literature search is closed: the verdict of §14.3.1 stands with the
strongest available evidence — the theorem exists as a statement only in
Harper's lecture notes, its proof in no accessible text, and the surrounding
research literature is organized around different objects (primes-specific
mechanisms; infinitary-axiom asymptotics).

## §14.11 WS3 — the arrangement assessment and the re-scoping account

**Entry condition, honestly evaluated**: WS1 and WS2 have produced complete
extractions of everything the literature contains — the additive template in
full, Proposition 7.4 in full, the classical distributed mechanism in full,
the translation inventory complete with every piece's project status. They
have NOT produced a complete extraction of part 2's proof, because that
proof exists in no accessible source — the brief therefore closes in the
**unresolved-extraction** outcome for the part-2 mechanism proper, and per
the spec this section contains no pretend arrangement and no fake costing.

### §14.11.1 The precise account of what remains unclear — which step, in which source

Exactly one step is missing, named with full precision:

**The small-conductor dilation arrangement (Piece 4 of §14.4).** When the
variance is expanded over characters, regrouped by conductor, and the
primitive sums at small conductors are bounded through the orthogonality
cancellation fed by the equidistribution input, the INDUCED sums at moduli
`q = dm` are not the primitive sums: they are Möbius-dilation combinations
`Σ_{e|m} μ(e)χ*(e)T_e(χ*)` whose pieces are character sums of dilated
subsequences. The input hypothesis constrains the original sequence in
classes — nothing in any opened text says how the dilated pieces are
bounded, how the divisor-multiplicity is amortized across `q ≤ Q`, and
whether exactly `log³Q` suffices. In every classical treatment this step is
void (primes support: Davenport's correction is a sum over prime divisors)
or absorbed into a stronger input (Koukoulopoulos' Theorem 26.4 includes the
coprimality restriction in the input itself — an input shape Harper's
hypothesis does not provide). In which source: none. Evidence: §14.3
verbatim extractions.

Secondary unwritten items: the exact exponent bookkeeping (`log³` vs the
`log⁴`/`log⁵` visible in Harper's own 7.4 sketch arithmetic, reconciled by
unwritten rebalancing), and the strong-form passage inside 7.4 (the
bilinear second-moment treatment of both variables — written for the sieve
core as Koukoulopoulos 26.6, its marriage with equidistribution input
unwritten for general sequences).

### §14.11.2 The elementary-attack check (standing policy, one bounded step)

Before accepting that deep machinery is needed for the missing piece, the
elementary possibilities were assessed at inventory level — assessment only,
no derivation, per the hard gate:

1. **The dilation pieces admit trivial Cauchy–Schwarz bounds** losing only
   divisor-multiplicity factors, and the target carries `log³Q` of slack.
   Whether trivial bookkeeping amortized across `q ≤ Q` closes the
   arrangement is exactly the unwritten proof — it cannot be settled without
   attempting it, which the gate forbids. Recorded as the precise question.
2. **The additive route (§14.8)** would bypass characters entirely: the
   divisor-lattice identity `qV(q) = Σ_{d|q}H(d)` plus coprime additive
   energies bounded by the additive large sieve (project Theorem 20,
   machine-checked). The equidistribution input would need to propagate
   into the additive energies through the same cancellation engine; the
   Brief-55/56 Ramanujan off-diagonal obstruction sits exactly here. Also
   unsettleable without an attempt.
3. **The small-moduli end IS elementary in the additive template** (Lemma
   6.10's small-`r` treatment is pure finite algebra given the input), and
   the cancellation engine (Piece 3) is exact orthogonality in the character
   frame — the depth of the missing piece is bookkeeping depth, not
   analytic depth: it is the kind of step the project has repeatedly found
   closable once attempted in earnest, but that is a statement about the
   project's history, not about this proof.

### §14.11.3 The re-scoping options, back to the reviewer

Stated plainly, with honest cost characterizations — no fake line counts:

**(a) A reconstruction brief for the missing piece.** The project writes the
small-conductor dilation arrangement itself, guided by the extracted
template, with `log³Q` slack to spend and the trivial-bookkeeping candidate
as the first attack. This is original proof-construction, not extraction —
a change of discipline requiring explicit reviewer approval. Cost honestly
unbounded: the Brief-55 fracture is the cautionary precedent, the Brief-56
elementarity the encouraging one. If it closes, everything downstream is
consumption of machine-checked machinery (§14.9's map).

**(b) A bounded additive-route investigation first.** Symbolic+numeric paper
work only (the Brief-55 discipline), testing whether the divisor-lattice
identity plus the additive sieve can carry the propagation — potentially
avoiding the character machinery entirely. Bounded by construction; produces
either a candidate arrangement or a documented obstruction.

**(c) Literature escalation, round 2.** Friedlander–Iwaniec *Opera de
Cribro*, Iwaniec–Kowalski ch. 17–18, Vaughan's 1998 papers, Bombieri's 1965
original — none acquired (paywalled/library-only); the evidence that any of
them writes Harper's exact finite-window form is weak (the Harper-2024
survey frames the literature exactly as §14.10 records), but a reviewer with
institutional access could settle it definitively.

**(d) Re-targeting to the weaker 7.4 is NOT a workaround** — recorded
because it is the obvious false exit: even the weaker Proposition 7.4
consumes Theorem 7.2 part 2 directly (Step 4), so no form of the type-II
estimate escapes the missing piece.

**(e) Advance independent fronts meanwhile.** Vaughan's identity is pure
finite algebra, fully written everywhere, needed regardless of how the
type-II question resolves; Siegel–Walfisz is the other missing input
irrespective of route. Neither is blocked on Piece 4.

**The brief's recommendation is not the brief's to make** — the hard gate
exists because extraction and invention are different disciplines, and
choosing among (a)–(e) is exactly the reviewer's re-scoping call.

### §14.11.4 The conditional decomposition — what the proof briefs would be, per branch

WS3 item 1 asks for the decomposition into proof briefs with honest costing.
Since the entry condition failed for exactly one piece, the decomposition is
stated conditionally per re-scoping branch — with costing only where the
extracted material supports it, and explicit non-costing where it does not.

**Pieces common to branches (a) and (b), costable with evidence** — the
Proposition 7.4 glue, given its inputs as hypotheses or theorems:

- *The convolution decomposition and worst-class reduction* (Steps 1–2):
  finite bijection combinatorics over finsets — comparable in kind to the
  Brief-57 finite algebra, though larger in scope; evidence-based estimate
  300–600 lines. The bijection `h ↦ a_q·h⁻¹` on coprime classes is a unit-group
  fact mathlib partially has.
- *The Cauchy–Schwarz separation* (Step 3): the project's counting-CS engine
  (`norm_sq_sum_le_card_mul`, Brief 57) plus finset bookkeeping; 100–300 lines.
- *The mean term* (Step 6): consumes the Brief-54 totient arithmetic directly;
  the per-modulus CS exists; 200–400 lines of glue.
- *The u-part deviation consumption of Theorem 22* (Step 7): dyadic
  decomposition, the weight-multiplication trick, summation; 200–400 lines.
- *The v-part consumption* (Step 4): identical in form, with part 2 in place
  of part 1 — costed only as an interface, since part 2 itself is the gap.
- *Assembly* (Step 8): sqrt-expansion algebra; small.

Total for the 7.4 glue with both variance inputs given: of order 1000–2000
lines, one brief or two — the costing is evidence-based (Brief 57's 539 lines
for a strictly simpler single inequality is the calibration point) but
genuinely uncertain at the finset-friction level. **This decomposition is
the same in every branch — it is blocked only on the inputs, not on any
extraction.**

**Branch (a) — reconstruction of Piece 4**: the missing piece as a research
brief. No costing is offered — the spec's prohibition on fake costing applies
with full force to exactly this item. The only honest observations: the
target has `log³Q` of slack; the trivial-bookkeeping candidate exists; the
Brief-55 fracture is the cost of a wrong structural guess (a full brief);
the Brief-56/57 pair is the cost profile when the arrangement is right (one
extraction brief plus one 539-line proof brief).

**Branch (b) — the additive route**: one bounded investigation brief
(symbolic+numeric only, the Brief-55 discipline) before any formalization
commitment; cost bounded by construction. If the investigation produces a
candidate arrangement, a subsequent extraction-style brief would price the
formalization; if it closes in documented obstruction, that is the
deliverable.

**Branch (e) — independent fronts**: Vaughan's identity is pure finite
algebra, fully written in the notes [p. 15, extracted incidentally in the
7.4 reading]: `Λ(n) = Σ_{b|n, b≤y} μ(b)(log(n/b) − Σ_{c|(n/b), c≤z} Λ(c)) +
Σ_{b|n, b>y} μ(b)(log(n/b) − Σ_{c|(n/b), c≤z} Λ(c))` for `n > z` — a
divisor-sum rearrangement with no analytic content, costable at the Brief-54
scale of evidence (elementary divisor bookkeeping, machine-checkable
directly); Siegel–Walfisz is out of scope here and priced nowhere in this
project yet.

## §14.12 The extraction completeness declaration

Per the spec's report requirements: the extraction is complete for every
item the accessible literature contains — statements (positional), the
additive template (line by line), Proposition 7.4 (line by line), the
classical mechanism in distributed form (verbatim at the key steps), the
consumption map (exact). It is unresolved for exactly one named step, with
the evidence that the step exists nowhere accessible. Nothing in this
section is a proof; no arrangement step was attempted; the honesty frame is
unchanged — nothing distributional is proved, no new lower bound exists, the
Brun survivor count remains the project's only unconditional lower-bound
result.

## §11c Obligation-register update (Brief 58, after WS2/WS3)

**No adjustments, no new registrations — verification recorded per the
freeze protocol.** The fidelity audit of WS2 (§14.7) found
`bilinearDistribution_obligation` **faithful to the literature statement** —
the strong form of Harper's Proposition 7.4, matching exactly. The
consumability failure documented there is a property of the literature (the
strong form's proof requires internals of a proof written nowhere), not a
defect of the frozen statement: the obligation correctly registers what the
literature claims, and its existential constants `C₁ C₂ C₃` already absorb
the constant-level uncertainty. It is therefore unchanged.

**Theorem 7.2 part 2 is deliberately NOT registered as an obligation in this
brief**, and the reasoning is recorded: (i) the brief closed in the
unresolved-extraction outcome — the re-scoping question is explicitly
returned to the reviewer, and registering a target pre-commits part of that
scoping; (ii) the exponent bookkeeping in Harper's own proof sketch produces
`log⁴`/`log⁵` shapes reconciled with the statement's `log³` only by unwritten
parameter rebalancing — so even the exact target shape (literal `log³Q/R` vs
an existential-constant form) is genuinely open, and a literal registration
risks pinning an unprovable-in-that-shape statement; (iii) nothing is
blocked by the absence, since no proof brief is being launched until the
reviewer chooses among the §14.11.3 options. The statement itself is
positionally pinned in §14.1 verbatim, ready for registration in whichever
shape the re-scoping selects.

`coprimeVarianceLargeSieve_obligation` remains discharged (Brief 57);
`characterLargeSieve_obligation`, `additiveToCharacterTransfer_obligation`,
`gaussSumNormPrimitive_obligation`, `conductorReorganization_obligation`
remain discharged (Brief 52); `bilinearDistribution_obligation` and the
canonical sharp `largeSieve_obligation` remain open, exactly as registered.


---

# §15 Brief 59 — the frame decision: four routes to the type-II input, compared on evidence

*Audit and analysis only. No proof of any step is formalized in this brief;
no Lean file is touched; nothing distributional advances; the honesty frame
is unchanged. Every statement is literature extraction with exact citations,
paper-level analysis honestly marked, or a decision record.*

## §15.1 WS1 — Koukoulopoulos' Theorem 26.6, extracted completely

**Statement** [GSM 203 preliminary author PDF, p. 283, verbatim]: Let `f`
and `g` be arithmetic functions supported on `[1,M]` and `[1,N]`. For
`x, Q ≥ 1`,

```
Σ_{q≤Q} Σ*_{χ mod q} (q/φ(q)) · max_{y≤x} | Σ_{n≤y} (f∗g)(n)χ(n) |
   ≪ ( √(MN) + √(MQ) + √(NQ) + Q² ) · (log x) · ‖f‖₂ ‖g‖₂
```

where `*` runs over primitive characters and the norms are the ℓ² norms of
the coefficient sequences.

**Coefficient and sequence hypotheses**: none beyond arbitrary complex-valued
arithmetic functions with the stated supports — a completely general
sequence pair. No coprimality restriction, no multiplicativity, no
equidistribution input, no positivity.

**The proof, step by step** [pp. 283–284, extracted in full]:

1. *Support reduction*: since only `n ≤ x` matter, replace `f` by
   `f·1_{[1,x]}` etc., so `M, N ≤ x` without loss. Trivial.
2. *The obstacle, verbatim*: the variables are tangled in the convolution
   indicator `1_{mn≤y}`, and the maximum over `y` must be handled. Both are
   resolved "simultaneously by an application of Perron's inversion formula."
3. *Discretization*: `mn ≤ y` iff `mn ≤ ⌊y⌋ + 1/2`, so the max reduces to
   half-integer values `y = k + 1/2`, and then `|y − mn| ≥ 1/2` for all
   integers `m,n` — the log-in denominator of Perron's error is bounded below
   by `≫ 1/x`.
4. *Perron truncation* [Lemma 7.1, exact statement extracted in §15.3 below]
   with `α = 1/log x`, `T = x²`:
   ```
   Σ_{m,n} f(m)χ(m)g(n)χ(n)1_{mn≤y}
     = (1/2π) ∫_{-x²}^{x²} F_t(χ)G_t(χ) · y^{α+it}/(α+it) dt
       + O( x⁻¹ Σ_m|f(m)| Σ_n|g(n)| )
   ```
   where `F_t(χ) = Σ_{m≤M} f(m)χ(m)/m^{α+it}`, `G_t` likewise. — **The
   decisive structural move: the twists `1/m^{α+it}` are absorbed into the
   coefficients.** The twisted sequence `c_m = f(m)/m^{α+it}` is just
   another complex sequence, and its ℓ² norm is at most `‖f‖₂` because
   `|m^{−α−it}| = m^{−α} ≤ 1`. Nothing about the sequence is used.
5. *Error control*: `Σ_m|f(m)| ≤ x^{1/2}‖f‖₂` by Cauchy–Schwarz (using
   `M ≤ x`), so the error term is `O(‖f‖₂‖g‖₂)` after the `x⁻¹` factor.
   Elementary.
6. *y-independence*: `|y^{α+it}| ≪ 1` and `|α+it| ≍ max{α,|t|}`, so the
   right side no longer depends on `y` — the max over `y` is discharged
   exactly here.
7. *The first moment becomes two second moments*: for each fixed `t`,
   ```
   Σ_{q≤Q}Σ*_{χ} (q/φ(q))·|F_t(χ)|·|G_t(χ)|
      ≤ √( Σ(q/φ)Σ*|F_t|² ) · √( Σ(q/φ)Σ*|G_t|² )
      ≪ √( (M+Q²)(N+Q²) ) · ‖f‖₂‖g‖₂
   ```
   by Cauchy–Schwarz and **two applications of Theorem 25.15 — one to the
   twisted `f`-sequence, one to the twisted `g`-sequence**. This is the only
   sieve input in the entire proof.
8. *The t-integral*: `∫_{-x²}^{x²} dt/max{α,|t|} ≪ log x` — one logarithm,
   exactly accounted. The `√(M+Q²)(N+Q²)` factor expands to
   `√(MN) + √(MQ) + √(NQ) + Q²`. ∎

**Delegation inventory — what Theorem 26.6 actually consumes**:

| input | nature | where proved | project status |
|---|---|---|---|
| Theorem 25.15, the multiplicative (primitive-character) large sieve, `Σ(q/φ)Σ*|S(χ)|² ≪ (N+Q²)‖c‖²` | general-sequence second moment | proved in the book ch. 25 via the Gauss-sum transfer from the additive sieve 25.11 | **machine-checked, Brief 52 — `characterLargeSieve_holds`, same shape at relaxed constant `πN+Q²`** |
| Lemma 7.1, Perron truncation `1_{y<1}` contour integral with error `y^{−α}/max{1,T\|log y\|}` | elementary complex analysis, self-contained | proved in the book, end of ch. 7 | not machine-checked; finite classical analysis |
| Cauchy–Schwarz, dyadic/support bookkeeping | finite algebra | — | machine-checked patterns exist |

**There is no Siegel–Walfisz, no prime-distribution input, and no
equidistribution hypothesis anywhere in Theorem 26.6 or its proof.** It is
a general-sequence inequality whose single non-elementary input is the
character large sieve.

## §15.2 WS1 — Theorem 26.4 and the delegation chain

**Statement** [p. 281, verbatim]: Fix `A, C ≥ 1`. If `x ≥ 3`, `U ∈ [1,x]`,
`V ∈ [e^{√log x}, x]`, `r ∈ ℕ_{≤x}` and `χ` is a character of modulus
`q ≤ (log x)^C`, then

```
max_{√x≤y≤x} | Σ_{n≤y} Λ♭(n)χ(n)1_{(n,r)=1} |  ≪_{A,C}  x/(log x)^A .
```

- **Coefficient/sequence hypotheses**: the sequence is `Λ♭` — the type-II
  piece of the von Mangoldt decomposition — **primes-specific, not general**.
- **The coprimality restriction `1_{(n,r)=1}` is inside the input** — the
  theorem asserts cancellation in the presence of the restriction directly.
- **Uniformity**: modulus `q` up to an arbitrary fixed log-power; `r`
  arbitrary up to `x` with no restriction beyond size — the uniformity in
  `r` is a strong feature.
- **Proof status**: NOT fully proved in the book. Verbatim: "The result is
  proven by a modification of the second part of the proof of Theorem 24.3.
  First, we open the convolution `Λ♭(n) = Σ_{kℓ=n}(1∗Λ_{>U})(k)μ_{>V}(ℓ)`.
  Then, we fix the congruence class of `ℓ (mod q)` and use Corollary 13.4.
  **We leave the details as an exercise.**"
- **The delegation chain**: Corollary 13.4 [p. 153, verbatim statement]:
  `Σ_{n≤x, n≡a(q), (n,m)=1} μ(n) ≪ x/(log x)^A` for `q ≤ (log x)^C`,
  `ω(m) ≤ exp{(log x)^{1−ε}}` — Möbius in arithmetic progressions with a
  coprimality restriction — proved in the book from Theorem 13.2 (mean
  values of multiplicative functions, Halász-type machinery) fed by **Theorem
  12.1 — the Siegel–Walfisz theorem** [p. 131]. This is exactly the
  classical interface: prime-distribution input at log-power moduli, with
  the coprimality restriction carried inside.

**Verbatim conclusion for WS1's critical comparison**: the K-frame has two
independent limbs. The type-II bilinear core (26.6) is general-sequence and
consumes only the character large sieve. The small-conductor limb (26.4) is
where prime-distribution input enters, in the shape "multiplicative-function
sums in classes to log-power moduli, with coprimality restrictions inside."


## §15.3 The exact input statements, for the record

**Theorem 25.15** [p. 276, verbatim]: Let `Q ≥ 1`, `H ∈ ℤ`, `N ≥ 1`,
`c ∈ ℂ^N` windowed at `(H, H+N]`. Then

```
Σ_{q≤Q} Σ*_{χ mod q} (q/φ(q)) · | Σ_{H<n≤H+N} cₙχ(n) |²  ≪  (N + Q²)·‖c‖₂²
```

over primitive characters. Proof in the book: for primitive `χ` mod `q` the
Gauss-sum expansion gives `S×(χ) = (1/G(χ))Σ_{a∈(Z/qZ)*} χ̄(a)S+(a/q)`
(Theorem 10.3 input), whence `(q/φ(q))Σ*|S×(χ)|² ≤ Σ_{a∈(Z/qZ)*}|S+(a/q)|²`
using `|G(χ)|² = q` for primitive `χ` and orthogonality in `a`, and the
additive large sieve Theorem 25.11 finishes. — **This is exactly the
transfer route the project machine-checked in Briefs 51–52**; the project's
relaxed constant `πN + Q²` against the book's implicit `(N+Q²)` is absorbed
in every downstream `≪`.

**Lemma 7.1** [p. 75, verbatim]: uniformly for `y > 0`, `α > 0`, `T ≥ 1`,
the truncated contour integral `(1/2πi)∫_{Re s=α, |Im s|≤T} y^{−s}/s ds`
equals `1` for `0 < y < 1` with error `O(y^{−α}/max{1, T|log y|})`, and
`1/2 + O(α/T)` at `y = 1`. Self-contained contour-shifting; proved at the
end of ch. 7. No analytic input beyond elementary complex analysis.

## §15.4 WS1 — the hypothesis-by-hypothesis comparison, and the critical question

**Theorem 26.6's complete non-elementary hypothesis inventory** — there is
exactly one entry:

| # | hypothesis/input of Theorem 26.6 | exact shape required | what supplies it | verdict |
|---|---|---|---|---|
| 1 | the primitive-character large sieve, second moment, general sequence | `Σ_{q≤Q}(q/φ(q))Σ*|S(χ)|² ≪ (N+Q²)‖c‖²` for arbitrary windowed complex coefficients | **the project's machine-checked `characterLargeSieve_holds` (Brief 52), same shape at relaxed constant — absorbed in `≪`** | discharged, in hand |
| 2 | Perron truncation, elementary | Lemma 7.1 shape — contour integral estimate, no analytic input | finite classical analysis; mathlib has the contour machinery; machine-checkable in principle, unmachine-checked at present | elementary, not a distribution input |

**The critical question, verbatim, answered**:

> **Can the project discharge every non-elementary hypothesis of Theorem
> 26.6 using the distribution inputs it already needs for Chen's theorem?**

**Yes — and vacuously so: Theorem 26.6 has no distribution hypotheses at
all.** Its unique non-elementary input is the character large sieve, which
the project already holds machine-checked in exactly the consumed shape.
No Siegel–Walfisz, no Chen input, no equidistribution hypothesis enters
Theorem 26.6 or any step of its proof. The answer is not "complete modulo
Siegel–Walfisz" — it is complete modulo nothing.

**The honest caveat that keeps this in proportion**: Theorem 26.6 is a
*character-sum* estimate, not a class-deviation estimate. The project's
type-II target (the frozen `bilinearDistribution_obligation` shape, or the
Chen-input shape) is the maximum over coprime classes of a bilinear
deviation. The bridge between the two objects — orthogonality expansion,
conductor regrouping, the coprimality restriction — is exactly where Brief
58's missing piece lives. Whether the K-frame's bridge avoids that missing
piece is not a question about Theorem 26.6; it is the question of WS2, and
it is answered there. What WS1 establishes is that the bilinear sieve core
itself is entirely in hand — if any bridge exists whose other inputs are
elementary, the K-frame bypasses the missing Harper argument completely.


## §15.5 WS2 — what well-factorability buys: the five convolution questions, answered with citations

**Sources opened for this workstream**: Koukoulopoulos GSM 203 ch. 26
(local, read at the mechanism); Matomäki–Shao, *Vinogradov's three primes
theorem with almost twin primes*, Compos. Math. 153 (2017), arXiv:1512.03213
v2 (downloaded in full, 41 pp.); the linear-sieve error-term structure as
transmitted verbatim in Matomäki–Shao's Lemma A.1 (their Appendix, citing
Friedlander–Iwaniec, *Opera de Cribro*, Theorems 12.19–12.20) and the
well-factorable definition as transmitted in Shao–Teräväinen
arXiv:2006.05954 (Definition 1.5, citing Opera de Cribro Lemma 12.16).
**Iwaniec's 1980 original (*Acta Arith.* 37, "A new form of the error term
in the linear sieve") is access-blocked** — no freely available PDF located;
its content is recorded here exclusively through those two independent
citation chains, both opened and read, and is flagged as second-hand
transmission accordingly.

### The verbatim questions

**(1) Which factor is associated with the prime variable?** In
Koukoulopoulos' Corollary 26.7 [p. 285, verbatim]: the dyadic decomposition
writes `Λ♭(n)1_{(n,r)=1} = Σ_j (αj ∗ βj)(n)` with
`αj(k) = (Λ_{>U} ∗ 1)(k)·1_{2^{j−1}<k≤2^j}·1_{(k,r)=1}` and
`βj(ℓ) = μ_{>V}(ℓ)·1_{ℓ≤x/2^{j−1}}·1_{(ℓ,r)=1}` — the α-factor carries the
prime-adjacent arithmetic structure (`Λ_{>U} ∗ 1`), the β-factor the
Möbius/sieve structure. In Matomäki–Shao's Hypothesis 6.3(1) [p. 15,
verbatim], the prime variable appears in a second, distinct position: as a
possible convolution factor of the modulus weight itself —
`λ = 1_{p∈[P,P′)} ∗ λ′` with `λ′` well-factorable — i.e. in the modern
Chen-input shape the prime variable can sit inside the *modulus-indexed*
convolution, not only inside the distributed sequence.

**(2) Which factor is summed over moduli or divisors?** In the conductor
regrouping [K pp. 282–283]: the modulus factors as `q = dm` with `d` the
conductor, and it is the multiplicity factor `m` whose coprimality
restriction enters the induced character sums — distributed into *both*
convolution coefficients (see Q4). In the well-factorable frame, the
modulus-indexed weight `λ` itself is the object factored as `γ ∗ δ` — the
divisor sum is rearranged over the convolution variables `d₁d₂`, with the
support split `[1,S]×[1,T]` chosen freely per the definition.

**(3) Does the factorisation permit rearrangement before taking absolute
values?** **Yes — this is exactly what it is for.** Verbatim evidence of the
mechanism at both levels: (a) in the sequence convolution, the exact
identity `1_{(kℓ,r)=1} = 1_{(k,r)=1}·1_{(ℓ,r)=1}` — multiplicativity of the
coprimality indicator — applied inside exact equalities, before any
absolute value appears: `(f∗g)(n)·1_{(n,r)=1} = (f·1_{(·,r)=1} ∗
g·1_{(·,r)=1})(n)`, visible in the construction of Corollary 26.7's
coefficients [p. 285]; (b) in the modulus convolution, the remainder sum
`Σ_d λ(d)·r(A,d)` with `λ = γ ∗ δ` rearranges as the bilinear form
`Σ_{d₁,d₂} γ(d₁)δ(d₂)·r(A,d₁d₂)` — signed, unseparated, cancellation intact —
and absolute values enter only after the inner variable sums are formed.
The rearrangement-before-estimation is the entire reason well-factorable
weights exist as a concept.

**(4) Does it provide cancellation or merely reduce multiplicities?**
**Neither — it is an exact algebraic identity, and that is precisely its
strength.** The coprimality factorization transfers the constraint into the
coefficients at zero cost: no Möbius expansion, no divisor sums, no
approximation of any kind. The cancellation in the estimates comes from the
same two sources as always — character orthogonality at small conductors,
mean-square sieve input at large conductors — and is unaffected. What the
convolution structure *eliminates* is the need to *detect* coprimality
inside the character sums — and detecting coprimality is exactly what the
Möbius dilation expansion (the Brief-55/58 obstruction) was for.

**(5) Which hypotheses from Iwaniec 1980 and Matomäki–Shao 2017 are actually
consumed?** Recorded exactly:

- **Iwaniec's linear-sieve error term** [transmitted as MS Lemma A.1, their
  Appendix p. 30, citing Opera de Cribro Thms 12.19–12.20]: the sieve
  inequalities read
  `S(A,z) ≤ XV(z)(F(s) + O(ε)) + Σ_{l<L(ε)} Σ_{d|P(z)} λ⁺_l(d)r(A,d)` and
  the lower-bound analogue, where **for each `l` the `λ±_l` are
  well-factorable functions of level `D`**, `L(ε) = e^{1/ε³}`, and the
  well-factorable definition is: `λ : [1,R] → [−1,1]` such that for *every*
  `ST = R` one can write `λ = γ ∗ δ` with 1-bounded `γ, δ` supported on
  `[1,S]`, `[1,T]` [definition verbatim in MS §6 and Shao–Teräväinen Def.
  1.5]. **Consumption consequence: a distribution input in the form "for
  every well-factorable `λ` of level `D`, the signed weighted sum
  `Σ_d λ(d)r(A,d)` is small" suffices EXACTLY for the sieve application** —
  the max-over-classes form is never needed downstream. This is a weakening
  of the required input shape, because the weights replace absolute values
  with rearrangeable structure.
- **Matomäki–Shao Hypothesis 6.3(1)** [p. 15, verbatim]: the actual
  Chen-input shape consumed in the modern literature — squarefree moduli
  coprime to the determinant twist `u₂(u₂v₁−u₁v₂)`, the prime-count in the
  sieved progression against its coprime expectation, saving
  `(log x)^{10}` against total mass, level `x^{1/2−ε}`, for `λ`
  well-factorable *or* prime-convolved well-factorable. Part (2) of the same
  hypothesis is the almost-prime analogue. — the exact interface the
  project would pin.

### §15.5.1 The decisive analysis — does the convolution structure defeat the dilation obstruction?

**Yes at the sieve side, exactly — with one residual question at the input
side, and the classical answer to it named.** Precisely:

1. **The sieve-side dilation obstruction is defused completely.** The
   §14.4 Piece-4 obstruction was: induced character sums are Möbius-dilation
   combinations whose pieces no input controls. In the convolution frame
   that expansion never appears: the induced sum `Σ_n c_nξ(n)1_{(n,m)=1}`
   with `c = f ∗ g` a convolution is *exactly* the primitive-character sum
   of the restricted convolution `(f_m ∗ g_m)`, and Theorem 26.6 applies to
   it uniformly — the estimate depends only on ℓ² norms, which restriction
   only decreases. The conductor-multiplicity bookkeeping then costs
   convergent or single-logarithm series: summing per-`m` applications of
   the 26.6 bound over `m ≤ Q` with weight `1/φ(m)`, the `√(MQ)`- and
   `Q²`-pieces carry the convergent weights `Σ1/(φ(m)√m)` and
   `Σ1/(φ(m)m²)`, and only the `√(MN)`-piece picks up `Σ1/φ(m) ≪ log Q` —
   one logarithm, absorbed in the existing polylogarithmic factors of every
   target shape in play. **No τ-weights, no chains, no intrinsic
   logarithm — the Brief-55 obstruction was an artifact of forcing the
   general sequence through the dilation expansion, exactly as Brief 58
   suspected but could not prove without attempting the arrangement.**
   *(This paragraph is paper-level arrangement analysis, honestly marked —
   the algebra is exact and the convergence arithmetic is elementary, but
   no step of it has been machine-checked or even fully written as a proof.)*
2. **The residual input-side question**: at small conductors the primitive
   sums must be small through the equidistribution input — but the sums in
   question are coprimality-*restricted*, and Harper's class input speaks
   about the original sequence only. **The classical answer is visible in
   the sources already extracted**: Theorem 26.4 has the restriction inside
   the input (`max_y|Σ Λ♭(n)χ(n)1_{(n,r)=1}| ≪ x/(log x)^A`, uniformly in
   `r`), and MS Hypothesis 6.3 is consumed in exactly the restriction-aware
   weighted form. In the classical chain this shape is natural because the
   small-moduli input is *proved* through type-I structure, where
   divisibility constraints are native. **The project's Chen-input
   interface should therefore be pinned in restriction-aware form** — not
   Harper's bare class input. This is a concrete interface-shape finding,
   and it costs nothing downstream: the type-I derivation of the input
   produces the restricted form directly.
3. **What well-factorability proper adds** — distinct from sequence
   convolution structure: the modulus weights in the remainder sum become
   rearrangeable convolutions, removing the max-form entirely from the
   consumption chain. The frozen `bilinearDistribution_obligation` is
   max-shaped (Harper's pedagogical form); the actual Chen consumption is
   well-factorable-shaped. **The frozen max-shaped obligation is therefore
   faithful to Harper but strictly stronger than the consumption requires**:
   the project's actual downstream consumption is well-factorable-weighted,
   and the classical machinery delivers the weighted form directly — a
   sharper version of Brief 58's fidelity verdict, and a direct input to
   the WS5 decision.


## §15.6 WS3 — the bounded Harper reconstruction test: the explicit budget arithmetic and the exact residual

Paper-level arrangement analysis per the spec — understanding-by-proving
recorded as a finding, never an undertaking. The four spec questions are
answered in order; the numerics are diagnostic only.

**The arrangement skeleton tested** (the natural one, forced by the
template): split the q-weighted variance sum by modulus size at `D₀` and by
conductor size within the character expansion of the large-modulus part.

- **Part A — small moduli `q ≤ D₀`, no characters.** The input at modulus
  `q` directly controls the variance at modulus `q`:
  `q·V(q) ≤ q·φ(q)·NΣ/R⁸`, summed to `≈ (D₀³/3)·NΣ/R⁸`. Against the budget
  `QNΣ·log³Q/R` this closes with large slack for any `D₀ ≲ R^{8/3}` — the
  input strength `R⁴` is more than sufficient here. **Closes cleanly.**
- **Part B — large moduli, large conductors `d > D₀`, sieve only, no
  input.** Conductor-regroup, apply the primitive-character sieve per dyadic
  conductor shell `[D, 2D]` to the coprimality-restricted primitive sums —
  legitimate because the restricted sequence `a_n·1_{(n,m)=1}` is just
  another sequence with no larger ℓ² norm, and the sieve is
  sequence-independent. Per shell the cost is `(cQ/D)(N + 4D²)Σ` with
  `Σ_{m≤Q/D} m/φ(m) ≈ cQ/D` (diagnostic: ratio stable ≈ 2.5·Y·log Y scale,
  one logarithm — see Q1 below); the shell series are geometric both ways —
  `N`-pieces dominated by the bottom shell `≈ QN/D₀`, `D²`-pieces by the top
  `≈ Q²`. The improvement shape `Q(Q + N/D₀)` requires `D₀ ≳ R/log³Q` —
  **compatible with Part A's `D₀ ≲ R^{8/3}` with a wide margin. Closes
  cleanly, conditional only on Part C.**
- **Part C — large moduli, small conductors `d ≤ D₀`.** The crux. The
  primitive characters of small conductor induce characters at moduli
  `q = dm` far above the input range, where the induced sums are
  coprimality-restricted primitive sums `T_m(ξ) = Σ_n a_nξ(n)1_{(n,m)=1}`.

**The exact point of failure — structural, not arithmetic.** Expand the
restriction by Möbius: `T_m(ξ) = Σ_{e|m}μ(e)ξ(e)T_e(ξ)` with `T_e` the
e-dilated character sums. One clean exact point in the expansion's favour:
since the character decomposition is over *coprime* classes mod `d`, pieces
with `(e,d) > 1` vanish exactly — a coprime class mod `d` contains no
multiples of any `e` sharing a prime with `d`. The `e = 1` piece is the
primitive sum, input-controlled by orthogonality cancellation. **But the
pieces with `e ≥ 2` are sums over multiples of `e` — and multiples of `e`
are disjoint from every coprime class modulo `ed`, so Harper's hypothesis,
which constrains only coprime-class deviations of the original sequence,
says literally nothing about them.** The input populations and the dilation
populations are disjoint sets of integers; there is no finite rearrangement
connecting them. This is not a loss to be amortized — it is an absence of
input.

**The trivial bounds confirm the gap is load-bearing.** Pricing the `e ≥ 2`
pieces trivially by per-class Cauchy–Schwarz, `|T_e|² ≤ (N/e + 1)·Σ`, and
aggregating with the multiplicity inversion (each `e` appearing in
`≈ Q/(de)` multiples): the convergent `Στ(e)/e²` tail is benign
(diagnostic: tail beyond `E₀ = 100` is 2.5% of the full sum), but the
leading `1/e` decay is too slow — the trivial treatment of the
small-conductor pieces alone aggregates to the scale of the entire
unimproved trivial bound before any saving. The cleanest comparison: the
sieve handles all large conductors at total cost `QNΣ/D₀`-scale, while the
trivial small-conductor bookkeeping costs more than that saving is worth —
so input control of exactly these pieces is essential, and it is exactly
what the hypothesis does not provide. (The precise tracking is
arrangement-dependent; what is arrangement-independent is that no
cancellation is available for these pieces from any input-free source.)

**The four spec questions, answered:**

1. **Can the divisor-multiplicity loss be absorbed by one logarithm?**
   Yes — diagnostic confirmation: `Σ_{m≤Y}τ(m)·m/φ(m) ≈ 2.5·Y·log Y` with
   ratio stable across `Y = 10³…10⁵`; the τ-loss is exactly one logarithm
   at constant ~2.5. The arithmetic is elementary and machine-checkable in
   principle (the Brief-54 divisor machinery is exactly this family).
2. **Does dyadic decomposition account for another?** Yes — both shell
   series in Part B are geometric in the right directions; the dyadic
   summation costs exactly one further logarithm where it does not
   converge outright.
3. **Does the existing L2 arithmetic supply the third?** Yes in principle —
   the φ-weight bookkeeping is precisely the machine-checked Brief-54
   family (`Σ1/φ ≪ log`, `m/φ` averages). The log³ budget structure is
   therefore coherent: one log for τ-multiplicity, one for dyadic shells,
   one for φ-weights.
4. **Is the resulting bound uniform in all parameters?** **No — the
   arrangement does not close, because Part C fails before uniformity
   questions are reached.** The logarithmic budget is not the obstruction;
   the obstruction is upstream of all bookkeeping.

**The exact residual, per the spec's requirement**: not a loss but a
missing input — the dilation pieces `T_e(ξ)` for `e ≥ 2` live on multiples
of `e`, a population disjoint from every coprime class, hence invisible to
Harper's hypothesis as stated; the trivial substitute exceeds the budget by
a factor of order `R·log D₀/log³Q` at the small-conductor step (Part C),
and no arrangement within the coprime-class-input frame was found in the
bounded attempt that escapes this. **Corollary observation, stated plainly:
if the input is strengthened to restriction-aware form — controlling the
sequence in coprimality-restricted and diluted classes — the obstruction
evaporates, but that strengthened input is exactly the K-frame's input
shape (Theorem 26.4 with `1_{(n,r)=1}` inside), not Harper's.** The H-frame
with Harper's literal input is therefore not merely unwritten — the bounded
test found a structural reason the literal input is insufficient for the
mechanism as Harper sketches it, which sharpens the Brief-58 verdict from
"unwritten" to "unwritten and non-mechanical": the translation is not a
routine exercise, whatever Harper's notes imply. (Recorded as a finding
from paper-level analysis; nothing here is machine-checked or claimed as a
proof of impossibility — a cleverer arrangement is not excluded.)

## §15.7 WS4 — the additive route: the bounded attempt, and the exact obstruction

The route: `qV(q) = Σ_{d|q}H(d)` (Harper–Soundararajan Proposition 4,
character-free), with `H(d)` coprime additive energies consumable in
principle by the additive large sieve (project Theorem 20, machine-checked)
— no Dirichlet characters anywhere. One bounded attempt was given to the
propagation of the equidistribution input into this frame.

**The obstruction, exact and doubled:**

1. **The energy pieces are not aligned with the input's centering.** `H(d)`
   involves the additive energies `Σ_{(b,r)=1}|S(b/r)|²` *and* the Ramanujan
   correction `(1/φ)|Σaₙc_q(n)|²`. The additive cancellation engine (Lemma
   6.10's T5) works on deviations from the *flat* mean `X/q`; the coprime
   variance is centered at the *coprime* mean. The mismatch is precisely
   the Ramanujan mass mapped in Briefs 55–56 — and the propagation of the
   input into that correction term is exactly the unmapped territory. The
   bounded attempt did not produce an arrangement controlling it; this is
   the same obstruction surface as Brief 55's, now wearing the input.
2. **The same population disjointness as WS3** — and this is the decisive
   doubling: the coprime additive energies are themselves built on
   coprimality detection (the `(b,r)=1` constraint couples to the sequence
   through units-group Fourier inversion), so the input-transfer problem
   reappears inside the additive frame in essentially the same shape. The
   route does not avoid the small-conductor input question; it re-encodes
   it.

**Binary verdict: documented kill for decision purposes** — not a proof of
impossibility, but a bounded-attempt failure with the obstruction named in
both layers. The additive frame is dominated by the K-frame on every axis:
its unique selling point (character-free machinery, Theorem 20 consumption)
does not materialize because the input-transfer obstruction is invariant
under the change of frame, while the K-frame's input shape answers that
obstruction classically.


## §15.8 WS5 — the decision, with evidence

**Entry condition met**: WS1–WS4 complete. The criterion ordering is the
reviewer's verbatim rule: weakest assumptions, exact theorem strength,
shortest defensible path to the Chen input. Existing-Lean-code reuse is
reported for information only and plays no role in the decision.

### §15.8.1 The criterion-by-criterion comparison

**Assumptions (weakest first).**

- *K-frame*: the type-II core (Theorem 26.6) assumes **nothing** beyond the
  character large sieve — no equidistribution input, no multiplicativity,
  no support condition. The small-conductor limb assumes restriction-aware
  equidistribution input at log-power moduli — and that input is needed for
  Chen's theorem regardless of frame, so it is not an additional assumption
  but the shared one. The convolution structure required of the sequence is
  not an assumption but a property the type-II decomposition provides.
- *H-frame*: requires Harper's coprime-class input — and WS3 found that
  input **structurally insufficient** for the mechanism; closing it would
  require strengthening to restriction-aware input anyway, at which point
  the assumptions strictly dominate the K-frame's.
- *Additive frame*: same input deficit, plus the unmapped Ramanujan
  correction propagation. Dominated.
- *Structured Chen/well-factorable frame*: not a separate assumption set —
  it is the input-shape component of the K-frame (see §15.8.2).

**Exact theorem strength.**

- *K-frame*: delivers the well-factorable-weighted log-power-saving input
  shape — exactly Matomäki–Shao Hypothesis 6.3's form, exactly what the
  linear sieve's error term (Iwaniec's well-factorable weights) consumes.
  No max-form strength is needed anywhere downstream; the weighted form is
  at the exact strength of the consumption.
- *H-frame*: even if closed, would deliver the max-form variance
  improvement — stronger than needed, at the cost of stronger-than-available
  input. Strength exceeding consumption is not a virtue here; it is the
  source of the obstruction.
- *Additive*: unclosed; hypothetical strength identical in kind to H-frame.

**Shortest defensible path to the Chen input.**

- *K-frame*: every mechanism piece is written in accessible literature and
  extracted — Theorem 26.6 fully proved (p. 283–284), the conductor split
  verbatim (pp. 282–283), the convolution factorization exact, the
  well-factorable error-term shape verbatim (MS Lemma A.1). The primitive
  character sieve — the sole non-elementary ingredient — is machine-checked
  in the project already. What remains is assembly glue and the input
  interface pin, both identified piece by piece.
- *H-frame*: the central mechanism exists in no text, and the bounded test
  found a structural obstruction in the literal input — the path is not
  merely long but absent.
- *Additive*: killed in the bounded attempt.

### §15.8.2 The decision table

| outcome | consequence | verdict |
| --- | --- | --- |
| Koukoulopoulos + SW inputs suffice | adopt the K-frame | **MARKED — the evidence closes this row** |
| well-factorability resolves the dilation problem | adopt the structured Chen/type-II frame | closes as the *enabling mechanism* of the marked row, not as a separate frame — the convolution factorization is exactly why the K-frame's bridge exists; both rows describe one frame, and the reviewer's one-row rule is served by marking the row that names the machine-checked-core route |
| Harper reconstruction closes within the logarithmic budget | retain the H-frame | does not close — structural residual (§15.6): the literal input is population-disjoint from the pieces it must control; the log budget itself is coherent but is not the obstruction |
| additive route closes | adopt the additive frame | documented kill (§15.7) — obstruction invariant under the change of frame |
| none closes | register the exact missing analytic input | not applicable |

**Decision: adopt the K-frame** — the type-II machinery of Koukoulopoulos
ch. 26 (Theorem 26.6 core, conductor split, convolution factorization),
consumption targeted in the well-factorable-weighted input shape of the
modern Chen literature (MS Hypothesis 6.3 form), small-conductor input
pinned in restriction-aware form at log-power moduli — the shape the
eventual type-I/Siegel–Walfisz derivation naturally produces.

### §15.8.3 Consequences of the decision, registered honestly

1. **The input interface is re-pinned.** The project's Chen-distribution
   input should be shaped: *for every well-factorable weight `λ` of level
   `D`, the signed weighted remainder sum is small* — with coprimality
   restrictions carried inside — rather than Harper's max-over-classes bare
   class form. This is a weakening of what would have been required, and it
   matches the consumption exactly.
2. **The frozen `bilinearDistribution_obligation` is not the target.** It
   is faithful to Harper (Brief 58) but max-shaped — stronger than the
   consumption requires and oriented at a mechanism now known to be
   obstructed. It is **not ill-formed and not wrong** — it remains a valid
   registration of the literature claim — but the K-frame path does not
   pass through it. Whether a weighted-shape obligation is registered is
   the next brief's scoping decision, not this one's (no obligations are
   registered or adjusted in this brief).
3. **Reuse inventory — for information only, per the tie-break rule.** The
   K-frame consumes: the character large sieve (Brief 52), the conductor
   reorganization and `changeLevel` machinery (Brief 53/54, in the exact
   regrouping step), the divisor-arithmetic family (Brief 54, in the
   multiplicity bookkeeping), the counting-Cauchy–Schwarz patterns
   (Brief 57). It does not consume: the variance identity or the dilation
   expansion in their coprime-variance roles (those were the H-frame's
   spine), nor Theorem 22 directly (the type-II path no longer passes
   through the variance improvement). This inventory played no role in the
   decision and is reported only because the spec requires it be separable
   from the decision.
4. **The Harper question remains intellectually open** — the WS3 finding
   (literal input population-disjoint from the dilation pieces) means
   either Harper's omitted proof uses a fundamentally different arrangement,
   or the notes' sketch is optimistic. The draft question is a report
   deliverable (§15.9), not a blocker: the K-frame decision stands on
   written literature regardless of the answer.

## §15.9 The draft question to Adam Harper (report deliverable only — not sent)

> *Professor Harper — a technical question about your Part III notes
> (Elementary Methods, notes 2). In Theorem 7.2 part 2, the variance
> improvement `Q(Q + N log³Q/R)` is stated under the coprime-class
> equidistribution hypothesis at strength `R⁴`, with the proof omitted
> ("translating from exponentials to Dirichlet characters"). In attempting
> the translation in detail I arrive at the following structural difficulty.
> After the variance is expanded over characters and regrouped by conductor,
> the induced character sums at moduli `q = dm` involve coprimality-restricted
> primitive sums, whose Möbius expansion in the restriction parameter
> produces dilated pieces `T_e` supported on multiples of `e`. For `e ≥ 2`
> these multiples are disjoint from every coprime residue class, so the
> hypothesis — which constrains only coprime-class deviations — does not
> control them, and trivial bounds for these pieces exceed the `log³Q/R`
> saving. Clearly the theorem as you state it either uses a different
> arrangement that avoids the dilation expansion at this point, or handles
> these pieces through a feature of the input I am missing. Could you
> indicate how the small-conductor induced sums are controlled in the proof
> you had in mind? I am not assuming the answer is elementary — only trying
> to locate the step, which does not appear in the literature I can access.*

*Delivery status: draft only. Sending requires the reviewer's explicit
approval and an available channel; it is not this brief's act, and nothing
has been or will be posted without that approval.*


## §11d Obligation-register update (Brief 59, after WS5)

**No registrations, no adjustments — verification recorded per the freeze
protocol.** The frame decision (§15.8) bears on the obligation register in
exactly one way, recorded here without action: the frozen
`bilinearDistribution_obligation` is faithful to Harper's statement (Brief
58, unchanged this brief) but max-shaped — strictly stronger than the
consumption the K-frame path actually requires, and oriented at a mechanism
(the variance-improvement route) that the bounded test found obstructed at
the literal input. It is not ill-formed and not contradicted; it remains a
correct registration of what the literature claims. The K-frame path does
not pass through it. Whether a well-factorable-weighted replacement
obligation should be registered — and in what exact shape — is the next
brief's scoping decision, taken with knowledge of the exact input interface
the Chen derivation will need; registering it now would preempt that pin.
`coprimeVarianceLargeSieve_obligation` remains discharged (Brief 57); the
Brief-52 character obligations remain discharged; `bilinearDistribution_obligation`
and the canonical sharp `largeSieve_obligation` remain open and unchanged.
No Lean file was created or modified anywhere in this brief.


## §16 Brief 60 — the K-frame interface, typed and audited

Brief 60 is an interface-and-scope brief: the only Lean content is the
compile-only contract `KFrameInterface.lean` (definitions and `Prop`
registrations — no proofs, no proof attempts, no obligation discharged).
Everything here is interface analysis; the honesty frame is unchanged.

### §16.1 WS1 — the typed contract, what was written

`lean/PsiQ2/SophieGermain/LowerBound/KFrameInterface.lean` — compiles clean
at the project pin. Contents, with the design decisions documented in the
file header (binder structure, coprimality placement, level and savings
parameterisation, verbatim source anchors, the NNReal-sup and `∀`-window
conventions):

1. `PrimeConvolvedWellFactorable lam P P' D` — the second coefficient class
   of MS Hypothesis 6.3(1), extracted as a named definition: `∃ lam'`,
   MS-well-factorable of level `D/P`, with `lam` the Dirichlet convolution
   of `primeRangeIndicator P P'` with `lam'`. The range hypotheses
   (`2P ≥ P' ≥ P`, `P ∈ [x^{1/10}, x^{1/3−ε}]`) stay at the use site,
   exactly as in the second conjunct of `wellFactorableBV_obligation` —
   the extraction is definitionally verbatim.
2. `typeIICharacterSum_obligation` — Koukoulopoulos Theorem 26.6 verbatim
   (p. 294): the primitive-character first moment of the truncated
   convolution, bracket `(√MN + √MQ + √NQ + Q²)(log x)‖f‖₂‖g‖₂`, implicit
   constant as `∃ C`. **Not a genuine analytic input** — the registration
   is the formalization target the costing prices.
3. `truncMangoldtAbove`, `truncMoebiusAbove`,
   `oneConvTruncMangoldtAbove`, `lambdaFlat` — the pieces of the opened `Λ♭`
   convolution, exactly as the source opens it (p. 292).
4. `restrictedTwistedSum`, `windowedMaxRestricted`,
   `RestrictionAwareSmallConductorInput` — the 26.4-shape predicate:
   restriction inside, log-power moduli, uniformity in the restriction
   parameter, windowed maximum.
5. `smallConductorInput_obligation` — the named genuine analytic obligation
   at the verbatim object `Λ♭`, with the source's exact quantifier nesting
   (`U, V` inside `∀ x`, the constant uniform over them).

**Reuse-verbatim register** (nothing re-registered): the weight classes and
rearrangement algebra of `WellFactorable.lean`; the whole consumption-side
catalogue of `AnalyticObligations.lean`. The frozen
`bilinearDistribution_obligation` is untouched, as the spec requires — the
register entry in §11d already records its relationship to the adopted
frame.

### §16.2 WS2 — the dependency map, every component classified

| contract component | classification | exact evidence |
|---|---|---|
| weight classes `WellFactorable`/`MSWellFactorable`, equivalence, rearrangement algebra | **discharged** — machine-checked finite algebra | `WellFactorable.lean`, Brief 48/48a |
| `dirichletConvC`, truncation and maximum operators | definitions — no mathematical content | this file |
| the character large sieve inside 26.6's proof | **discharged** — `characterLargeSieve_holds`; exact-shape verification below | Brief 52 |
| `typeIICharacterSum_obligation` | **elementary formalisation** — classical analysis and finite algebra on a discharged input; the Perron handling is the dominant uncertainty, costed in §16.4 | §15.1–15.4 extraction |
| `smallConductorInput_obligation` | **genuine analytic obligation** — literature supply: Corollary 13.4 (Siegel–Walfisz-strength Möbius-in-progressions input with coprimality restrictions); ineffective constants, no effectivity asserted | p. 292 proof direction |
| the linear sieve machine with well-factorable remainder (L3) | **elementary formalisation** — combinatorial sieve analysis; the sieve functions are classical continuous DDE solutions; no analytic input beyond the distribution inputs it consumes | MS Lemma A.1; Iwaniec 1980 Theorem 1 (now read direct, §16.3) |
| the Vaughan decomposition | **elementary formalisation — and required**: the dependency-map answer to the spec's explicit question is **yes** — the literature-derived K-frame assembly decomposes the prime sequence into convolution pieces of exactly the Vaughan family (Corollary 26.7's `αj = (Λ_{>U}∗1)·dyadic·1_{(·,r)=1}`, `βj = μ_{>V}·1·1_{(·,r)=1}`); the decomposition identity is pure finite algebra, independent in kind from every analytic input | Corollary 26.7, p. 285 |
| the coprimality factorization `1_{(kl,r)=1} = 1_{(k,r)=1}1_{(l,r)=1}` | elementary formalisation — finite algebra, not yet machine-checked | §15.5 |
| conductor reorganization, `changeLevel` machinery | **discharged** — machine-checked | Briefs 53/54 |
| divisor-arithmetic bookkeeping (`Σ1/φ ≪ log` family) | **discharged** — machine-checked at exact strengths | Brief 54 |
| the instance `L2` sieve-output estimates | consumed, not inputs — the chain target | `ChenSieveOutputChain.lean` |

**The exact-shape verification of the discharge claim** (spec: "at the
exact-shape level, not narratively"). Theorem 25.15 (re-extracted verbatim,
p. 281): window `H < n ≤ H+N` — integers of `(H, H+N]`, length exactly `N`;
primitive characters only; weight `q/φ(q)`; bound `≪ (N+Q²)‖c‖₂²` for
complex coefficients. The discharged `characterLargeSieve_obligation`:
window `Ico M (M+N)` — integers of `[M, M+N)`, length exactly `N` — the
same length-`N` window family under the reindexing `H = M−1`; the primitive
filter `χ.IsPrimitive` exact; the weight exact; complex coefficients exact;
the bound `(πN + Q²)` — a relaxation of the literature's `(N+Q²)` *in the
constant only*, immaterial because 26.6 consumes the sieve inside a `≪` —
the constant `C` of the obligation absorbs any fixed factor. **Verdict:
discharged at exact shape, constant-relaxed, the relaxation inert.**

**The Vaughan question, answered explicitly per the constraint**: yes, the
literature-derived proof requires it — Corollary 26.7's decomposition of
`Λ♭`-type objects into dyadic convolution pieces is the mechanism by which
the prime sequence acquires the convolution structure the type-II engine
consumes. It is finite algebra throughout: the identity is exact, no
analytic input enters it, and it interacts with nothing else — independent
in kind, required in fact. The constraint is satisfied because the
requirement is literature-derived, not convenience-derived.

### §16.3 WS3 — the Chen assembly audit against the typed interface

Sources re-opened for this audit: MS Lemma A.1 verbatim (extracted);
Iwaniec 1980 **now read directly** — correcting Brief 59's access record:
the paper (`tmp/iwaniec1980.pdf`, Acta Arith. XXXVII, 8pp.) was present in
scratch all along, scanned; Theorem 1 read at the page image. Its error
term is *already bilinear-factorized*: `R^ν(A,M,N) = Σ_{l<exp(8ε^{-3})}
Σ_{m<M,n<N} a^ν_{m,l}(M,N,ε)·b^ν_{n,l}(M,N,ε)·r(A,mn)` with coefficients
1-bounded, depending at most on `M, N, ε`, and the optional strengthening
`mn | P(z)`. The MS Lemma A.1 form — for each `l`, `λ±_l` well-factorable
of level `D` — is the Opera de Cribro repackaging (their citation: Thms
12.19–12.20); the count `L(ε) = e^{1/ε³}` vs Iwaniec's `exp(8ε^{-3})` shows
the refinement is not verbatim the 1980 original. **Audit note, stated
plainly: the well-factorable packaging is strictly the modern form — the
1980 theorem gives factorization at the chosen split with coefficients
depending on the split; the every-split universality of the well-factorable
definition is the Opera refinement. The project's registrations follow the
modern form, matching MS exactly — no hidden strengthening, since the
consumption (Hypothesis 6.3) is itself stated in the modern form.**

**The term-by-term threading** — the transformation spec's four chains
(`docs/sg_l3_transformation.md` §3) against the typed input:

| chain | consumes | typed registration | verdict |
|---|---|---|---|
| S1 `main_lower` | Hypothesis 6.3(1) **first case** — plain well-factorable, level `x^{1/2−ε}`, sieve level `D` identical | `wellFactorableBV_obligation` first conjunct | exact match — level, savings `(log x)^{-10}`, uniformity inside `∀ x` all verbatim |
| S2 `small_upper` | Hypothesis 6.3(1) **second case** — prime-convolved, level `x^{1/2−ε}/P` per block, `P ∈ [x^{1/10}, x^{1/3−ε}]` | `wellFactorableBV_obligation` second conjunct; the class now named `PrimeConvolvedWellFactorable` | exact match — the ranges are verbatim identical |
| T1 `triplesSmall_upper` | Hypothesis 6.3(2) `j = 1`, switched, sifting level `x^{1/6}` | `almostPrimeDistribution_obligation` first conjunct | exact match |
| T2 `triplesLarge_upper` | Hypothesis 6.3(2) `j = 2` | `almostPrimeDistribution_obligation` second conjunct | exact match |
| chains 3–4 densities | Hypothesis 6.3(3) non-concentration | `nonConcentration_obligation` | exact match |

**Mismatch findings, stated first per the spec** — there are two, both in
the safe direction, both already documented at their registration sites:

1. The obligations quantify over *all* odd squarefree moduli below level;
   the sieve consumes only `d | P(z)`. The typed input is **stronger than
   the consumption requires** — a surplus, not a deficit; nothing downstream
   must supply more than the literature already proves. (Brief 48 record.)
2. The savings `(log x)^{-10}` is consumed against the `L(ε) = e^{1/ε³}`
   multiplicity — a constant in `x`, so no additional log-power is needed;
   the threading is exact with no slack required. (Transformation spec §3.1.)

No deficit mismatch found: nothing in the consumption needs more than the
typed interface provides, and nothing in the typed interface is weaker than
the consumption at any point audited.

**The membership/decomposition obligations the consumption chain requires
as typed obligations** — the exact list, per the spec's hard rule (no
informal well-factorability claim substitutes):

1. For each `l < L(ε)` at each of the four sieve applications:
   `MSWellFactorable (λ±_l) D` at the matching level — **internal lemmas of
   the L3 machine**, since the weights are constructed by the sieve
   combinatorics (Lemma A.1's content includes their well-factorability);
   they are not analytic inputs but they are required typed proof
   obligations of the sieve formalization, costed in §16.4 item 3.
2. Chain 2's per-prime-block applications: the membership of the convolved
   weight in `PrimeConvolvedWellFactorable` at level `D/p` — again internal
   to the machine, now with a named target class.
3. The decomposition instantiations: when the bilinear method controls the
   factorized remainder, the factorization witnesses at each chosen split
   `(M, N)` must be produced from the universal quantifier of
   `WellFactorable` — pure extraction, no content, but explicitly required
   at each use site.
4. **The instance-sequence convolution obligations — the finding this audit
   exists to catch**: the supply-side engine `typeIICharacterSum_obligation`
   consumes *convolution* sequences. The instance remainder's sequence
   (primes in the progressions of the instance) is not a convolution — it
   becomes one only through the Vaughan-family decomposition. The typed
   obligations required: the decomposition identity itself (finite algebra),
   **and** the instantiation of `smallConductorInput_obligation` at each
   convolution piece — the obligation as typed covers the `Λ♭` family
   verbatim, which is exactly the prime-side piece family; for the
   *switched* almost-prime sums of chains 3–4, the rigid three-prime
   factorization of the `Bⱼ` values means the character sums factor into
   prime-supported pieces of the same family — the arrangement is
   literature-standard (MS establish their hypothesis for their own
   sequence by the same bilinear methods) but it is arrangement work the
   assembly must carry, not a new input in kind. Stated plainly: **the
   typed contract is sufficient for the consumption; the bridge work is
   arrangement, priced in §16.4, not missing input.**


### §16.4 WS4 — the costing, separated (entry condition met: WS1 typed, WS3 traced)

Calibration basis: Brief 57's 539 lines for well-understood finite algebra;
the analytic track's calculus files at 120–375 lines each; Brief 58's
conditional-glue costing of 1000–2000 lines for the (smaller) Proposition
7.4 assembly. All costs are honest estimates with the uncertainty named, not
commitments.

#### Item 1 — the 26.6 core: 1500–3000 lines, and the Perron investigation

**The Perron question, investigated as spec'd.** What 26.6 consumes is
Lemma 7.1 (re-extracted verbatim, p. 82): the truncated integral
`(1/2πi)∫_{Re(s)=α, |Im(s)|≤T} y^{−s}/s·ds = 1_{0<y<1} +
O(y^{−α}/max{1, T|log y|})`, uniformly in `y > 0, α > 0, T ≥ 1`. The
investigation outcomes:

1. **Its proof is not contour-free.** Re-extracted (p. 89): the proof
   deforms the segment into a rectangle and picks up the residue at
   `s = 0` — Cauchy's theorem for rectangles plus elementary piecewise
   estimation of the three moved sides. Mathlib state: no Perron formula
   exists anywhere in the pinned library (grep-verified — the superficial
   `perron` hits are unrelated); but rectangle contour integration, residue
   at a simple pole, and the real-variable estimation machinery all exist
   in principle. The cost is API friction and oscillatory-estimate glue,
   not missing mathematics: **500–1000 lines for the lemma alone**, the
   dominant single uncertainty of the engine. The lemma is classical
   analysis with no arithmetic input — elementary formalisation in the
   dependency map's sense, priced not waived.
2. **The project's Sobolev/Gallagher chain is not a substitute.** It
   converts maxima of *smooth* one-parameter families into integral
   averages; the truncation `y ↦ Σ_{n≤y}` is a step function and the
   coupling `kl ≤ y` it induces is an exact combinatorial constraint, not
   a smooth maximum. Verdict recorded plainly.
3. **The boundary-slab alternative is arrangement-uncertain.** Refined
   dyadic decomposition localizes the coupling `kl ≤ x` into thin boundary
   cells, which are then bounded trivially — no Perron anywhere — but the
   slab arithmetic is delicate (the trivial bound inside the slab is only
   log-thin at refined granularity) and no classical write-up of this exact
   avoidance is among the opened sources. Recorded as an unverified
   alternative, not a costed path: the Perron route is the canonical one
   and the one the literature writes.
4. **Dropping the max-over-`y` does not help.** The coupling `kl ≤ y` is
   present even at fixed `y = x` — the separation problem is intrinsic to
   the truncated convolution, independent of the maximum. The Chen
   consumption indeed needs no maximum (the `msBilinearRemSum` sums are
   full-length), but the Perron core is needed regardless. Honest negative
   finding, recorded so it is not rediscovered.

**The full engine costing**: Perron lemma 500–1000; oscillatory/integral
error bookkeeping feeding it 300–600; the twisted-sum algebra
(`F_t(χ), G_t(χ)` constructions and their support bookkeeping) 200–400;
the Cauchy–Schwarz assembly in mean square (patterns machine-checked,
application glue new) 200–400; the sieve application per piece (the input
discharged, the invocation glue new) 100–300; the half-integer truncation
reduction and the final integration bookkeeping 200–300. **Aggregate
1500–3000 lines**, dominant uncertainty the Perron lemma, second the
integration bookkeeping. No analytic input beyond the discharged sieve
anywhere in it.

#### Item 2 — the 26.4 small-conductor input: downstream of the genuine obligations, honestly not priced

Per the spec this is marked, not costed: `smallConductorInput_obligation` is
a genuine analytic obligation. Its literature supply chain (p. 292's proof
direction) runs: Siegel–Walfisz-strength zero-free input → Corollary 13.4
(Möbius in progressions with coprimality restrictions) → the 26.4
modification — every step analytic, carrying the documented ineffectivity.
**No formalisation cost is assigned because no formalisation path exists
that does not first discharge Siegel–Walfisz-strength input** — a research-
scale programme of its own, out of scope in perpetuity for the explicit-
constants discipline, exactly as the route document already records at the
SW wall. What this brief fixes is the exact shape of the target, which is
the deliverable.

#### Item 3 — the final Chen assembly, re-costed against the typed interface

The Brief-49 fork is unchanged in structure but now exactly junctioned.
Separated blocks:

1. **The BV assembly** — from the typed supply pieces
   (`typeIICharacterSum_obligation` discharged, `smallConductorInput_obligation`
   as input) to `wellFactorableBV_obligation` and
   `almostPrimeDistribution_obligation`: the character expansion of the
   remainder, the conductor split, the Vaughan decomposition of the
   instance sequence (finite algebra, machine-checkable independently),
   the convolution factorization algebra, the modulus-weight
   rearrangement (machine-checked pieces exist), the bookkeeping. The
   closest calibration is Brief 58's 1000–2000 for a smaller assembly;
   this is larger by the Vaughan and factorization blocks: **2000–4000
   lines**, conditional on the two inputs. No hidden analytic content —
   every input is typed.
2. **The L3 sieve machine** (path (a) of Brief 49, unchanged by this
   brief): sieve functions small-medium; combinatorial core medium;
   main-term conversion medium-large with the Mertens-strength question;
   the Iwaniec-1980 remainder reformation — now with the primary source
   read directly — weeks-to-months of exact combinatorics; the four
   instantiation chains with their chain-specific work as documented in
   the transformation spec. Aggregate unchanged: **multi-month but finite**,
   downstream infrastructure.
3. **The genuine analytic inputs** (path (b) — the irreducible core):
   `smallConductorInput_obligation` and its almost-prime/switched family —
   research-scale, ineffective, not priced.

#### Item 4 — the first theorem provable without new analytic assumptions

**Named exactly: `typeIICharacterSum_obligation` — the Koukoulopoulos 26.6
estimate.** Full input inventory, per the spec:

- the primitive character large sieve — **discharged**, machine-checked,
  exact-shape verified in §16.2;
- the Cauchy–Schwarz finite algebra — patterns machine-checked
  (`sum_mul_sq_le_sq_mul_sq` family, Brief 57 usage), application glue new
  but elementary;
- the conductor/primitivity infrastructure — machine-checked (Brief 52/53);
- the Perron truncation estimate — elementary formalisation, classical
  analysis, the costed dominant piece — **no arithmetic input**;
- everything else finite rearrangement.

This is the unique candidate at this junction: every other component of the
chain either is already machine-checked, or is finite algebra beneath
theorem grade, or requires the genuine analytic inputs. It is the next
proof brief's target candidate, recommended with the Perron-lemma-first
ordering the costing implies — the lemma is the only piece whose feasibility
in the pinned mathlib is not already evidenced inside the project, so it is
the correct first object to attempt, and its failure modes would be learned
at the smallest possible cost.


## §11e Obligation-register update (Brief 60, after WS5)

**New registrations** (compile-only `Prop`s in `KFrameInterface.lean`, all
axiom-audited standard-only):

- `typeIICharacterSum_obligation` — Koukoulopoulos Theorem 26.6 verbatim.
  **Formalization target, not an analytic input**: its only non-elementary
  dependency (the primitive character large sieve) is machine-checked.
  Status: open, the next proof brief's target candidate.
- `smallConductorInput_obligation` — Theorem 26.4's shape at the verbatim
  object `Λ♭`. **Genuine analytic obligation**: the interface the eventual
  type-I/Siegel–Walfisz derivation must supply; ineffective lineage; never
  an assumption in use. Status: open, research-scale downstream.
- `RestrictionAwareSmallConductorInput` — the sequence-parameterized
  predicate scheme; `PrimeConvolvedWellFactorable` — the named weight
  class. Definitions supporting the above.

**Relationship to the unchanged Harper registrations, recorded plainly**:
`bilinearDistribution_obligation` is untouched, faithful to Harper as
registered, and remains open — the K-frame path does not pass through it
(§15.8.3 item 2) but nothing about it is contradicted or superseded as a
literature registration. `coprimeVarianceLargeSieve_obligation` remains
discharged (Brief 57); the Brief-52 character obligations remain
discharged; `largeSieve_obligation` (the sharp canonical form) remains
open and is not downstream-critical at the relaxed constant. The
Brief-48 consumption-side catalogue (`wellFactorableBV_obligation` and
siblings) is unchanged and now exactly junctioned to the supply side
through this brief's audit. No frozen obligation was modified anywhere in
this brief.

## §17 Brief 61 — the type-II character-sum estimate, machine-checked in the form the proof gives

Brief 61 is a proof brief: it machine-checked the proof of Koukoulopoulos'
Theorem 26.6 following the fixed §15.1 arrangement literally, end to end,
with zero `sorry` and no rearrangement. The honesty frame is unchanged and
load-bearing: **this is a general-sequence inequality, not a distribution
estimate, with no prime content anywhere** — the objects are arbitrary
finite-support arithmetic functions, and nothing in the statement or the
proof mentions primes. The Brun survivor lower bound remains the project's
only unconditional lower-bound result.

### §17.1 The proved endpoint

`typeIICharacterSum_holds_QsqrtM`
(`lean/PsiQ2/SophieGermain/LowerBound/TypeII.lean`): for
`1 ≤ M`, `1 ≤ N`, `2 ≤ x`, `1 ≤ Q` and `f g : ℕ → ℂ` supported on
`[1, M]`, `[1, N]`,

```
Σ_{q≤Q} (q/φ(q)) Σ*_{χ mod q} max_{y≤x} ‖Σ_{n≤y} (f∗g)(n)χ(n)‖
  ≤ 150 · (√(MN) + Q√M + Q√N + Q²) · (log x) · ‖f‖₂ · ‖g‖₂
```

the sum over primitive characters only, the constant **150 explicit** —
there is no `∃ C` anywhere in the machine-checked statement. The sole
non-elementary input is the machine-checked character large sieve
`characterLargeSieve_holds` (Brief 52, relaxed constant — immaterial to
the `≪`-shape, exactly as the Brief-60 dependency map recorded), applied
twice per `t` through the twisted second moment.

### §17.2 The bracket discrepancy — the frozen obligation is not discharged

The frozen `typeIICharacterSum_obligation` (Brief 60) carries the bracket
`√(MN) + √(MQ) + √(NQ) + Q²`. What the proof arrangement produces is the
bracket `√(MN) + Q√M + Q√N + Q²` — weaker since `Q√M ≥ √(MQ)` for
`Q ≥ 1`. The reviewer's independent numerical test
(`review/independent_scoring/typeII-bracket-test.py`), using only rigorous
lower bounds on the left-hand side with a primitive-character test
sequence, found the ratio against the frozen bracket rising with `Q`
(0.096, 0.104, 0.124, 0.141 at `Q = 20, 40, 60, 80`, consistent with the
heuristic growth `√Q/log Q`) while the ratio against the `Q√M` form stays
flat (0.028, 0.021, 0.020, 0.019) — the frozen form is very probably false
as written, for every constant.

The source was re-opened for this brief. Theorem 26.6, book page 283
(GSM 203; the statement page, PDF page index 293 of the preliminary
version in circulation), prints the bracket

> `(√MN + √M Q + √N Q + Q²)(log x)‖f‖₂‖g‖₂`

with the second and third radicals' vinculums extending over `M` and `N`
**only** — verified at the glyph level: the vinculum over the first
radical covers both letters `MN`; the vinculum over the second ends before
the `Q` glyph begins, and likewise for the third. The verbatim reading is
therefore `Q` outside the radical — `√(MN) + Q√M + Q√N + Q²` — exactly
what the proof's own expansion `√((M+Q²)(N+Q²))` produces (proof, same
page) and what is machine-checked here. The extraction that fed the
frozen obligation misread the vinculum extents.

**`typeIICharacterSum_obligation` is not discharged — not in this brief,
not anywhere — and nothing downstream was touched.** How the frozen
obligation and its consumers are corrected is the reviewer's decision;
the consumption audit (the typed junction of Brief 60) may be affected,
so the correction is deferred to a later brief rather than improvised
here.

### §17.3 The explicit constant, with its derivation

The constant 150 is not fitted; it is collected:

1. **The main term.** `maxTruncated_le_uniform` contributes the per-pair
   factor `e²/2π` times the `t`-integral; `integral_inv_max_le` gives
   `∫_{-x²}^{x²} dt/max{1/log x, |t|} ≤ 2 + 6 log x ≤ 9 log x` for
   `x ≥ 2` (since `log x ≥ log 2 > 0.693 > 2/3`,
   `two_add_six_log_le_nine_log`). The twisted first moment contributes
   `√((Q²+2π⌊M'/2⌋)(Q²+2π⌊N'/2⌋))` times the `ℓ²` factors, which relaxes
   to `√((Q²+πM)(Q²+πN)) ≤ π·(√(MN) + Q√M + Q√N + Q²)` through the
   truncation `M' = min(M, x)`, the floor bound `2⌊M'/2⌋ ≤ M`, and the
   square-root expansion (`sqrt_sieve_factor_le` — with the
   vinculum-corrected bracket appearing exactly). Coefficient:
   `(e²/2π) · 9 · π = (9/2)e² ≈ 33.2508`.
2. **The Perron error.** The per-pair error `8e²(x+½)/x²` summed over the
   weighted primitive characters: the primitive count is at most `φ(q)`
   per modulus (`primitive_char_card_le`, mathlib's cardinality theory for
   Dirichlet characters at `HasEnoughRootsOfUnity ℂ`), so the moduli sum
   to at most `Q²` copies of the error. Cauchy–Schwarz converts the first
   moments, `√(M'N') ≤ x` absorbs the lengths, and `(x+½)/x ≤ 5/4` for
   `x ≥ 2` gives the `10e²` shape (`typeII_error_sum_le`). Conversion into
   the `log x` form multiplies by `log x/log 2 ≤ log x / 0.693` —
   coefficient `10e²/log 2 ≈ 106.587`.
3. **The sum.** `(9/2)e² + 10e²/log 2 ≈ 139.84 ≤ 150`
   (`typeII_constants_le_150`, machine-checked from `exp 1 < 2.7182818286`
   and `log 2 > 0.6931471803` with slack: the pieces are bounded
   separately by `34` and `107`).

### §17.4 The construction record, per workstream

- **WS1 — the truncated Perron lemma** (`lean/PsiQ2/Analytic/Perron.lean`,
  about 1500 lines): `perron_lemma` — for `0 < y`, `y ≠ 1`, `0 < α`,
  `1 ≤ T`, the mean `perronMean y α T` differs from `1_{y<1}` by at most
  `2·exp(−α log y)/max(1, T|log y|)`, with `perronMean_one_sub_half`
  covering `y = 1`. The proof is contour deformation on the rectangle
  with the removable singularity peeled off (`perronRemovable`, the
  update-of-`(exp w − 1)/w` construction), the horizontal and vertical
  boundary estimates by FTC on line segments, and the arctan elementary
  calculus — no contour-integration machinery beyond what the project
  already held. Verified by the reviewer from a fresh clone at the
  Brief-61 checkpoint protocol.
- **WS2 — truncation and expansion** (`TypeII.lean`): support reduction
  (`truncAt`, `maxTruncatedCharSum_truncAt`, `sum_norm_sq_truncAt_le`,
  `support_truncAt`); the half-integer discretization
  (`log_separation_half`, `numerator_bound`); the hyperbola rearrangement
  (`convC_truncated_eq_double_sum`); the twisted sums and the rectangle
  factorization; the per-pair Perron error `8e²Y/x²`
  (`per_pair_perron_error`); the expansion `mainTerm_eq_integral`
  (equation 26.12 verbatim).
- **WS3 — the mean-square assembly**: `maxTruncated_le_uniform` (per
  `(q,χ)`); `sum_norm_icc_le`; the twist absorption
  `twistExp_norm_le_one`; `twisted_second_moment` (the sieve application);
  `twisted_first_moment_le` (the per-`t` first moment);
  `twisted_integrand_integrable`; the `t`-integral `integral_inv_max_le`
  by piecewise FTC with the evenness reduction.
- **WS4 — the final assembly**: `primitive_char_card_le`,
  `typeII_error_sum_le`, `typeII_main_sum_le` (the interchange moving the
  finite `(q,χ)`-sum inside the `t`-integral, the pointwise first-moment
  bound, the integral comparison), `first_moment_factor_relax` (the
  bracket expansion), `typeII_constants_le_150`, and the endpoint
  `typeIICharacterSum_holds_QsqrtM`.

### §17.5 Obligation-register update (Brief 61)

| Obligation | Status after Brief 61 |
|---|---|
| `typeIICharacterSum_obligation` (frozen, Brief 60) | **Open — not discharged.** The frozen bracket `√(MN) + √(MQ) + √(NQ) + Q²` misread the source's vinculum extents and is very probably false as written (§17.2). The proved form is `typeIICharacterSum_holds_QsqrtM` — same binders and hypotheses, bracket `√(MN) + Q√M + Q√N + Q²`, explicit constant 150. Correction of the frozen obligation and its downstream consumers deferred to a later brief by reviewer decision. |
| `bilinearDistribution_obligation` | **Open** — untouched. |
| canonical `largeSieve_obligation` | **Open** — untouched. |
| `smallConductorInput_obligation` | **Open** — untouched; the genuine analytic input of the K-frame, unchanged by anything in this brief. |
| `coprimeVarianceLargeSieve_obligation` and the Brief-52 character obligations | Discharged previously; unchanged. |

No frozen statement was modified anywhere in this brief; the new
declarations were added alongside the frozen material exactly as the
established discipline requires.
## §18 Brief 62 — the consumption re-audit at the true bracket

Brief 62 is a correction-and-audit brief: no new mathematics anywhere in
this section. Brief 61 machine-checked Koukoulopoulos' Theorem 26.6 as
`typeIICharacterSum_holds_QsqrtM` — bracket `√(MN) + Q√M + Q√N + Q²`,
explicit constant 150 — and found that the frozen registration
`typeIICharacterSum_obligation` misread the source: it carries `√(MQ)` and
`√(NQ)` where book page 283 prints `√M·Q` and `√N·Q`, the vinculums of the
second and third radicals extending over `M` and `N` only. The frozen form
is strictly stronger than the theorem, and the reviewer's numerical test
indicates it is false for every constant. Brief 62 registers the corrected
obligation alongside the frozen one — `typeIICharacterSumCorrected_obligation`
in `lean/PsiQ2/SophieGermain/LowerBound/TypeIIBridge.lean`, the analogue of
the `largeSieve_obligation` → `largeSieveUniform_obligation` correction —
discharges it as `typeIICharacterSumCorrected_holds` (witness `C = 150`,
no new mathematics), and machine-checks the logical relationship
`typeIICharacterSum_obligation_implies_corrected`: the frozen form implies
the corrected one, since `√(MQ) ≤ Q√M` for `Q ≥ 1`. This section re-audits
every place where the project's analysis used the wrong bracket. The
honesty frame is unchanged: Theorem 26.6 is a general-sequence inequality,
not a distribution estimate, nothing about primes is proved, and the Brun
survivor lower bound remains the project's only unconditional lower-bound
result.

### §18.1 The site inventory

The grep of record (patterns `√(MQ)`, `√MQ`, `√(NQ)`, `√NQ`,
`sqrt (M * Q)`, `Real.sqrt ((M : ℝ) * Q)`, run over the repository at the
brief's base commit) finds the wrong bracket in exactly five analysis
sites, all in this document, plus the frozen registration itself
(`KFrameInterface.lean`, untouchable), the Brief-61 discrepancy records
(§17, the route pointer, the notebook — intentional and correct as
written), and the Brief-62 correction material itself. The five sites,
with the reviewer's table reproduced and confirmed:

| line (approx.) | section | use |
|---|---|---|
| 2534 | §14 | statement of 26.6 as first extracted |
| 3200, 3251 | §15.1 | the extraction and the proof's final step |
| 3469 | §15.5.1 | the conductor-multiplicity argument — the one substantive consumption |
| 3822 | §16.1 | the typed contract description |

### §18.2 The sites, one by one

**Site at line 2534 (§14, the first extraction).** As originally written:
the statement of Theorem 26.6 transcribed with bracket
`(√(MN) + √(MQ) + √(NQ) + Q²)·(log x)·‖f‖₂‖g‖₂`, marked as verbatim from
p. 283. Re-derived with the corrected bracket: the same sentence reads
`(√(MN) + Q√M + Q√N + Q²)·(log x)·‖f‖₂‖g‖₂`. **Verdict: survives
unchanged.** The site is a statement-of-record, not a consumption; the
analysis built on it there — the classification as a general-sequence
first-moment bilinear template, fully proved in the book, whose only
sieve input is the multiplicative large sieve — is bracket-independent.
The transcription itself is corrected by the erratum in
`docs/corrections.md`; the theorem the site points to is now
machine-checked in exactly the corrected form.

**Sites at lines 3200 and 3251 (§15.1, the extraction and the proof's
final step).** As originally written: the verbatim statement again at
line 3200, and at line 3251 the proof's final step — "the
`√((M+Q²)(N+Q²))` factor expands to `√(MN) + √(MQ) + √(NQ) + Q²`".
Re-derived: `√((M+Q²)(N+Q²)) = √(MN + MQ² + NQ² + Q⁴)`, and square-root
subadditivity gives `≤ √(MN) + √(MQ²) + √(NQ²) + √(Q⁴)`
`= √(MN) + Q√M + Q√N + Q²`. Note what this says about the misread: the
radicals in the unexpanded form carry `Q²`, not `Q` — `√(MQ²)` resolves
to `Q√M` by arithmetic, and there is no algebra path from the proof's own
expansion to `√(MQ)`. The corrected reading is not merely consistent
with the proof; it is the only reading consistent with it. **Verdict:
survives unchanged** — the step as re-derived is the same step, at the
same cost (nothing: it is a pointwise inequality), and the extraction's
surrounding analysis was already machine-checked end to end in Brief 61
at the corrected bracket.

**Site at line 3822 (§16.1, the typed contract description).** As
originally written: the description of item 2 of the typed interface —
"`typeIICharacterSum_obligation` — Koukoulopoulos Theorem 26.6 verbatim
(p. 294): the primitive-character first moment of the truncated
convolution, bracket `(√MN + √MQ + √NQ + Q²)(log x)‖f‖₂‖g‖₂`, implicit
constant as `∃ C`". Re-derived: the sentence accurately describes the
frozen registration as registered — the frozen object does carry that
bracket — so no transcription error exists at this site; what changes is
the status of the object described. The corrected contract is
`typeIICharacterSumCorrected_obligation` — same binders, same hypotheses,
same left side, bracket `(√MN + Q√M + Q√N + Q²)(log x)‖f‖₂‖g‖₂` — and it
is discharged. **Verdict: survives with a changed cost** in exactly one
respect: the sentence "(p. 294)"'s page anchor and bracket belong to the
superseded registration, and the contract the BV assembly now consumes is
the corrected one at explicit constant 150 — a strengthening of the
supply side, not a weakening: where the assembly costed an unspecified
`∃ C`, it now holds a machine-checked explicit constant. Nothing in the
threading changes shape; see §18.4.

**Site at line 3469 (§15.5.1, the conductor-multiplicity argument — the
one substantive consumption).** Treated in full in §18.3.

### §18.3 The conductor-multiplicity argument, re-derived

*As originally written* (§15.5.1 item 1): "summing per-`m` applications
of the 26.6 bound over `m ≤ Q` with weight `1/φ(m)`, the `√(MQ)`- and
`Q²`-pieces carry the convergent weights `Σ 1/(φ(m)√m)` and
`Σ 1/(φ(m)m²)`, and only the `√(MN)`-piece picks up `Σ 1/φ(m) ≪ log Q` —
one logarithm, absorbed in the existing polylogarithmic factors of every
target shape in play."

*The arrangement, read off the original text.* The weights as written fix
how `Q` enters per conductor: the per-`m` application has modulus range
`Q/m`. With the wrong bracket, the `√(MQ)`-piece per `m` is
`√(M·(Q/m)) = √(MQ)/√m` — hence the weight `Σ 1/(φ(m)√m)` — and the
`Q²`-piece is `(Q/m)²` — hence the weight `Σ 1/(φ(m)m²)`. This matches
the reviewer's expectation, confirmed against the text rather than copied.

*Re-derived with the corrected bracket.* Per conductor `m`, the
coprimality-restricted convolution `(f_m ∗ g_m)` has support inside
`[1, M]·[1, N]` with no larger ℓ² norms (restriction only decreases
them), and Theorem 26.6 at modulus range `Q/m` gives the bracket

```
√(MN) + (Q/m)√M + (Q/m)√N + (Q/m)²
```

multiplied by `(log x)‖f‖₂‖g‖₂`. Summing over `m ≤ Q` with weight
`1/φ(m)`:

- the `√(MN)`-piece carries `Σ_{m≤Q} 1/φ(m) ≪ log Q` — one logarithm,
  exactly as before;
- the corrected `Q√M`-piece carries `Q√M · Σ_m 1/(mφ(m))` — and
  `Σ 1/(mφ(m))` **converges** (`φ(m) ≫ m/log log m`-type lower bounds
  make it smaller than a constant multiple of `Σ (log log m)/m²`);
  total cost `O(Q√M)` — the cost of a single application, nothing
  additional;
- the corrected `Q√N`-piece likewise, `O(Q√N)`;
- the `Q²`-piece carries `Q² · Σ 1/(m²φ(m))`, again convergent, total
  `O(Q²)`.

**Verdict: survives unchanged.** The conclusion "one logarithm, absorbed"
is exactly the conclusion of the original text — the corrected middle
pieces are larger pointwise than the misread ones but carry convergent
weights either way, and the only piece that ever picked up a logarithm is
the bracket-independent `√(MN)`. The defusing of the sieve-side dilation
obstruction — the substantive content of §15.5.1 — is unaffected: it is
a structural argument about convolution restriction, not a constant
argument. The paragraph's own honesty marking stands: paper-level
arrangement analysis, not machine-checked.

### §18.4 The supply-side question, answered from the book's pages

The question: does any step of the supply-side derivation that turns
Theorems 26.4 + 26.6 into the typed distribution obligations
(`wellFactorableBV_obligation` and family), as costed in §16.4, depend on
the `√(MQ)` shape? **Answer: no — verified at the pages, with the
deduction's own internal evidence.**

The book's deduction (Koukoulopoulos ch. 26, opened at the pages for this
audit):

1. **End of Theorem 26.6's proof, book page 284**: the expansion
   `√((M+Q²)(N+Q²)) ≍ √(MN) + √M Q + √N Q + Q²`, the integral
   `∫_{-x²}^{x²} dt/max{α,|t|} ≪ log x`, "the theorem has been
   established."
2. **Corollary 26.7, book page 285**: Theorem 26.6 applied dyadically
   with `f = α_j`, `M = 2^j`, `g = β_j`, `N = x/2^{j−1}` to the pieces of
   the opened `Λ♭` convolution. The per-`j` bracket prints as
   `(√x + 2^{j/2}Q + √x·2^{−j/2}Q + Q²)(log x)‖α_j‖₂‖β_j‖₂`. **This line
   is independent textual confirmation at the consumption site itself**:
   the middle term `2^{j/2}Q` carries no radical over `Q` — it is what
   `Q√M` becomes at `M = 2^j`. Had the bracket carried `√(MQ)`, the term
   would have been `2^{j/2}·√Q` with a visible radical over the `Q`. The
   book's own application uses the corrected form; it is not merely the
   statement page that prints it.
3. **The dyadic conductor decomposition, book page 285**: `Tr(x; Q)` is
   bounded by shells `(log x)^C < 2^j ≤ 2Q/r` with weight `1/2^{j−1}`;
   Corollary 26.7 per shell, and the three elementary estimates
   `Σ 2^{−j} ≪ (log x)^{−C}`, `Σ 1 ≪ log x`, `Σ 2^j ≪ Q/r` give (26.13):
   `x/(log x)^{C−3} + x(log x)^4/√U + x(log x)^4/√V + Q√x(log x)^3/r`.
   Reading the trace piece by piece: the `Q√x` final term is carried by
   the **`Q²`-piece** of the 26.6 bracket (shell substitution `(2^j)² =
   4^j`, weighted sum `Σ 2^j ≪ Q/r`); the middle-piece contributions are
   the `x/√U` and `x/√V` terms, absorbed because `U, V → ∞` with `x`;
   the geometric summation of the middle pieces per shell is dyadic in
   the exponent of `2^j` — exponent `1/2` either way, `√(MQ)` or `Q√M`
   alike — so the summation mechanism itself is bracket-independent.
4. **Completion, book page 286**: `C = A + 4` and `U = V = e^{√log x}`,
   closing (26.10) and hence Bombieri–Vinogradov.

Since the deduction as written uses exactly the corrected form, nothing
in it can depend on the stronger misread form. The project-side audit
confirms the same from the other end: §16.3's threading is
quantifier-structure throughout (levels, savings, uniformity — never
constants), and the §16.4 item-3 BV assembly costing is structural
(character expansion, conductor split, Vaughan decomposition, modulus-weight
rearrangement) — no step prices or consumes the numerical shape of the
bracket. **The supply side is verbatim intact; it never used the extra
strength, and the consumption re-audit costs nothing downstream.**

### §18.5 The WS1 stretch, recorded honestly

The stretch was `not_typeIICharacterSum_obligation` — a machine-checked
disproof of the frozen obligation by counterexample family. Attempt
record, per the brief's stop-and-record clause:

- *The mechanism* (understood completely, following the reviewer's
  `typeII-bracket-test.py`): take `g = δ₁`, `N = 1`, `f` the sum over
  primes `p ≤ Q` of the explicit orthogonality kernels
  `w_p(n) = (p−1)·1_{n≡1(p)} − 1_{p∤n}`, `M = Q⁴`. At each prime modulus
  the aggregate primitive sum evaluates exactly — no analytic input —
  and the diagonal contribution `⟨w_p, w_p⟩` is of order `M(p−1)`.
  The contributions add across primes in the left side while the ℓ²
  norm of `f` grows only orthogonality-controlled, so the ratio against
  the frozen bracket grows like `√Q/(log Q)^{O(1)}`; against the true
  bracket it stays bounded.
- *Where the machine proof fractures on budget*: the rigorous version
  needs (a) character orthogonality for the primitive aggregate —
  finite algebra but not in the project's library; (b) the exact
  floor-count arithmetic of the off-diagonal inner products
  `⟨w_p, w_{p'}⟩` — CRT-based exact counting with error control, alone
  estimated at or beyond the entire 300-line budget; (c) the conversion
  of Chebyshev-strength prime input into the sum `Σ_{p≤Q}(p−1)` —
  positive finding: mathlib's pinned revision now carries
  `Chebyshev.theta_ge` and `Chebyshev.theta_le_log4_mul_x`
  (`Mathlib/NumberTheory/Chebyshev.lean`), so the analytic input is *not*
  the obstruction; and (d) the per-prime primitivity identification
  (every non-principal character modulo a prime is primitive). Items
  (a), (b) and (d) are finite but voluminous bookkeeping; the aggregate
  honest estimate is 500–900 lines against the 300-line budget.
- *Decision, per the brief*: stopped before any library line was written.
  The frozen obligation stands as **not discharged, very probably false
  (numerical evidence)** — the reviewer's ratios 0.096, 0.104, 0.124,
  0.141 at `Q = 20, 40, 60, 80` rising like `√Q/log Q`, against flat
  ratios at the true bracket. The obstruction inventory above is recorded
  so the attempt is not repeated blindly: the missing pieces are finite
  algebra of volume, not missing mathematics.

### §18.6 Obligation register — the §17.5 successor

| Obligation | Status after Brief 62 |
|---|---|
| `typeIICharacterSumCorrected_obligation` (Brief 62) | **Discharged** — `typeIICharacterSumCorrected_holds`, witness `C = 150` explicit, unconditional, its only non-elementary input the machine-checked character large sieve. The logical relationship machine-checked both ways it can be: the frozen form implies it (`typeIICharacterSum_obligation_implies_corrected`). |
| `typeIICharacterSum_obligation` (frozen, Brief 60) | **Superseded, not discharged.** Very probably false as written — numerical evidence (the reviewer's test) and the glyph-level source reading agree; the machine-checked disproof was attempted as the WS1 stretch and stopped on budget, recorded in §18.5. Stays bit-identical in `KFrameInterface.lean`; the correction lives in `TypeIIBridge.lean` and `docs/corrections.md`. |
| `bilinearDistribution_obligation` | **Open** — untouched. |
| canonical `largeSieve_obligation` | **Open** — untouched. |
| `smallConductorInput_obligation` | **Open** — untouched; the genuine analytic input of the K-frame, unchanged by anything in this brief. |
| `coprimeVarianceLargeSieve_obligation` and the Brief-52 character obligations | Discharged previously; unchanged. |

No frozen statement was modified anywhere in this brief. The consumption
audit of §16 stands verbatim, with the single correction that the supply
engine its item 3 consumes is now the corrected registration — at an
explicit constant, which is strictly more than the audit assumed.

## §19 Brief 63 — Vaughan's identity and the dyadic decomposition, machine-checked as exact algebra

Brief 63 is a proof brief, elementary throughout: Vaughan's identity is an
exact algebraic identity, and nothing about the distribution of primes
follows from it. The Brun survivor lower bound remains the project's only
unconditional lower-bound result. This section records the source
extraction (WS0) before the machine-checking, per the brief's discipline.

### §19.1 WS0 — the source extraction, verbatim with page references

**Item 1 — Vaughan's identity as the book states it** [Lemma 23.1, book
page 237, PDF page index 247]:

```
(23.9)   Λ = μ≤V ∗ log − (Λ≤U ∗ μ≤V) ∗ 1 + (Λ>U ∗ 1) ∗ μ>V + Λ≤U
```

"For any `U, V ≥ 1`" — an identity of arithmetic functions, no constraint
on `n`. The truncation conventions are equation (23.6), same page:
`f≤V(n) := 1_{n≤V}·f(n)` and `f>V(n) := 1_{n>V}·f(n)` — **non-strict at
the ≤ side, strict at the > side**, exactly matching the project's frozen
`truncMangoldtAbove`/`truncMoebiusAbove` (`if (U : ℝ) < n`) and the
companion `Below` truncations of this brief. The book's names for the
pieces, same page:

```
(23.10)   Λ♯ := μ≤V ∗ log − (Λ≤U ∗ μ≤V) ∗ 1     — the "structured" part
(23.11)   Λ♭ := (Λ>U ∗ 1) ∗ μ>V                  — the type-II part
```

with the derivation input `(23.8)  μ>V ∗ 1 = δ − μ≤V ∗ 1` where
`δ(n) = 1_{n=1}`, and the classical inversion `Λ = μ ∗ log` used in the
form `log = 1 ∗ Λ`. The three-way split consumed in chapter 26 (book
page 279) is `Λ = Λ♯ + Λ♭ + Λ≤U` — note the book's `Λ♯` is only the two
type-I pieces; the full complement `Λ − Λ♭` is `Λ♯ + Λ≤U`, three short
pieces. The project's `lambdaSharp` is the **complement** (the object the
type-I brief consumes), and this convention difference is recorded in its
docstring.

*Comparison with the brief's expected shape*: identical modulo
commutativity of the convolution — the book writes `(Λ≤U ∗ μ≤V) ∗ 1`
where the expected shape writes `μ≤V ∗ Λ≤U ∗ 1`, and `(Λ>U ∗ 1) ∗ μ>V`
where the frozen `lambdaFlat` is the same convolution with the inner
factors commuted. No substantive difference; the book's form and the
expected shape are one theorem.

**Item 2 — Corollary 26.7 in full** [book page 285, PDF page index 295]:

```
Corollary 26.7. For x, Q ≥ 2, U, V ∈ [1, x] and r ∈ ℕ, we have
  Σ_{q≤Q} Σ*_{χ mod q} (q/φ(q))·S_r(y, χ)
    ≪ ( x + Qx/√U + Qx/√V + Q²√x )(log x)³.
```

(The statement prints `S_r(y, χ)`; the quantity `S_r` was defined on book
page 282 as the windowed maximum
`S_r(x, χ) = max_{√x≤y≤x} |Σ_{n≤y} Λ♭(n)χ(n)1_{(n,r)=1}|` — a maximum,
not a function of `y` — so the `y` in the corollary's print is the book's
own slip for `x`. Recorded verbatim here.) The proof opens with the
dyadic decomposition of `Λ♭` multiplied by the coprimality indicator:

```
Λ♭(n)1_{(n,r)=1} = Σ_{U<2^j≤2x/V} (α_j ∗ β_j)(n)      for n ≤ x,
```

where verbatim [same page]:

```
α_j(k) = (Λ>U ∗ 1)(k)·1_{2^{j−1}<k≤2^j}·1_{(k,r)=1}
β_j(ℓ) = μ>V(ℓ)·1_{ℓ≤x/2^{j−1}}·1_{(ℓ,r)=1}
```

the range of `j` being `U < 2^j ≤ 2x/V`. Theorem 26.6 is then applied per
dyadic block with `f = α_j`, `M = 2^j`, `g = β_j`, `N = x/2^{j−1}`, the
norms bounded by `O(√x log x)` using `|α_j| ≤ log` and `|β_j| ≤ 1`, and
the estimate summed over the `≪ log x` dyadic blocks. The decomposition
(23.12) itself [book page 238, PDF page index 248, Remark 23.2] is the
`r = 1` case: `Λ♭(n) = Σ_{U<2^j≤2x/V} (f_j ∗ g_j)(n)` for `n ≤ x`, with
the same pieces without the coprimality factor, and the cutoff on `ℓ`
automatic since `ℓ = n/k ≤ x/2^{j−1}` — exact, not an approximation.

**Item 3 — where the non-Λ♭ pieces go in the book's BV proof** [book
pages 278–286, PDF indices 288–296]:

- **`Λ≤U` — the trivial bound.** `Σ_{n≤U} Λ(n) ≪ U`, so
  `Δ_{Λ≤U}(y; q, a) ≪ U ≤ √x` for all `q, a` and `y ≤ x`, summed in
  (26.7) to `Q√x ≤ x/(log x)^{A+2}` under `Q ≤ √x/(log x)^{A+3}` [book
  page 279]. *No machinery at all.*
- **`Λ♯` — type-I estimation.** Corollary 26.3 [book page 281]:
  `max_{y≤x} max_a |Δ_{Λ♯}(y; q, a)| ≪ UV log x`, itself from Theorem
  26.2's hyperbola-method type-I estimate; summed in (26.9) to
  `QUV log x ≤ x/(log x)^{A+2}` under `UV ≤ √x` (condition (26.6)).
- **`Λ♭` — the type-II machinery.** Split by conductor at
  `d = (log x)^C`: small conductors handled by Theorem 26.4 (the genuine
  analytic input, through Corollary 13.4/Siegel–Walfisz-strength input),
  large conductors regrouped `q = dr` into `T_r(x; Q)` and bounded
  through Corollary 26.7 and the dyadic trick of book page 285 —
  (26.11)–(26.13) [book pages 282–285], completed at `C = A+4`,
  `U = V = e^{√log x}` [book page 286].

This item is recorded for scope only; nothing of it is formalised in this
brief.

### §19.2 WS1–WS4 — what is machine-checked

All in `lean/PsiQ2/SophieGermain/LowerBound/Vaughan.lean`, namespace
`PsiQ2.Vaughan`. Exact finite algebra, then one application of the
general-sequence engine per dyadic block. Nothing here is a distribution
estimate, and nothing about primes follows from it.

- **Vaughan's identity** — `vaughan_identity`: for all real `U`, `V` and
  every `n ≥ 1`,
  `Λ(n) = Λ_{≤U}(n) + (μ_{≤V} ∗ log)(n) − ((μ_{≤V} ∗ Λ_{≤U}) ∗ 1)(n) + Λ♭(n)`,
  with `Λ♭` the frozen `lambdaFlat`. The book states it for `U, V ≥ 1`; no
  such hypothesis is needed. The convolution algebra was taken through a
  bridge to mathlib's `ArithmeticFunction` ring
  (`dirichletConvC_eq_af_mul`), used inside proofs only.
- **The complement** — `lambdaSharp_eq_short_pieces`: `Λ − Λ♭` is the three
  short pieces.
- **Coprimality factorization and dyadic decomposition** —
  `lambdaFlat_mul_coprime_indicator`, `lambdaFlat_dyadic_decomposition`
  (`j ∈ [1, ⌊log₂ x⌋ + 1]`, the cut-off on `ℓ` automatic).
- **Norm and support facts** — `vaughanAlpha_eq_zero_of_not_mem`,
  `vaughanBeta_eq_zero_of_not_mem`, `vaughanAlpha_sum_norm_sq_le`,
  `vaughanBeta_sum_norm_sq_le`.
- **Corollary 26.7** — `corollary26_7_holds`: for `x, Q ≥ 2`,
  `U, V ∈ [1, x]` and `r ∈ ℕ`,

  ```
  Σ_{q≤Q} (q/φ(q)) Σ*_{χ mod q} max_{y≤x} |Σ_{n≤y} Λ♭(n)·1_{(n,r)=1}·χ(n)|
    ≤ 1800 · (x + Qx/√U + Qx/√V + Q²√x) · (log x)³,
  ```

  and `corollary26_7_holds_windowed`, the same bound for the frozen
  `windowedMaxRestricted`.

**Where the machine-checked form differs from the book's page** (§19.1
item 2):

- *The maximum.* `corollary26_7_holds` takes the maximum over all `y ≤ x`,
  which contains the book's window `√x ≤ y ≤ x`. The project's windowed
  maximum ranges over **integers** `y ≥ √x`; the book's real `y` in
  `[√x, ⌈√x⌉)` gives the partial sum at `⌊√x⌋`, which that integer window
  omits. The full-maximum form covers it; the windowed form on its own does
  not.
- *The range of `j`.* The book sums over `U < 2^j ≤ 2x/V`. Here the sum runs
  over `j ∈ [1, ⌊log₂ x⌋ + 1]` and the blocks outside that range are shown to
  vanish.
- *The summation.* The book gets one fewer logarithm on the two middle terms
  through geometric series; its stated bound carries `(log x)³` throughout,
  and counting the blocks (`≤ 3 log x`) gives that directly.
- *Variables.* `Q` is a natural number; `N = ⌊x/2^{j−1}⌋`; the hypotheses
  `U ≤ x` and `V ≤ x` are kept from the source and not used.
- *The engine call.* The proof applies `typeIICharacterSum_holds_QsqrtM`
  directly, which is the body of `typeIICharacterSumCorrected_holds` at the
  explicit constant 150.

### §19.3 Obligation register — the §18.6 successor

| Item | Status after Brief 63 |
|---|---|
| Vaughan decomposition (§16.2 dependency map, "elementary formalisation — and required") | **Discharged** — `vaughan_identity`, `lambdaFlat_dyadic_decomposition`. |
| Coprimality factorization (§16.2, "not yet machine-checked") | **Discharged** — `lambdaFlat_mul_coprime_indicator`. |
| Corollary 26.7 | **Proved** — `corollary26_7_holds`, `corollary26_7_holds_windowed`, constant 1800. |
| Type-I estimates for the short pieces (§19.1 item 3) | **Open** — not attempted. |
| `smallConductorInput_obligation` | **Open** — untouched; the genuine analytic input of the K-frame. |
| `typeIICharacterSum_obligation` (frozen, Brief 60) | Superseded, not discharged; unchanged. |
| `bilinearDistribution_obligation`, canonical `largeSieve_obligation` | **Open** — untouched. |

No frozen statement was modified.

## §20 Brief 64 — the type-I half: the short pieces of Vaughan's identity in progressions

Brief 64 is a proof brief, elementary throughout: bounds for the discrepancy
of short convolutions in progressions. They hold for any coefficients of the
stated size, contain no prime-distribution content, and say nothing about
primes in progressions by themselves. The Brun survivor lower bound remains
the project's only unconditional lower-bound result.

### §20.1 WS0 — the source extraction, verbatim with page references

Read at the pages (page images, not only the text layer) of the preliminary
GSM 203 copy. PDF page indices are zero-based, as in §19.1.

**Item 1 — the discrepancy** [book page 278, PDF page index 288]:

```
Δ_f(x; q, a) = Σ_{n≤x, n≡a (mod q)} f(n) − (1/φ(q)) Σ_{n≤x, (n,q)=1} f(n),
```

"where f is an arithmetic function, x ∈ R≥1, q ∈ N and a ∈ (Z/qZ)*". The
mean subtracted is the **coprime** mean, and `a` is a reduced class. With the
character form (26.3): `Δ_f(y; q, a) = (1/φ(q)) Σ_{χ≠χ₀} χ̄(a) Σ_{n≤y} f(n)χ(n)`
(not needed in this brief).

**Item 2 — Theorem 26.2** [book page 280, PDF page index 290]:

```
Theorem 26.2. Let v ≥ 0, and let f be an arithmetic function supported
on [1, y]. For x ≥ 2, q ∈ N and a ∈ (Z/qZ)*, we have
  |Δ_{f∗log^v}(x; q, a)| ≤ 2 (log x)^v Σ_{k≤y} |f(k)|.
```

The proof reduces to (26.8), `|Δ_{log^v}(t; q, j)| ≤ 2(log t)^v`
(`t ≥ 1`, `j ∈ (Z/qZ)*`), proved for `v = 0` by the class count — the number
of `n ∈ [1, t]` in a class is `⌊t/q⌋` or `⌊t/q⌋ + 1`, giving the stronger
`|Δ_1(t; q, j)| ≤ 1` — and for `v > 0` by partial summation. (The proof's
first display prints `1/φ(k)` where `1/φ(q)` is meant: a slip in the copy,
recorded.)

**Item 3 — Corollary 26.3 and Λ♯** [book page 281, PDF page index 291]:

```
Corollary 26.3. For U, V ≥ 1, x ≥ 2, q ∈ N and a ∈ (Z/qZ)*, we have
  max_{y≤x} max_{a∈(Z/qZ)*} |Δ_{Λ♯}(y; q, a)| ≪ U V log x.
```

The definition [book page 279, PDF page index 289]:
`Λ = Λ♯ + Λ♭ + Λ≤U` with `Λ♯ = μ≤V ∗ log − (Λ≤U ∗ μ≤V) ∗ 1` and
`Λ♭ = (Λ>U ∗ 1) ∗ μ>V`, "for some U, V ∈ [1, x] to be chosen later". So the
book's `Λ♯` **does not include** `Λ≤U`. The project's `lambdaSharp = Λ − Λ♭`
does: `lambdaSharp = Λ♯ + Λ≤U`. Results are stated for both. The corollary
carries **no hypothesis `UV ≤ x`**; the condition (26.6), `UV ≤ √x` and
`U, V ≥ e^{√log x}`, enters only in the assembly.

**Item 4 — the trivial bound and the summed forms** [book pages 279 and 281]:
"we simply note that `Σ_{n≤U} Λ(n) ≪ U`, whence
`Δ_{Λ≤U}(y; q, a) ≪ U ≤ √x` for all `q, a ∈ N` and all `y ≤ x`. As a
consequence,"

```
(26.7)  Σ_{q≤Q} max_{y≤x} max_{a∈(Z/qZ)*} |Δ_{Λ≤U}(y; q, a)| ≪ Q√x ≤ x/(log x)^{A+2}
(26.9)  Σ_{q≤Q} max_{y≤x} max_{a∈(Z/qZ)*} |Δ_{Λ♯}(y; q, a)| ≪ Q U V log x.
```

**Where the book differs from the brief's plan, and which governs** (the book):

- Theorem 26.2 covers every real `v ≥ 0` with constant 2, not only `v = 0`
  and `v = 1`. It is formalised in that shape.
- Corollary 26.3 needs no `UV ≤ x`. None is assumed.
- The trivial bound is `≪ U` (Chebyshev), not `U log U`. Both forms are
  formalised: the elementary one the brief asks for, and the book's, through
  mathlib's `Chebyshev.psi_le_const_mul_self`.
- `x` is real in the book and natural here. `Δ_f(x)` depends only on `⌊x⌋`
  and every bound is nondecreasing in `x`, so nothing is lost.

### §20.2 WS1–WS3 — what is machine-checked

All in `lean/PsiQ2/SophieGermain/LowerBound/TypeI.lean`, namespace
`PsiQ2.TypeI`. Elementary throughout; unconditional; no prime-distribution
content.

- **The discrepancy** — `apDiscrepancy f y q a`, the book's `Δ_f(y; q, a)`.
- **Counting** — `abs_classSum_sub_le` (the interleaving inequality: for a
  nonnegative nondecreasing weight, two class sums differ by at most the top
  weight), `abs_card_class_sub_le` (`|#class − Y/q| ≤ 1`) and
  `abs_card_coprime_sub_le` (`|#coprime − φ(q)Y/q| ≤ φ(q)`). No Möbius
  inversion.
- **The type-I estimate** — `theorem26_2_holds`: for `v ≥ 0`, `f` supported on
  `[1, D]`, `x ≥ 2`, `q ≥ 1`, `(a, q) = 1`,
  `|Δ_{f∗log^v}(x; q, a)| ≤ 2 (log x)^v Σ_{k≤D} |f(k)|`; sharper,
  `apDiscrepancy_conv_logPow_le` with constant 1. Also
  `apDiscrepancy_conv_one_le` (constant 2) and `apDiscrepancy_conv_log_le`
  (`Σ|α| · log y`).
- **The coefficients** — `β = Λ≤U ∗ μ≤V` has `‖β(d)‖ ≤ log d` and support
  `[1, ⌊UV⌋]`; `Σ_{n≤U} Λ(n)` is at most `U log U` and at most
  `(log 4 + 4)·U`.
- **The pieces**, for `y ≤ x`: `Λ≤U` at most `2U log x`
  (`apDiscrepancy_truncMangoldtBelow_le`) and `(log 4 + 4)U`
  (`apDiscrepancy_truncMangoldtBelow_le_mul`, the book's `≪ U`);
  `μ≤V ∗ log` at most `V log x`; `(Λ≤U ∗ μ≤V) ∗ 1` at most `2UV log x`.
- **Corollary 26.3** — `corollary26_3_holds`: for `U, V ≥ 1`, `x ≥ 2`,
  `q ≥ 1`,
  `max_{y≤x} max_{(a,q)=1} |Δ_{Λ♯}(y; q, a)| ≤ 3 UV log x`, with `Λ♯` the
  book's (`lambdaSharpBook`). For the project's `lambdaSharp = Λ♯ + Λ≤U`
  (`lambdaSharp_eq_book_add`), `lambdaSharp_apDiscrepancy_le` gives
  `5 UV log x`.
- **Summed over `q ≤ Q`** — (26.9) `sum_maxDiscrepancy_lambdaSharpBook_le`
  (`3Q·UV log x`) and `sum_maxDiscrepancy_lambdaSharp_le` (`5Q·UV log x`);
  (26.7) `sum_maxDiscrepancy_truncMangoldtBelow_le` (`2Q·U log x`), `…_le_mul`
  (`(log 4 + 4) Q U`) and `…_le_sqrt` (`(log 4 + 4) Q √x` for `U ≤ √x`).

**Differences from the book's page.**

- *(26.8) by interleaving.* The book proves `v > 0` by partial summation and
  gets constant 2. Pairing the classes directly gives constant 1 for every
  `v ≥ 0`.
- *Constants.* The named bounds for the pieces use the brief's constants
  (2, 1, 2, and 5 for `lambdaSharp`). The same proofs give 1 for `Λ≤U` and for
  the triple convolution; those sharper forms are not stated separately.
- *The maximum.* `maxDiscrepancy` runs over integers `y ≤ x` and over
  representatives of the reduced classes;
  `norm_apDiscrepancy_le_maxDiscrepancy` shows it covers every `a` coprime to
  `q`.
- *Hypotheses.* `x ≥ 2` in `theorem26_2_holds` and `corollary26_3_holds` is
  the source's and is not used. No `UV ≤ x` anywhere.

### §20.3 Obligation register — the §19.3 successor

| Item | Status after Brief 64 |
|---|---|
| The K-frame type-I limb (short pieces of Vaughan's identity in progressions, §19.3 "Type-I estimates") | **Discharged** — `corollary26_3_holds` for the book's `Λ♯`, with `apDiscrepancy_truncMangoldtBelow_le_mul` for `Λ≤U` (the trivial bound). |
| `typeI_obligation` (`AnalyticObligations.lean`) | **Open, unchanged** — not discharged by anything here. |
| `smallConductorInput_obligation` | **Open** — untouched; the genuine analytic input of the K-frame. |
| The Bombieri–Vinogradov assembly (character expansion for `Λ♭`, conductor split, combination with Corollary 26.7) | **Open** — not attempted. |
| `typeIICharacterSum_obligation` (frozen, Brief 60) | Superseded, not discharged; unchanged. |
| `bilinearDistribution_obligation`, canonical `largeSieve_obligation` | **Open** — untouched. |

**Why `typeI_obligation` is a different object.** It bounds, at the
`(log x)⁻¹⁰` scale, a sum over moduli `m·n` of the Sophie Germain instance's
remainders `msRemainder` (primes `p ∈ (x, 2x]` with `m·n ∣ 2p+1` against their
expected count), which is a distribution statement about primes; the results
of this brief bound the discrepancy of short convolution pieces of `Λ` for any
coefficients of the stated size. "Type-I" refers to a trivial second factor of
the **modulus** there, and of the **sequence** here.

No frozen statement was modified.

## §21 Brief 65 — the Bombieri–Vinogradov assembly, conditional on the small-conductor input

Brief 65 is an assembly brief. It combines the machine-checked halves of
Koukoulopoulos' proof (Corollary 26.7, §19; Theorem 26.2 and Corollary 26.3,
§20) with the small-conductor input, Theorem 26.4, which stays the named,
unproved obligation `smallConductorInput_obligation`. The result is
**conditional** on that one hypothesis. It is a distribution statement about
primes *given* that hypothesis; without it nothing about primes in
progressions is proved. It is not the Sophie Germain conjecture and not
evidence for it, and it discharges none of `wellFactorableBV_obligation`,
`typeI_obligation` or the Chen-chain inputs. The Brun survivor lower bound
remains the project's only unconditional lower-bound result.

### §21.1 WS0 — the source extraction, verbatim with page references

Read at the page images of the preliminary GSM 203 copy. PDF page indices are
zero-based (PDF index = book page + 10), as in §19.1 and §20.1.

**Item 1 — the theorem as the book states it.**

- *Theorem 18.9 (The Bombieri–Vinogradov theorem)* [book page 189, PDF index
  199]: "Fix A ⩾ 0. For x ⩾ 2 and 1 ⩽ Q ⩽ x^{1/2}/(log x)^{A+3}, we have
  (18.11) Σ_{q⩽Q} max_{y⩽x} max_{(a,q)=1} |π(y; q, a) − li(y)/φ(q)|
  ≪_A x/(log x)^{A+1}." It is restated as (26.1) [book page 277, PDF index
  287], with the maximum over a ∈ (ℤ/qℤ)*.
- So the book states the theorem with **π(y; q, a) − li(y)/φ(q)**, not with
  Δ_Λ. The maximum is over all y ⩽ x. The range is Q ⩽ √x/(log x)^{A+3}.
- *Passage to Δ_Λ* [book pages 278–279, PDF indices 288–289]: li(y) is first
  replaced by Σ_{p⩽y, p∤q} 1 using the Prime Number Theorem (Theorem 8.1),
  which turns the statement into one about Δ_{1_P} at the same Q range and
  exponent A + 1. Lemma 26.1 then gives, for x ⩾ 2,
  max_{y⩽x} |Δ_{1_P}(y; q, a)| ≪ (1/log x)(max_{√x⩽y⩽x} |Δ_Λ(y; q, a)| + √x),
  by Chebyshev's estimate (26.4) and partial summation.
- *The Δ_Λ form (26.5)* [book page 279, PDF index 289]:
  Σ_{q⩽Q} max_{√x⩽y⩽x} max_{a∈(ℤ/qℤ)*} |Δ_Λ(y; q, a)| ≪_A x/(log x)^A,
  "uniformly for x ⩾ 2 and 1 ⩽ Q ⩽ √x/(log x)^{A+3}". So in the Δ_Λ form
  **B = A + 3**, and the maximum is over the window √x ⩽ y ⩽ x.

**Item 2 — the reduction.**

- *Character expansion (26.3)* [book page 278, PDF index 288]:
  Δ_f(y; q, a) = (1/φ(q)) Σ_{χ (mod q), χ≠χ₀} χ̄(a) Σ_{n⩽y} f(n)χ(n).
- *Vaughan's identity* [book page 279]: Λ = Λ♯ + Λ♭ + Λ_{⩽U} for U, V ∈ [1, x],
  with Λ♯ = μ_{⩽V} ∗ log − (Λ_{⩽U} ∗ μ_{⩽V}) ∗ 1 and
  Λ♭ = (Λ_{>U} ∗ 1) ∗ μ_{>V}. The parameters must satisfy
  (26.6) UV ⩽ √x and U, V ⩾ e^{√log x}.
- *The short pieces* [book pages 279 and 281]: (26.7) for Λ_{⩽U} and (26.9)
  for Λ♯, both with the maximum over all y ⩽ x, each ⩽ x/(log x)^{A+2} in the
  Q range. This reduces the theorem to (26.10):
  Σ_{q⩽Q} max_{√x⩽y⩽x} max_a |Δ_{Λ♭}(y; q, a)| ≪ x/(log x)^A.
- *Reduction to character sums* [book page 282, PDF index 292]:
  S_r(x, χ) = max_{√x⩽y⩽x} |Σ_{n⩽y} Λ♭(n)χ(n)1_{(n,r)=1}|. By (26.3) and the
  triangle inequality, max_{√x⩽y⩽x} max_a |Δ_{Λ♭}| ⩽ (1/φ(q)) Σ_{χ≠χ₀} S_1(x, χ).
  (The page prints Δ_{Λ♭}(x; q, a) inside the maximum over y; it means y.)
- *Primitive inducers* [book page 282]: with ξ (mod d) the primitive character
  inducing χ, "d | q and χ(n) = 1_{(n,q)=1}ξ(n) = 1_{(n,q/d)=1}ξ(n), where the
  second equality follows by noticing that the coprimality of n and d is
  encoded in the definition of ξ(n)". Hence the bound
  (1/φ(q)) Σ_{d|q, d>1} Σ*_{ξ (mod d)} S_{q/d}(x, ξ). The principal character
  is the only one with d = 1.
- *Small conductors* [book page 282]: "Fix C ⩾ 0 to be chosen later. When
  d ⩽ (log x)^C, we use Theorem 26.4 with A + 2C + 1 in place of A … There are
  ⩽ (log x)^{2C} pairs (d, ξ) with d ⩽ (log x)^C." This leaves
  O(x/(φ(q)(log x)^{A+1})) per modulus.
- *Large conductors, regrouped* [book page 283, PDF index 293]: "Since
  φ(q) ⩾ φ(d)φ(r) when q = dr", (26.11)
  Σ_{q⩽Q} max_{√x⩽y⩽x} max_a |Δ_{Λ♭}| ⩽ Σ_{r⩽Q} T_r(x, Q)/φ(r) + O(x/(log x)^A),
  with T_r(x, Q) := Σ_{(log x)^C<d⩽Q/r} (1/φ(d)) Σ*_{ξ (mod d)} S_r(x, ξ).
  The O-term implicitly uses Σ_{q⩽Q} 1/φ(q) ≪ log x.
- *Dyadic shells and (26.13)* [book page 285, PDF index 295]:
  T_r ⩽ Σ_{(log x)^C<2^j⩽2Q/r} 2^{1−j} Σ_{2^{j−1}<d⩽2^j} (d/φ(d)) Σ* S_r(x, ξ),
  and Corollary 26.7 gives (26.13)
  T_r ≪ x/(log x)^{C−3} + x(log x)^4/√U + x(log x)^4/√V + Q√x(log x)^3/r,
  using Σ_{2^j>(log x)^C} 2^{−j} ≪ (log x)^{−C}, Σ 1 ≪ log x and
  Σ 2^j ≪ Q/r. Summing over r:
  Σ_{q⩽Q} max_{√x⩽y⩽x} max_a |Δ_{Λ♭}| ≪ x/(log x)^{C−4}
  + x(log x)^5/√min{U, V} + Q√x(log x)^3. The last term uses
  Σ_r 1/(rφ(r)) ≪ 1, which the page does not state.

**Item 3 — the parameter choice** [book page 286, PDF index 296]: "We take
C = A + 4 and U = V = e^{√log x} (which satisfy (26.6), at least when x is large
enough)." With B = A + 3, every term is ≪ x/(log x)^A.

**Item 4 — the window for Λ♭.** The book's maximum for Λ♭ is over
√x ⩽ y ⩽ x throughout (S_r, (26.10), (26.11)); it never treats y < √x for Λ♭ or
for Λ. The range y ⩽ √x is handled only in Lemma 26.1, for 1_P.

**Where the project's formalisation differs, and why.**

- *The Δ_Λ form.* Passing from Δ_Λ to π(y; q, a) − li(y)/φ(q) needs the Prime
  Number Theorem with an error term, and partial summation. The project has
  neither, and adds no hypothesis for them. Brief 65 proves the Δ_Λ form at
  exponent A, the counterpart of (26.5).
- *The maximum over y.* The project's maximum is over all y ⩽ x, which is
  stronger than (26.5)'s window. For y < √x it uses Chebyshev's bound
  Σ_{n⩽√x} Λ(n) ⩽ (log 4 + 4)√x, the same input as (26.7).
- *The small-conductor input* is the frozen `smallConductorInput_obligation`,
  whose statement is Theorem 26.4 as printed [book page 281, PDF index 291]:
  for A, C ⩾ 1, x large, U ∈ [1, x], V ∈ [e^{√log x}, x], r ⩽ x and any
  character of modulus q ⩽ (log x)^C, the windowed maximum is
  ⩽ K·x/(log x)^A with K = K(A, C). Its window is the book's [√x, x], and it
  is applied at primitive ξ (mod d) with r = q/d.

### §21.2 WS1–WS3 — what is machine-checked

All declarations are in `lean/PsiQ2/SophieGermain/LowerBound/BVAssembly.lean`,
namespace `PsiQ2.BVAssembly`.

**The endpoint.**

```lean
theorem bombieriVinogradov_of_smallConductorInput
    (h : smallConductorInput_obligation) :
    ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
          K * x / (Real.log x) ^ A
```

It is **conditional**: its one hypothesis is `smallConductorInput_obligation`,
which is not proved. The proof takes `B = A + 3`, the book's exponent, and
`x₀ = max(x₁, ⌈exp((8(A+5))⁴)⌉)`, where `x₁` comes from the obligation. The
constant is `K = 2(log 4 + 4) + 3 + 2e(K₀ + 32400) + 43200e`, where `K₀` is the
obligation's constant at exponents `(A + C + 1, C)` with `C = A + 5`. The
closure check finds no obligation `Prop` in the proof other than
`smallConductorInput_obligation`, and that one appears only as `h`. The axioms
are `propext`, `Classical.choice` and `Quot.sound`.

**The unconditional reduction.** `sum_maxDiscrepancy_mangoldtSeq_le` is an
explicit inequality, valid for every `x ≥ 2`, `Q ≤ x`, `U, V ∈ [1, x]` and
`L ≥ 1`. The small-conductor input enters it only as a hypothesis on a number
`κ`, the bound on the windowed maximum at conductors `d ≤ L`:

`Σ_{q≤Q} max_{y≤x} max_{(a,q)=1} |Δ_Λ(y; q, a)|`
`  ≤ Q((log 4 + 4)√x + (log 4 + 4)U + 3UV log x)`
`  + e(1 + log Q)(Lκ + 5400(log x)⁴(2x/L + 2x/√U + 2x/√V))`
`  + 1800(log x)³ · 8√x · 3eQ`.

**The steps, in the book's order.**

1. *Linearity.* `mangoldtSeq_eq_pieces` and
   `norm_apDiscrepancy_mangoldtSeq_le` give Λ = Λ≤U + Λ♯ + Λ♭ on n ≥ 1 and the
   three-piece triangle inequality. Here Λ♯ is the book's `lambdaSharpBook`.
   The Λ≤U and Λ♯ pieces use Brief 64's bounds.
2. *The character expansion (26.3).* `apDiscrepancy_eq_sum_nontrivial_characters`
   writes Δ_f(y; q, a) = (1/φ(q)) Σ_{χ≠χ₀} χ̄(a) Σ_{n≤y} f(n)χ(n), and
   `norm_apDiscrepancy_le_sum_characters` bounds it by the sum over **all**
   characters. Keeping the principal character costs nothing at this
   precision. It goes with the small conductors, since the obligation covers
   every character.
3. *Primitive reduction.* `restrictedTwistedSum_changeLevel` sets
   Σ_{n≤y} f(n)χ(n), with χ induced from ξ (mod d), equal to
   Σ_{n≤y, (n, q/d)=1} f(n)ξ(n). **The form used:** the coprimality
   restriction is placed inside the sum with r = q/d, rather than the book's
   (n, q) = 1. The two agree, because ξ(n) = 0 when (n, d) > 1. This is
   exactly the shape of the frozen obligation and of
   `corollary26_7_holds_windowed`. `sum_windowedMax_all_characters_eq` is the
   resulting identity Σ_χ S₁ = Σ_{d∣q} Σ*_{ξ (mod d)} S_{q/d}.
4. *Regrouping (26.11).* `sum_inv_totient_sum_divisors_le` uses
   φ(dm) ≥ φ(d)φ(m) and re-indexes q = dm.
5. *Small conductors.* `small_conductor_sum_le` uses that there are at most
   φ(d) primitive characters mod d (`card_primitive_le_totient`). With
   κ = K₀x/(log x)^{A'} from the obligation, the part d ≤ L is ≤ Lκ.
6. *Large conductors (26.13).* `shell_sum_le` and `large_conductor_sum_le`
   bound each dyadic shell (2^{j−1}, 2^j] by `corollary26_7_holds_windowed` at
   level 2^j, after 1/φ(d) ≤ (d/φ(d))/2^{j−1}. The shell count is at most
   3 log x.
7. *The cofactor sum.* Σ_m 1/φ(m) ≤ e(1 + log Q) is Brief 54's bound.
   Σ_m 1/(mφ(m)) ≤ 3e is `sum_inv_mul_totient_le`, proved from Brief 54's
   Σ_{m≤k} m/φ(m) ≤ ek by partial summation. The book uses its convergence
   without comment in the last step of (26.13).
8. *Small y.* For y < √x, Δ_Λ(y) = Δ_{Λ≤√x}(y), bounded by Chebyshev:
   (log 4 + 4)√x.
9. *The parameters and eventual inequalities.* These are separate lemmas,
   each with its threshold:
   - `exp_sqrt_log_mul_self_le_sqrt`: UV ≤ √x for U = V = e^{√log x}, once
     x ≥ e^{16};
   - `rpow_le_exp_sqrt_half` with `le_sqrt_sqrt_of_pow_four_le`:
     (log x)^{A+5} ≤ e^{√log x / 2}, once log x ≥ (8(A+5))⁴.

**Where the parameters differ from the book's, and why.** The book's choices
are stated on page 286.

- *C = A + 5, against the book's A + 4.* `shell_sum_le` bounds each shell's
  2x/2^j by 2x/L, rather than summing 2^{−j} geometrically. Over the ≤ 3 log x
  shells this costs one factor of log x, which C absorbs.
- *A' = A + C + 1, against the book's A + 2C + 1.* The book counts the pairs
  with conductor ≤ (log x)^C crudely, ≤ (log x)^{2C}. Here the weight
  1/φ(d) absorbs the φ(d) primitive characters, and the m-sum contributes
  e(1 + log Q). One fewer power is needed. Both choices are legitimate inputs
  to the obligation, which is quantified over all A, C ≥ 1.
- *B = A + 3, the book's.*
- *The maximum over y* is over all y ≤ x (see §21.1), and the bound is at
  exponent A in the Δ_Λ form (26.5), as WS0 fixed. The book's form, with
  π − li/φ at exponent A + 1, is not formalised. It would need the Prime
  Number Theorem with error term, which the project does not have and does
  not assume.

**Costing.** `BVAssembly.lean` is about 1230 lines, docstrings included,
against a 1000–2000 estimate. The parts: linearity, the expansion and the
primitive reduction about 370; the counts, the per-modulus bound and the
regrouping about 210; the conductor sums about 360; the eventual inequalities
and the endpoint about 290.

### §21.3 Obligation register — the §20.3 successor

| Item | Status after Brief 65 |
|---|---|
| The Bombieri–Vinogradov assembly for Λ, in the Δ_Λ form | **Done, conditional on `smallConductorInput_obligation`** — `bombieriVinogradov_of_smallConductorInput`, with the unconditional reduction `sum_maxDiscrepancy_mangoldtSeq_le`. |
| `smallConductorInput_obligation` (frozen, Brief 60) | **Open, NOT discharged** — used only as the hypothesis `h`. It is Theorem 26.4, a consequence of Siegel–Walfisz, which the project has not proved. |
| `wellFactorableBV_obligation` | **Open, unchanged** — not discharged. |
| `typeI_obligation` (`AnalyticObligations.lean`) | **Open, unchanged** — not discharged. |
| Chen-chain input `ChenWeightedSieveInput` (`ConditionalChen.lean`) | **Open, unchanged** — not discharged. |
| `bilinearDistribution_obligation`, canonical `largeSieve_obligation` | **Open** — untouched. |
| `typeIICharacterSum_obligation` (frozen, Brief 60) | Superseded, not discharged; unchanged. |

**Why the conditional theorem does not reach the other obligations.** Each
differs from it in sequence, weights or level:

- *`wellFactorableBV_obligation`* concerns a **different sequence**: the
  Sophie Germain instance remainders `msRemainder x r`, which count primes
  through the divisibility r ∣ 2p + 1, not Λ(n) in progressions n ≡ a (mod q).
  It has **different weights**: well-factorable λ_r and their convolution
  forms with a prime-range indicator, with the absolute value of the whole
  weighted sum, where the theorem here uses absolute values per modulus with
  no weights. And it sits at a **different level**, x^{1/2−ε} with its
  convolution ranges, at the fixed scale (log x)⁻¹⁰.
- *`typeI_obligation`* is a bilinear sum `msBilinearRemSum` over moduli m·n
  with MN ≤ x^{1/2−ε}, of the same Sophie Germain remainders. Its sequence is
  the instance sequence, not Λ, and its weights are a 1-bounded coefficient
  system α.
- *`ChenWeightedSieveInput`* is a positivity statement: Chen's weighted
  sifted sum over the values 2p + 1 exceeds the squarefull-exception count.
  In the literature it is the conclusion of the linear sieve with
  distribution input **for the instance sequence**, plus the switching
  argument. A level-√x theorem for Λ is not that input.

No frozen statement was modified.

## §22 Brief 66 — Theorem 26.4 from Corollary 13.4: the small-conductor input reduced to Möbius sums in progressions

Brief 66 writes out the exercise the book leaves for Theorem 26.4: it derives
the small-conductor input `smallConductorInput_obligation` from Corollary
13.4, which is registered as the named obligation `corollary13_4_obligation`.
Everything stays **conditional**. Corollary 13.4 is a genuine analytic
statement the project has not proved. The book proves it through Theorem 13.2
and the Siegel–Walfisz theorem, so its constants are not effective, and
nothing here asserts an effective constant. `smallConductorInput_obligation`
is reduced, not discharged. None of this is the Sophie Germain conjecture or
evidence for it, and none of `wellFactorableBV_obligation`,
`typeI_obligation`, `siegelWalfisz_obligation` or the Chen-chain inputs is
discharged. Writing out a step a textbook leaves as an exercise is not new
mathematics.

### §22.1 WS0 — the source extraction, verbatim with page references

Read at the page images of the preliminary GSM 203 copy. As in §19.1–§21.1,
PDF page indices are zero-based: **PDF index = book page + 10**, and the
one-based PDF page number is the index plus one.

**Item 1 — Corollary 13.4** [book page 135, PDF index 145; not page 153 as
§15.2 records, see `docs/corrections.md`]. As printed:

> **Corollary 13.4.** Fix A, C ⩾ 1 and ε ∈ (0, 1/2]. Let x ⩾ 2 and
> q, m ∈ ℕ with q ⩽ (log x)^C and ω(m) ⩽ exp{(log x)^{1−ε}}. Then
> Σ_{n⩽x, (n,m)=1, n≡a (mod q)} μ(n) ≪_{ε,A,C} x/(log x)^A.

- *Fixed parameters:* A ⩾ 1, C ⩾ 1 and ε ∈ (0, 1/2]. The implied constant
  depends on **ε, A and C only**: it is uniform in x, q, a and m.
- *Range of x:* every x ⩾ 2 (real).
- *Conditions on q, a, m:* q, m ∈ ℕ, so q ⩾ 1 and m ⩾ 1. The cap is
  q ⩽ (log x)^C, and ω(m) ⩽ exp{(log x)^{1−ε}}, with ω the number of
  distinct prime factors. **No condition on a.** The statement does not
  require (a, q) = 1. The proof's first line sets d = (a, q) and reduces the
  general class to a reduced one, noting that the sum is empty unless
  (d, m) = 1.
- *Summation range:* the integers n with n ⩽ x, (n, m) = 1 and
  n ≡ a (mod q), so n ⩾ 1.
- *Proof* [same page]: with d = (a, q), a = da₁ and q = dq₁, the sum equals
  μ(d) Σ_{r⩽x/d, (r,dm)=1, r≡a₁ (mod q₁)} μ(r). This is expanded in
  characters mod q₁ as (13.13), and Theorem 13.2 is applied to
  f(n) = 1_{(n,dm)=1} μ(n) χ(n), its hypothesis (13.1) verified through
  Theorem 12.1. All main terms vanish because κ ∈ {0, −1} and Γ(κ − j) = ∞.

**Differences from the expected shape in the brief.** The book has
A, C ⩾ 1 and ε ∈ (0, 1/2]. The brief's expected shape had A, C > 0 and
ε ∈ (0, 1), which would be **stronger** than the printed statement. The
registration follows the book. The book also needs no coprimality of a and
q, so the registration needs none.

**Item 2 — Theorem 26.4, re-confirmed** [book page 281, PDF index 291,
one-based PDF page 292]:

> **Theorem 26.4.** Fix A, C ⩾ 1. If x ⩾ 3, U ∈ [1, x],
> V ∈ [e^{√log x}, x], r ∈ ℕ_{⩽x} and χ is a character of modulus
> q ⩽ (log x)^C, then max_{√x⩽y⩽x} |Σ_{n⩽y} Λ♭(n)χ(n)1_{(n,r)=1}|
> ≪_{A,C} x/(log x)^A.

The book page is **281**. `KFrameInterface.lean`'s citations of "p. 292"
give the one-based PDF page number of the same page; §15.2's "p. 281" is the
book page. The frozen file is not edited. The correction is recorded in
`docs/corrections.md`.

Note: the book writes r ∈ ℕ_{⩽x}, so r ⩾ 1. The frozen obligation quantifies
over all natural r ⩽ x, including r = 0. That case is outside Corollary
13.4's range (m ⩾ 1) and is handled separately: `Nat.Coprime n 0` holds only
for n = 1, and Λ♭(1) = 0.

**Item 3 — the proof sketch, and what it modifies.**

- *Theorem 26.4's proof* [book page 281], verbatim: "The result is proven by
  a modification of the second part of the proof of Theorem 24.3. First, we
  open the convolution Λ♭(n) = Σ_{kℓ=n}(1 ∗ Λ_{>U})(k)μ_{>V}(ℓ). Then, we
  fix the congruence class of ℓ (mod q) and use Corollary 13.4. We leave the
  details as an exercise."
- *Theorem 24.3* [book page 253, PDF index 263]: for x, y, D ⩾ 2 satisfying
  (23.18) and fixed A ⩾ 1, Σ_{n⩽x} Λ♭_sieve(n)e(αn) ≪ x/(log x)^A for every
  real α. Its proof splits by the denominator q of a rational approximation
  a/q of α, at q = (log x)^{2A+5}.
- *The second part* [book page 254, PDF index 264], the case
  q ⩽ (log x)^{2A+5}:
  - It first takes α = a/q. For w ∈ [√x, x] it expands the additive
    character by classes b ∈ ℤ/qℤ and opens Λ♭_sieve = f̃ ∗ g̃. Here f̃ is
    the Möbius part, f̃(k) = 1_{k>D, P⁻(k)>y} μ(k), and g̃(ℓ) = 1_{ℓ>y, P⁻(ℓ)>y} log ℓ.
    This is (24.7): the sum over b of e(ba/q), times the sum over ℓ of
    log ℓ, times the sum over D < k ⩽ w/ℓ with P⁻(k) > y and kℓ ≡ b (mod q)
    of μ(k).
  - It fixes ℓ and b. With d = (ℓ, q), the congruence kℓ ≡ b (mod q)
    becomes d | b and k ≡ ℓ′b/d (mod q/d).
  - Since w/ℓ ⩾ D, "Corollary 13.4 applied with m = Π_{p⩽y} p" bounds the
    innermost sum by (w/ℓ)/(log x)^{5A+12}. Summing over b and ℓ gives
    ≪ w/(log x)^{3A+5}.
  - Partial summation in β = α − a/q finishes. The range n ⩽ √x is bounded
    trivially, using |Λ♭_sieve| ⩽ log.
- *What it opens, splits, and uses.*
  - It opens the convolution, putting the **Möbius variable innermost**, over
    a long range.
  - It splits the outer sum by **residue class b (mod q)**.
  - Its inputs are Corollary 13.4 for the innermost Möbius sum (a
    coprimality condition (k, m) = 1, a log-power modulus) and the
    elementary bound Σ log ℓ/ℓ.
  - The class condition on k is solved by dividing out d = (ℓ, q). In the
    Theorem 26.4 setting a character χ (mod q) replaces e(·a/q), and
    χ(kℓ) = χ(k)χ(ℓ), so the class of ℓ can be fixed directly, with no
    division by d.

**Item 4 — the chain, for the register only.** Neither is formalised here.

- *Theorem 13.2* [book page 134, PDF index 144]: "Fix ε > 0 and J ∈ ℕ. If f,
  c_j and c̃_j are as above", the mean value Σ_{n⩽x} f(n) has the asymptotic
  expansion (13.10)/(13.11), for x ⩾ e^{(log Q)^{1+ε}}. This is a mean-value
  theorem for multiplicative functions f satisfying (13.1)–(13.2), with
  main terms carrying 1/Γ(κ − j).
- *Theorem 12.1 (Siegel–Walfisz)* [book page 118, PDF index 128; not page
  131 as §15.2 records]: "Let A > 0. There exists an absolute constant
  c > 0 such that if 1 ⩽ q ⩽ (log x)^A and a ∈ (ℤ/qℤ)*, then
  π(x; q, a) = li(x)/φ(q) + O_A(x e^{−c√log x})."
- *The chain:* Theorem 12.1 gives (13.1) for f = 1_{(n,dm)=1}μχ, Theorem 13.2
  gives the character-twisted Möbius bound, and (13.13) gives Corollary
  13.4. The O_A in Theorem 12.1 is not effective (Siegel's theorem), so
  neither are Corollary 13.4's constants.

### §22.2 WS1–WS3 — what is machine-checked

All declarations are in
`lean/PsiQ2/SophieGermain/LowerBound/SmallConductor.lean`, namespace
`PsiQ2.SmallConductor`.

**The registered obligation (WS1, frozen at this brief).**

```lean
def corollary13_4_obligation : Prop :=
  ∀ A C ε : ℝ, 1 ≤ A → 1 ≤ C → 0 < ε → ε ≤ 1 / 2 →
    ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ q a m : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ C → 1 ≤ m →
        (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤
          Real.exp ((Real.log x) ^ (1 - ε)) →
        |∑ n ∈ (Finset.Icc 1 x).filter (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n m),
            (ArithmeticFunction.moebius n : ℝ)| ≤ K * x / (Real.log x) ^ A
```

*Why it is implied by the printed statement.* It keeps every side condition
of Corollary 13.4: A, C ⩾ 1; ε ∈ (0, 1/2]; q, m ⩾ 1; q ⩽ (log x)^C; and
ω(m) ⩽ exp{(log x)^{1−ε}}. K depends only on (A, C, ε) and is uniform in x,
q, a and m, as the book's ≪_{ε,A,C}. It is weaker in three recorded ways:
- natural x ⩾ x₀ instead of every real x ⩾ 2;
- natural a instead of every integer;
- 0 < K, which costs nothing, since the book's constant can be replaced by
  max(K, 1).

It is not stronger anywhere. The brief's draft had A, C > 0 and ε ∈ (0, 1),
which would have been stronger, and was corrected against §22.1.

**The endpoints.**

```lean
theorem smallConductorInput_of_corollary13_4
    (h : corollary13_4_obligation) : smallConductorInput_obligation

theorem bombieriVinogradov_of_corollary13_4
    (h : corollary13_4_obligation) :
    ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
          K * x / (Real.log x) ^ A
```

The frozen `smallConductorInput_obligation` is proved as stated, with no
restatement. The constant is K = 4·K₁·2^{2(A+C+2)}, where K₁ is Corollary
13.4's constant at (A′, C′, ε) = (2(A+C+2), 2C+1, 1/2). It is uniform over
U, V, q, χ and r. The threshold is log x ⩾ 4W², with
W = max(4^C, 32⁴, x₁) and x₁ Corollary 13.4's threshold. The second endpoint
is the one-line composition with Brief 65's
`bombieriVinogradov_of_smallConductorInput`, so B = A + 3 as there.

**The route: the book's sketch** (the second part of the proof of Theorem
24.3, book page 254). The reviewer's suggested route coincides with it.

1. *r = 0* (`restrictedTwistedSum_lambdaFlat_zero`). (n, 0) = 1 only for
   n = 1, and Λ♭(1) = 0. This case is outside Corollary 13.4 (m ⩾ 1).
2. *Opening the convolution* (`restrictedTwistedSum_lambdaFlat_eq_sum_moebiusPart`):
   Σ_{n⩽y} Λ♭(n)χ(n)1_{(n,r)=1} = Σ_{k⩽y} (1∗Λ_{>U})(k)1_{(k,r)=1}χ(k)·M(⌊y/k⌋),
   with M(t) = Σ_{V<ℓ⩽t} μ(ℓ)χ(ℓ)1_{(ℓ,r)=1}. It uses Brief 63's
   coprimality factorization and the hyperbola rearrangement
   `convC_truncated_eq_double_sum` (Brief 61).
3. *Fixing the class* (`moebiusPrefix_eq_sum_classes`, `moebiusPart_eq_sub`).
   M(t) = Σ_{b<q} χ(b)(S_b(t) − S_b(⌊V⌋₊)) for t > ⌊V⌋₊, and M(t) = 0
   otherwise, where S_b(t) = Σ_{n⩽t, n≡b (q), (n,r)=1} μ(n) is exactly the
   obligation's sum. Corollary 13.4 needs no coprimality of the class.
   χ(b) = 0 for (b, q) > 1 in any case.
4. *One scale* (`abs_moebiusClassSum_le`). For a natural s ⩾ e^{√(log x)/2}
   (true for s ⩾ ⌊V⌋₊, by `exp_half_le_floor`), each condition of Corollary
   13.4 at x = s is a separate lemma with an explicit threshold:
   - log s ⩾ √(log x)/2;
   - q ⩽ (log x)^C ⩽ (log s)^{2C+1} (`rpow_le_rpow_two_mul_add_one`, once
     log s ⩾ 4^C);
   - ω(r) ⩽ 2 log x ⩽ exp{(log s)^{1/2}} (`cardDistinctFactors_le_two_log`
     from 2^{ω(r)} ⩽ r, then `two_mul_le_exp_sqrt` once log s ⩾ 32⁴);
   - s ⩾ x₁.

   Together they give |S_b(s)| ⩽ K₁·2^{2(A+C+2)}·s/(log x)^{A+C+2}
   (`rpow_le_two_rpow_mul_rpow`).
5. *The assembly* (`norm_moebiusPart_le`, `norm_restrictedTwistedSum_lambdaFlat_le`).
   Summing over the q ⩽ (log x)^C classes gives
   ‖M(t)‖ ⩽ 2K₁2^{2(A+C+2)}·t/(log x)^{A+2}. Then |(1∗Λ_{>U})(k)| ⩽ log k
   (Brief 63), ⌊y/k⌋ ⩽ y/k and Σ_{k⩽y} 1/k ⩽ 1 + log x bound every y ⩽ x,
   and `windowedMaxRestricted_le_of_forall` bounds the windowed maximum.

**Closure check.** I walked both endpoints' dependency closures. The only
obligation in either is `corollary13_4_obligation`, and the only one that is
assumed is that hypothesis. `smallConductorInput_obligation` appears only as
the proved conclusion of the first endpoint, and as an intermediate proved
statement in the second. The closures also contain an auto-generated
auxiliary constant `corollary13_4_obligation._proof_1`, a numeral-instance
proof `(1 + 1).AtLeastTwo` inside the definition, not an obligation. Axioms:
`propext`, `Classical.choice`, `Quot.sound`.

**Costing.** `SmallConductor.lean` is about 750 lines, docstrings included,
against a 500–1200 estimate.

### §22.3 Obligation register — the §21.3 successor

| Item | Status after Brief 66 |
|---|---|
| `smallConductorInput_obligation` (frozen, Brief 60) | **Reduced, not discharged** — implied by `corollary13_4_obligation` (`smallConductorInput_of_corollary13_4`, machine-checked). Still registered and frozen. |
| `corollary13_4_obligation` (frozen, Brief 66) | **Open** — Corollary 13.4 (book page 135). The book proves it from Theorem 13.2 (book page 134) fed by Theorem 12.1, Siegel–Walfisz (book page 118). Ineffective. Not proved here. |
| The Bombieri–Vinogradov theorem for Λ, Δ_Λ form | **Conditional on `corollary13_4_obligation` alone** — `bombieriVinogradov_of_corollary13_4`. |
| `siegelWalfisz_obligation` | **Open, unchanged.** |
| `wellFactorableBV_obligation` | **Open, unchanged.** |
| `typeI_obligation` | **Open, unchanged.** |
| Chen-chain input `ChenWeightedSieveInput` | **Open, unchanged.** |
| `bilinearDistribution_obligation`, canonical `largeSieve_obligation` | **Open** — untouched. |
| `typeIICharacterSum_obligation` (frozen, Brief 60) | Superseded, not discharged; unchanged. |

**How `corollary13_4_obligation` relates to `siegelWalfisz_obligation`.**
The shapes differ in three ways:
- *what is counted:* `corollary13_4_obligation` bounds Möbius sums over the
  integers n ⩽ x in any class a (mod q) with (n, m) = 1, where
  ω(m) ⩽ exp{(log x)^{1−ε}}. `siegelWalfisz_obligation` bounds prime counts
  π(x; q, a) − li(x)/φ(q) in coprime classes, with no condition on m;
- *the error:* x/(log x)^A for every fixed A, against a fixed
  x·e^{−c√log x};
- *the moduli:* both are pointwise at log-power moduli.

Neither is claimed here to imply the other. In the book, Corollary 13.4 is
derived from Theorem 12.1 through Theorem 13.2, and that derivation is not
formalised.

No frozen statement was modified.

## §23 Brief 67 — Corollary 13.4 from Theorem 13.2 and Siegel–Walfisz

Brief 66 left the Bombieri–Vinogradov theorem for Λ conditional on one
obligation, `corollary13_4_obligation` (Koukoulopoulos' Corollary 13.4). The
book proves Corollary 13.4 on the same page from Theorem 13.2 and Theorem 12.1
(Siegel–Walfisz). This brief formalises that proof. The result stays
conditional, now on two named inputs: `theorem13_2_obligation`, a mean-value
theorem for multiplicative functions, and `siegelWalfisz_obligation`. Neither
is proved here.

### §23.1 WS0 — the source extraction, verbatim with page references

Source: Koukoulopoulos, *The Distribution of Prime Numbers*, GSM 203,
author's preliminary version, `tmp/koukoulopoulos.pdf`. Every page was
rendered and read at the image. For arabic page numbers, PDF index =
zero-based index = book page + 10.

**1. The setting of Theorem 13.2: everything "as above".**

- *Hypothesis (13.1)*, book page 130 (PDF index 140): "we assume that there
  is some κ ∈ ℂ and some parameter Q ⩾ 2 such that

  (13.1)  Σ_{p⩽x} f(p) log p = κx + O_A(x/(log x)^A)   (x ⩾ Q)

  for each fixed A > 0. We think of κ as being fixed and Q as varying."

  So κ is complex, and Q ⩾ 2 is real. The hypothesis is a sum over primes
  only, assumed for every real x ⩾ Q and every A > 0. Its implied constant
  depends on A.
- *Hypothesis (13.2)*, book page 131 (PDF index 141): "assume that there is a
  fixed k ∈ ℕ such that (13.2) |f| ⩽ τ_k. We call such a function
  divisor-bounded." τ_k is the k-fold divisor function, so τ_1 = 1 on n ⩾ 1.
  f is a multiplicative function (page 130).
- *The worked examples*, page 131: "if f = μ, then (13.1) and (13.2) hold with
  κ = −1, k = 1 and Q = 2, whereas when f = μχ for a non-principal character
  χ (mod q), then κ = 0, k = 1 and Q = exp{q^ε} by the Siegel–Walfisz theorem
  (Theorem 12.1)."
- *The coefficients*, page 133 (PDF index 143), (13.7):
  c_j = (d^j/j!ds^j)|_{s=1} (s−1)^κ F(s) and
  c̃_j = (d^j/j!ds^j)|_{s=1} (s−1)^κ F(s)/s, "the Taylor coefficients about 1
  of the functions (s−1)^κ F(s) and (s−1)^κ F(s)/s", where F is the
  Dirichlet series of f. (13.8) links them: c̃_j = Σ_{a=0}^j (−1)^a c_{j−a}.
  (13.9) gives c_0 = c̃_0 as an Euler product. "We will prove in Lemma
  13.5(a) that c_j, c̃_j ≪_{j,k} (log Q)^{j+2k}." That (s−1)^κ F(s) extends to
  Re s ⩾ 1 is Lemma 13.5(a).
- *Theorem 13.2*, book page 134 (PDF index 144), verbatim:

  "**Theorem 13.2.** Fix ε > 0 and J ∈ ℕ. If f, c_j and c̃_j are as above,
  then

  (13.10) Σ_{n⩽x} f(n) = ∫_2^x Σ_{j=0}^{J−1} c_j (log y)^{κ−j−1}/Γ(κ−j) dy
          + O( x(log Q)^{2k+J−1} / (log x)^{J+1−Re(κ)} )

  (13.11) = x Σ_{j=0}^{J−1} c̃_j (log x)^{κ−j−1}/Γ(κ−j)
          + O( x(log Q)^{2k+J−1} / (log x)^{J+1−Re(κ)} )

  for x ⩾ e^{(log Q)^{1+ε}}. The implied constants depend at most on k, J, ε
  and the implied constant in (13.1) for A large enough in terms of k, J and
  ε."

  - Every main term carries the factor 1/Γ(κ−j), j = 0, …, J−1.
  - The error term is explicit in Q and x.
  - The range is real x ⩾ e^{(log Q)^{1+ε}}.
  - The implied constant is uniform in f, Q and x. It depends on k, J, ε and
    the (13.1) constant at one A = A(k, J, ε).
- *Remark 13.3*, page 134: "Note that when κ ∈ ℤ_{⩽0}, then all the main terms
  in (13.10) vanish because of the poles of the Gamma function at 0, −1, −2,
  …. Hence, for each fixed ε > 0 and A > 0, we infer that
  (13.12) Σ_{n⩽x} f(n) ≪_{A,ε} x/(log x)^A (x ⩾ e^{(log Q)^{1+ε}})."
- *|κ| ⩽ k*, page 137, in the proof: "note that for (13.1) and (13.2) both to
  hold, we must have |κ| ⩽ k."

**2. What the book's proof of Theorem 13.2 uses** (pages 136–140; PDF
indices 146–150), for the register.

The proof works with f(n)(log n)^m for a large fixed m.
- It applies a smoothed Perron inversion ((7.3), giving (13.16)) along
  Re s = 1 + 1/log x, with T = (log x)^{2k+J+1} (13.15).
- It bounds the short-interval remainder and the large-|t| range with
  Theorem 7.4 (mean values of τ_k).
- It evaluates the range |t| ⩽ 1/log Q with Lemma 13.5(d), a Taylor expansion
  of F^{(m)} at s = 1, and Lemma 13.1, a Mellin-inversion formula
  (page 132–133).
- It removes (log n)^m by partial summation, and expands as in Example 1.6.

Lemma 13.5 (page 136, proved on pages 138–140) is the analytic core:
- (a) (s−1)^κ F(s) has a C^∞ extension to Re s ⩾ 1;
- (b) the bounds on c_j;
- (c) F^{(m)}(s) ≪ |t|^ε + (log Q)^{m+3k} on σ ⩾ 1, |t| ⩾ 1/log Q;
- (d) the Taylor expansion.

Its proof uses:
- "The function ζ(s)(s−1) is analytic and non-zero in an open neighborhood of
  the half-plane Re(s) ⩾ 1", the non-vanishing of ζ on the line Re s = 1;
- the bound (ζ^κ)^{(m)}(s) ≪_m |t|^ε of Exercise 8.4(c);
- an adaptation of the proof of Theorem 11.2 and of Theorem 4.5 (partial
  summation against (13.1)).

So Theorem 13.2 needs complex analysis and ζ's non-vanishing on Re s = 1.
Its only arithmetic information about f is (13.1) and (13.2). The prime
number theorem with an error term, and any zero-free region to the left of
Re s = 1, enter only through the hypothesis (13.1). Theorem 13.2 is not
elementary, and it is not proved here.

**3. The proof of Corollary 13.4**, book page 135 (PDF index 145), step by
step. The statement is recorded in §22.1:
- A, C ⩾ 1 and ε ∈ (0, 1/2]; x ⩾ 2; q, m ∈ ℕ with q ⩽ (log x)^C and
  ω(m) ⩽ exp{(log x)^{1−ε}};
- Σ_{n⩽x, (n,m)=1, n≡a (mod q)} μ(n) ≪_{ε,A,C} x/(log x)^A.

The proof:
1. *Reduction through d.* "Let d = (a, q) and write a = da₁ and q = dq₁. If
   n ≡ a (mod q), then d|n. Hence, for the sum in the statement of the
   corollary to have any terms, we must have (d, m) = 1. In this case, we
   write n = dr, so that
   Σ_{n⩽x, (n,m)=1, n≡a (mod q)} μ(n) = Σ_{r⩽x/d, (r,m)=1, r≡a₁ (mod q₁)} μ(dr)
   = μ(d) Σ_{r⩽x/d, (r,dm)=1, r≡a₁ (mod q₁)} μ(r)."
2. *The character expansion (13.13).* "Since (a₁, q₁) = 1, we may expand the
   condition r ≡ a₁ (mod q₁) using Dirichlet characters":
   (13.13) Σ μ(n) = (μ(d)/φ(q₁)) Σ_{χ (mod q₁)} χ̄(a₁) Σ_{r⩽x/d, (r,dm)=1} μ(r)χ(r).
3. *The choice of f and κ.* "Fix χ (mod q₁) and note that
   x/d ⩾ x/q ⩾ x/(log x)^C. We shall apply Theorem 13.2 with
   f(n) = 1_{(n,dm)=1} μ(n) χ(n)." So κ = −1_{χ=χ₀}: κ = −1 for the principal
   character and κ = 0 otherwise.
4. *Verifying (13.1) through Theorem 12.1.* "For this function, Theorem 12.1
   implies that
   Σ_{p⩽w} f(p) log p = −Σ_{p⩽w} χ(p) log p + O(ω(dm) log w)
   = −1_{χ=χ₀} w + O_M(w e^{−c√log w} + ω(dm) log w)
   for all w ⩾ exp(q₁^{1/M}), where M > 0 is arbitrarily large but fixed, and
   c is an absolute positive constant."
   - Theorem 12.1 enters through Σ_{p⩽w} χ(p) log p, by partial summation
     from π(w; q₁, b) and orthogonality. The book does not write this step
     out.
   - The term ω(dm) log w accounts for the primes dividing dm.
5. *The parameters.* "Note that ω(d) ≪ log q for d|q. Hence, taking
   M = (1 + ε)C yields (13.1) with parameters κ = −1_{χ=χ₀} and
   log Q = max{q^{1/((1+ε)C)}, (log ω(m))^{1/(1−ε²)}}. Moreover, (13.2)
   clearly holds with k = 1."
   - *This is where the ω(m) condition is used*: it makes the error
     ω(dm) log w at most w/(log w)^A for every w ⩾ Q.
6. *Applying Theorem 13.2.* "Notice that our assumptions on x, m and q imply
   that log x ⩾ max{q^{1/C}, (log ω(m))^{1/(1−ε)}} = (log Q)^{1+ε}.
   Consequently, Theorem 13.2 implies that
   Σ_{r⩽x/d, (r,dm)=1} μ(r)χ(r) ≪ (x/d)/(log(x/d))^A ≪ x/(log x)^A
   (all the main terms vanish because either κ = 0 or κ = −1 here, whence
   Γ(κ − j) = ∞ for all j ∈ ℤ_{⩾0}). Inserting the above estimate into (13.13)
   completes the proof."

The proof cites no other numbered result. Remark 13.3 (above) is the
vanishing of the main terms. The book applies Theorem 13.2 at x/d while
checking the range at x, and takes the J needed for the saving (log x)^{−A}
implicitly. The formal proof checks both explicitly (§23.2).

**4. Theorem 12.1 against `siegelWalfisz_obligation`.**

Theorem 12.1, book page 118 (PDF index 128), verbatim: "**Theorem 12.1**
(Siegel–Walfisz). Let A > 0. There exists an absolute constant c > 0 such
that if 1 ⩽ q ⩽ (log x)^A and a ∈ (ℤ/qℤ)*, then
π(x; q, a) = li(x)/φ(q) + O_A(x e^{−c√log x})."

The notation page (book page xii, PDF index 10): "We also let
li(x) = ∫_2^x dt/log t denote the logarithmic integral."

The registered `siegelWalfisz_obligation` (`AnalyticObligations.lean`,
frozen) says, for every A > 0: there are C, c > 0 and x₀ such that for natural
x ⩾ x₀, 1 ⩽ q ⩽ (log x)^A and (a, q) = 1,
|π(x; q, a) − logIntegral(x)/φ(q)| ⩽ C·x·e^{−c√log x}.

Clause by clause:

| Clause | Theorem 12.1 | `siegelWalfisz_obligation` | Direction |
|---|---|---|---|
| A | every A > 0 | every A > 0 | equal |
| c | absolute, independent of A | may depend on A | registered is weaker |
| Implied constant | depends on A | C depends on A | equal |
| Range of q | 1 ⩽ q ⩽ (log x)^A | 1 ⩽ q ⩽ (log x)^A | equal |
| Class a | a ∈ (ℤ/qℤ)* | natural a with (a, q) = 1 | equal |
| π(x; q, a) | primes p ⩽ x, p ≡ a (mod q) | `primeCountAP`: primes in `range (x+1)` with p ≡ a [MOD q] | equal at natural x |
| li(x) | ∫_2^x dt/log t | `logIntegral x = ∫ t in 2..x, (log t)⁻¹` | equal |
| Range of x | every x where the hypotheses hold | natural x ⩾ x₀ | registered is weaker |

The printed theorem therefore implies the registered obligation. This brief
uses `siegelWalfisz_obligation` as its prime input and registers no
`theorem12_1_obligation`.

### §23.2 WS1–WS3 — what is machine-checked

All declarations are in
`lean/PsiQ2/SophieGermain/LowerBound/MoebiusProgressions.lean`, namespace
`PsiQ2.MoebiusProgressions`.

**The registered obligation (WS1, frozen at this brief).**

```lean
def theorem13_2_obligation : Prop :=
  ∀ (ε : ℝ) (J : ℕ) (κ : ℤ) (C : ℝ → ℝ), 0 < ε → 1 ≤ J → (κ = 0 ∨ κ = -1) →
    ∃ K : ℝ, ∀ (f : ArithmeticFunction ℂ) (Q : ℝ), f.IsMultiplicative → 2 ≤ Q →
      (∀ n : ℕ, ‖f n‖ ≤ 1) →
      (∀ A : ℝ, 0 < A → ∀ x : ℝ, Q ≤ x →
        ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) -
            (κ : ℂ) * (x : ℂ)‖ ≤ C A * x / Real.log x ^ A) →
      ∀ x : ℕ, Real.exp (Real.log Q ^ (1 + ε)) ≤ x →
        ‖∑ n ∈ Finset.Icc 1 x, f n‖ ≤
          K * x * Real.log Q ^ (J + 1) / Real.log x ^ ((J : ℝ) + 1 - κ)
```

*Why the printed Theorem 13.2 implies it.* It is a specialisation:
- **Fixed parameters:** κ ∈ {0, −1} and k = 1, the values Corollary 13.4's
  proof uses (§23.1). With k = 1, (13.2) is |f| ⩽ τ₁ = 1. ε > 0 and J ⩾ 1
  stay free.
- **The main terms vanish.** Each main term of (13.11) is
  x c̃_j (log x)^{κ−j−1}/Γ(κ − j) for 0 ⩽ j ⩽ J − 1. For κ ∈ {0, −1} and
  j ⩾ 0, κ − j is a non-positive integer, a pole of Γ, so 1/Γ(κ − j) = 0,
  and c̃_j is finite (Lemma 13.5(b)). Remark 13.3 (book page 134) says the
  same. No c̃_j term survives; what is left is the error term
  O(x (log Q)^{2k+J−1}/(log x)^{J+1−Re κ}), with 2k + J − 1 = J + 1 at k = 1.
- **Hypotheses as printed:** f multiplicative, Q ⩾ 2 real, (13.1) for every
  A > 0 and every real x ⩾ Q with constant C(A), and (13.2).
- **Range and constant as printed:** x ⩾ e^{(log Q)^{1+ε}}. K is chosen
  after (ε, J, κ, C) and is uniform in f, Q and x. The book's constant
  depends on k, J, ε and one (13.1) constant; letting K depend on all of C
  and on κ is weaker.
- **Weaker in one recorded way:** natural x in the conclusion.

It is not more general than the book anywhere: κ only in {0, −1}, k = 1,
J ⩾ 1.

**The prime input (WS2, a named `Prop`, not an obligation).**

```lean
def primeInputForThm13_2 : Prop :=
  ∀ M δ A : ℝ, 0 < M → 0 < δ → 0 < A → ∃ C w₀ : ℝ,
    ∀ w : ℝ, w₀ ≤ w → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n₀ : ℕ),
      1 ≤ q → 1 ≤ n₀ → (q : ℝ) ≤ Real.log w ^ M →
      (ArithmeticFunction.cardDistinctFactors n₀ : ℝ) ≤ Real.exp (Real.log w ^ (1 - δ)) →
      ‖∑ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter (fun p => p.Prime ∧ Nat.Coprime p n₀),
          χ p * (Real.log p : ℂ) - (if χ = 1 then (w : ℂ) else 0)‖ ≤
        C * w / Real.log w ^ A
```

It is the first display of the book's proof of Corollary 13.4, with the error
w e^{−c√log w} + ω(dm) log w already turned into w/(log w)^A.

**The endpoints.**

```lean
theorem corollary13_4_of_theorem13_2_and_primeInput
    (h₁ : theorem13_2_obligation) (h₂ : primeInputForThm13_2) :
    SmallConductor.corollary13_4_obligation

theorem primeInputForThm13_2_of_siegelWalfisz
    (h : siegelWalfisz_obligation) : primeInputForThm13_2

theorem corollary13_4_of_theorem13_2
    (h₁ : theorem13_2_obligation) (h₂ : siegelWalfisz_obligation) :
    SmallConductor.corollary13_4_obligation

theorem bombieriVinogradov_of_theorem13_2_and_siegelWalfisz
    (h₁ : theorem13_2_obligation) (h₂ : siegelWalfisz_obligation) :
    ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
          K * x / (Real.log x) ^ A
```

Both WS2 and WS3 closed. The frozen `corollary13_4_obligation` is proved as
stated. The Bombieri–Vinogradov endpoint is the composition with Brief 66's
`bombieriVinogradov_of_corollary13_4`, so B = A + 3, as there.

**WS2, the Möbius side: the book's proof** (book page 135).
1. *Reduction through d = (a, q)* (`moebiusAP_eq`, `abs_moebiusAP_le`). The
   sum is μ(d) times the sum over r ⩽ x/d, (r, dm) = 1, r ≡ a/d (mod q/d),
   and it is empty unless (d, m) = 1. ω(dm) ⩽ ω(d) + ω(m)
   (`cardDistinctFactors_mul_le`).
2. *The character expansion (13.13)* (`norm_sum_class_le`), by orthogonality
   mod q/d at the unit a/d.
3. *f = 1_{(n,dm)=1} μ χ* (`twistedMoebius`): multiplicative, |f| ⩽ 1, and
   Σ_{p⩽w} f(p) log p = −Σ_{p⩽w, (p,dm)=1} χ(p) log p
   (`sum_prime_twistedMoebius`). So κ = −1 for χ principal and κ = 0
   otherwise (`kappaOf`, `hyp131_eq`).
4. *(13.1) at every scale w ⩾ Q* (`primeInput_all_scales`): the prime input
   above its threshold, and the trivial bound ‖dev‖ ⩽ w log w + w below it.
5. *Theorem 13.2 applied* (`twistedMoebius_sum_le`), then summed over the
   characters and divided by φ(q/d) (`reduced_le`).

Parameters, for the target A, C ⩾ 1 and 0 < ε ⩽ 1/2:
- log Q = (log x)^{1−ε/4};
- the prime input at M = 2C and δ = ε/4;
- Theorem 13.2 at ε′ = ε/8 and J = ⌈4A/ε⌉.

They differ from the book's (it takes log Q from q and ω(m) directly). With
this choice every range check is a monotone inequality in log x, each its
own lemma (`range_ok`, `modulus_ok`, `omega_ok`, `sizes_ok`). The book checks
the range at x but applies Theorem 13.2 at x/d; the formal proof checks
log⌊x/d⌋ ⩾ (log x)/2 (`half_log_le_log_div`). Constant: 2^{J+1}K + 1, with K
from Theorem 13.2. Threshold: log x ⩾ max(512, (8C)², 2^{8/ε}, 2^{4/ε}).

**WS3, the prime side from Siegel–Walfisz.** The book does not write this
step out (§23.1); the formal route is discrete partial summation, so no
integral of a step function is needed.
1. *Partial summation* (`thetaAP_eq_abel`):
   θ(N; q, b) = π(N; q, b) log N − Σ_{2⩽n<N} π(n; q, b)(log(n+1) − log n).
2. *The logarithmic integral* (`logIntegral_succ_sub_bounds`,
   `abs_liAbel_sub_le`): 1/log(n+1) ⩽ li(n+1) − li(n) ⩽ 1/log n, so the
   same partial summation applied to li gives N + O(log N).
3. *The error* (`abs_remainder_le`, `swError_large`, `theta_bound`).
   Siegel–Walfisz at exponent M + 1 covers every n ∈ [√N, N], where
   q ⩽ (log N)^M ⩽ (log n)^{M+1} once log N ⩾ 2^{M+1}. Below √N the trivial
   bound |E(n)| ⩽ 4n is used. The saving e^{−(c/2)√log N} beats every power
   of log N once c² log N ⩾ (8(B+1))⁴ (`rpow_le_exp_mul_sqrt`). Result:
   |θ(N; q, b) − liAbel(N)/φ(q)| ⩽ K N/(log N)^B for (b, q) = 1.
4. *Characters* (`primeCharSum_eq_sum_classes`, `sum_range_char`,
   `primeCharSum_bound`): Σ_{p⩽N} χ(p) log p = Σ_{b<q} χ(b) θ(N; q, b),
   with main term 1_{χ=χ₀} N by orthogonality. The classes with (b, q) > 1
   carry χ(b) = 0, and the q ⩽ (log N)^M classes cost M powers of log N.
5. *The primes dividing n₀* (`sum_coprime_primes_eq`, `norm_removed_le`,
   `omega_term_le`): at most ω(n₀) of them, each of weight at most log w.
   The condition ω(n₀) ⩽ exp((log w)^{1−δ}) makes their total at most
   w/(log w)^A once log w ⩾ max((4(A+1))², 2^{1/δ}).
6. *Real w* (`floor_facts`, `modulus_at_floor`): N = ⌊w⌋₊ has |N − w| ⩽ 1
   and log N ⩾ (log w)/2.

Constant of `primeInputForThm13_2_of_siegelWalfisz`: max(K, 0)·2^A + 2,
with K from step 4.

**Closure check.** I walked the dependency closures of
`corollary13_4_of_theorem13_2`,
`bombieriVinogradov_of_theorem13_2_and_siegelWalfisz` and
`primeInputForThm13_2_of_siegelWalfisz`.
- The statements of the two final endpoints assume exactly
  `theorem13_2_obligation` and `siegelWalfisz_obligation`, and no other
  obligation.
- `corollary13_4_obligation` appears only as a proved statement: the
  conclusion of the first endpoint, and an intermediate step in the second.
  `smallConductorInput_obligation` appears only as an intermediate proved
  statement in the second.
- The closures also contain the auto-generated numeral-instance proofs
  `theorem13_2_obligation._proof_1` and `corollary13_4_obligation._proof_1`
  inside the definitions. They are not obligations.
- `primeInputForThm13_2_of_siegelWalfisz` has only
  `siegelWalfisz_obligation` in its closure.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.

**Costing.** `MoebiusProgressions.lean` is about 2040 lines, docstrings
included, against a 1500–3000 estimate.

### §23.3 Obligation register — the §22.3 successor

| Item | Status after Brief 67 |
|---|---|
| `corollary13_4_obligation` (frozen, Brief 66) | **Reduced, not discharged** — implied by `theorem13_2_obligation` and `siegelWalfisz_obligation` (`corollary13_4_of_theorem13_2`, machine-checked). Still registered and frozen. |
| `theorem13_2_obligation` (frozen, Brief 67) | **Open** — Koukoulopoulos' Theorem 13.2 (book page 134), a mean-value theorem for multiplicative functions, registered as the specialisation κ ∈ {0, −1}, k = 1, with the derivation in §23.2. The book's proof (pages 136–140) uses a smoothed Perron inversion, Theorem 7.4, Lemma 13.1 and Lemma 13.5, whose proof uses that ζ(s)(s − 1) is analytic and non-zero near Re s ⩾ 1. It is not elementary. Not proved here. |
| `siegelWalfisz_obligation` (frozen) | **Open** — now the only prime-distribution input behind the Bombieri–Vinogradov theorem. Theorem 12.1 as printed implies it (§23.1, item 4: equal clause by clause, except that the registered c may depend on A and x is natural, both weaker). Rests on Siegel's theorem; ineffective. |
| `smallConductorInput_obligation` (frozen, Brief 60) | **Reduced, not discharged** — unchanged since Brief 66; still registered and frozen. |
| The Bombieri–Vinogradov theorem for Λ, Δ_Λ form | **Conditional on `theorem13_2_obligation` and `siegelWalfisz_obligation`** — `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz`. |
| `wellFactorableBV_obligation` | **Open, unchanged.** |
| `typeI_obligation` | **Open, unchanged.** |
| Chen-chain input `ChenWeightedSieveInput` | **Open, unchanged.** |
| `bilinearDistribution_obligation`, canonical `largeSieve_obligation` | **Open** — untouched. |
| `typeIICharacterSum_obligation` (frozen, Brief 60) | Superseded, not discharged; unchanged. |

"Siegel–Walfisz is the only prime input" describes the hypotheses: it is the
only one that is a statement about primes. Theorem 13.2 is about
multiplicative functions in general, but its proof is analytic, and nothing
here claims otherwise.

No frozen statement was modified.

## §24 Brief 68 — consolidation: the obligation audit, the status page, documentation hygiene

Brief 68 is consolidation. Nothing in it changes what is proved: no
obligation is discharged, no statement is strengthened or weakened, and no
frozen statement or document is edited. Its machine-checked part is an
audit of what the headline theorems assume (`#obligation_audit`,
`lean/PsiQ2/Audit/ObligationAudit.lean`, run by
`scripts/obligation_audit.lean`). Its sorted output is committed as
`lean/PsiQ2/OBLIGATIONS_baseline.txt`, and `check.sh` now fails if the
output ever differs from it. The summary page built from that baseline is
`docs/STATUS.md`.

**What the audit reads.** The inventory has 31 named hypotheses: the 19
`_obligation` definitions, the other closed `Prop` definitions
(`SGDyadic`, `SGInfinite`, `ChenWeightedSieveInput`, `chenL3MissingSpan`,
`chen_exception_dominance_open_item`, `primeInputForThm13_2`, and the
`ψ′`-track statements `AAIStatement`, `Lemma24Statement`, `Thm31Statement`,
`Thm9Statement`), and the two parameterised predicates `ResidualQ2Statement`
and `RestrictionAwareSmallConductorInput`. The headline list has 144
theorems: the 142 declarations the paper's §10 names, every theorem the
README's status text names (all already among them), and the endpoints of
Briefs 61–67 (adding `primeInputForThm13_2_of_siegelWalfisz` and
`corollary13_4_of_theorem13_2_and_primeInput`). For each headline theorem
the audit prints its named premises, its other propositional premises by head
symbol, its axioms, and the named hypotheses in its dependency closure
(types and values, theorem bodies included), split into those assumed, those
proved inside the closure, and those occurring only inside the definition of
another named hypothesis. It reports any hypothesis that is in a closure
without being assumed or proved. There are none.

**What it found.** Every one of the 144 headline theorems depends only on
`propext`, `Classical.choice` and `Quot.sound`. Exactly twelve assume a named
hypothesis, and each assumes what its docstring and the documents say:

| theorem | assumes |
|---|---|
| `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz`, `corollary13_4_of_theorem13_2` | `theorem13_2_obligation`, `siegelWalfisz_obligation` |
| `corollary13_4_of_theorem13_2_and_primeInput` | `primeInputForThm13_2`, `theorem13_2_obligation` |
| `primeInputForThm13_2_of_siegelWalfisz` | `siegelWalfisz_obligation` |
| `bombieriVinogradov_of_corollary13_4`, `smallConductorInput_of_corollary13_4` | `corollary13_4_obligation` |
| `bombieriVinogradov_of_smallConductorInput` | `smallConductorInput_obligation` |
| `eventually_NT_of_sgDyadic` | `SGDyadic` |
| `exists_prime_almostPrime_two_mul_add_one_of_chenInput` | `ChenWeightedSieveInput` |
| `exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap` | `chenL3MissingSpan` and the bundle `ChenDistributionInputs` |
| `largeSieve_obligation_implies_uniform` | `largeSieve_obligation` |
| `typeIICharacterSum_obligation_implies_corrected` | `typeIICharacterSum_obligation` |

`chenWeightedSieveInput_of_sieveOutput` assumes the bundle
`ChenSieveOutputInput`, a structure, not a `Prop`. In the final
Bombieri–Vinogradov endpoint, `corollary13_4_obligation`,
`smallConductorInput_obligation` and `primeInputForThm13_2` occur only as
proved statements.

### §24.1 Reconciliation with the registers and the README

The machine-derived status of every named hypothesis was compared with the
registers of §15–§23 (latest, §23.3), with `sg_chen_bridge.md` and with the
README. Each disagreement is listed below. None is a case of a theorem assuming
something the documents say it does not.

1. **The four Chen distribution obligations.** `wellFactorableBV_obligation`,
   `almostPrimeDistribution_obligation`, `nonConcentration_obligation` and
   `typeII_obligation` are "open" in the registers and "reduced" in the audit.
   The only theorems concluding them are the structure projections
   `ChenDistributionInputs.wfBV` and its siblings, whose premise is the bundle
   whose fields are these four obligations. The audit's "reduced" is
   correct as a machine fact and empty as mathematics. The registers' "open"
   is the substantive status, and `docs/STATUS.md` shows both, with a
   footnote.
2. **`ChenWeightedSieveInput`.** §23.3 says "Open, unchanged"; the audit says
   "reduced", by `chenWeightedSieveInput_of_sieveOutput` from the bundle
   `ChenSieveOutputInput` (Brief 48). Both are right: it is reduced to the
   four sieve-output estimates, none of which is proved. §23.3's shorthand
   omits the reduction that `sg_chen_bridge.md` records.
3. **`SGInfinite`.** The audit says "reduced": `sgInfinite_of_NT_…` conclude it
   from the hypothesis that NT holds for infinitely many primes in a class.
   That hypothesis is an unregistered open statement, not a named one. The
   Sophie Germain conjecture is open; `docs/STATUS.md` says so.
4. **`gaussSumNormPrimitive_obligation`.** §8.1 calls the interface
   "discharged by mathlib" and the obligation "open as registered". The audit
   says "open". These agree: no theorem concludes the registered `Prop`, and
   the transfer consumes mathlib's `DirichletCharacter.norm_gaussSum_stdAddChar`
   instead.
5. **`Thm9Statement`.** It is open (it records Herzog–Longobardi–Maj's
   Theorem 9 as a statement), and no headline theorem assumes it. No document
   claims otherwise; it is recorded here because the registers of this file
   do not cover the `ψ′` track.
6. **README, "Current status".** It opened "Current frozen research tag:
   **`brief-50`**", which has been stale since Brief 51. Brief 68 rewrites the
   section as a short summary pointing to `docs/STATUS.md`, and moves the
   per-brief text, unchanged, into the history section.
7. **README, "Formal verification status".** It said `check.sh` checks frozen
   fingerprints "for Briefs 21–42". It checks Briefs 21–42, 44, 45, 47–54,
   56, 57 and 60–68 (Briefs 43, 46, 55, 58 and 59 have no
   fingerprint file). Corrected in Brief 68.
8. **`docs/INDEX.md`.** It described the notebook as "currently through
   Brief 50" and this file as "Briefs 51–53"; both run through Brief 67 (now
   68). Corrected in Brief 68.

All the other statuses agree with the registers. These are
`typeIICharacterSumCorrected`, `largeSieveUniform`, `characterLargeSieve`,
`additiveToCharacterTransfer`, `conductorReorganization`,
`coprimeVarianceLargeSieve` and `chen_exception_dominance_open_item` (all
proved); `smallConductorInput`, `corollary13_4` and `primeInputForThm13_2`
(reduced); and `siegelWalfisz`, `theorem13_2`, `typeI`,
`bilinearDistribution`, the canonical `largeSieve`, `chenL3MissingSpan`,
`SGDyadic` and `RestrictionAwareSmallConductorInput` (open).
`typeIICharacterSum_obligation` is open and, as the registers say,
superseded.

### §24.2 Paper map: differences for the reviewer

The paper (`paper/Sophie Germain primes and the arithmetic input.md`, at tag
`brief-67`) was read against the Lean statements of the declarations its §10
names. It was not edited. The paper map itself is in `docs/STATUS.md` §4.
Differences of substance:

1. **Theorem 28 states `B = A + 3`; the Lean statement says `∃ B`.** The paper
   asserts the range `Q ≤ √x/(log x)^{A+3}`. `bombieriVinogradov_of_smallConductorInput`
   (and both later forms) conclude `∀ A ≥ 1, ∃ B K, …`. The proof uses
   `B = A + 3`, and its docstring says so, but the formal statement does not
   pin it. As stated in Lean, the theorem is weaker than the paper's wording.
   A frozen statement cannot change; a later brief could add a companion
   endpoint with `B = A + 3` explicit.
2. **Hypothesis (S) has a real window; the Lean predicate an integer one.**
   The paper writes `max_{√x≤y≤x}` over real `y`, which includes the partial
   sum to `⌊√x⌋`. `windowedMaxRestricted` ranges over integers `y ≥ √x`, which
   omits that sum when `√x` is not an integer (§19.2 recorded the same point
   for Corollary 26.7). The Lean hypothesis asserts slightly less, so
   Theorem 28 in Lean assumes no more than the paper says.
3. **Theorem 26 assumes `r ≥ 1`; the Lean theorems take any natural `r`.** The
   Lean form is more general; for `r = 0` the restricted sum is empty past
   `n = 1`.
4. **Hypotheses (SW), (M) and (T): natural `x` (and natural `a` in (M)).** The
   paper states them for real `x`. The Lean forms quantify over natural `x`,
   which is weaker, as the paper's "in a form that his printed statement
   implies" already says.
5. **§10's folder sentence.** §10 opens "in the folder
   lean/PsiQ2/SophieGermain", while Theorem 20 and Lemma 23 live in
   `lean/PsiQ2/Analytic`, as the closing paragraph of §10 itself says. The
   tag reference will be `brief-68` at the next paper update.

§10's claim that "every listed declaration depends only on Lean's standard
axioms" is confirmed by the audit for all 142 listed declarations.

### §24.3 Documentation hygiene

**Links and paths.** `tools/check_doc_links.py` (standard library only) checks
every Markdown link and every backticked repository path in `README.md`,
`docs/*.md` and `lean/PsiQ2/ARCHITECTURE.md`. A path is checked when its first
component is a directory of the repository (at the root, under `lean/` or
under `lean/PsiQ2/`); mathlib paths and an external project's paths are not
checked. It runs in well under a second with no false positives, so
`check.sh` runs it. Seven references that cannot resolve are listed, with
reasons, in the script's `KNOWN` table:

- four are mathlib's own documentation files undergrad.yaml and overview.yaml, cited
  in `decisions.md` and `schema.md`;
- two are paths inside the external LeanPool repository, cited in
  `sg_extern_linear_sieve.md`;
- one is a genuine error in a frozen document: `findings-10.md` cites a
  test file named test_source_exclusion.py, which never existed. The tests are in
  `tests/test_source_rules.py`, and `docs/corrections.md` records it.

No broken link was found in a living document.

**Citations.** Every page citation in `docs/` and `lean/` was checked against
GSM 203. Besides the three Brief 66 found, three more are wrong, all in frozen
files or closed sections:

- Lemma 7.1, cited as p. 82 in `Perron.lean`, is on p. 71;
- Theorem 26.6, cited as p. 294 in `KFrameInterface.lean`, is on p. 283;
- Theorem 25.15, cited as p. 276 in §15.3 above, is on p. 270.

The full table is in `docs/corrections.md`.

**Dates.** The future dates the Briefs 38–60 recheck found are in the
route-pointer notes of `docs/sg_lower_bound_route.md`, not in the notebook
itself. Notes 4.5l–4.5p (Briefs 57–61) were headed 2026-12-23, but their
commits are dated 2026-12-22. That file is not frozen, so the five headings
were corrected in place, and the commit message says so. The notebook
contains no dated entries.

**Scoring coverage.** `review/independent_scoring/` has scoring files for
Briefs 4–37 (with 16b and 16e) and 61–67, plus `briefs-38-60-recheck.md`, a
single recheck covering 38–60. No brief from 38 to 60 has an individual
scoring file. Briefs 1–3 have none either. No scoring file was written.

## §25 Brief 68 WS4 — Theorem 13.2: the proof at the page, the mathlib inventory, and routes

Groundwork for the next arc, which would formalise
`theorem13_2_obligation` (Koukoulopoulos' Theorem 13.2 at `k = 1`,
`κ ∈ {0, −1}`). Nothing here is proved. The sources were read at the page
image of the author's preliminary copy of GSM 203 (book page = zero-based PDF
index − 10). Statements are given in full mathematical form, with every
formula as printed. Connecting prose is paraphrased rather than copied, to
keep quotation of the book short. The plan built on this extraction is
`docs/theorem13_2_plan.md`.

### §25.1 The setting and the statement

- **Hypotheses** (book pp. 130–131, PDF 140–141; recorded in §23.1). (13.1):
  for some `κ ∈ ℂ` and `Q ⩾ 2`, `Σ_{p⩽x} f(p) log p = κx + O_A(x/(log x)^A)`
  for `x ⩾ Q`, for each fixed `A > 0`. (13.2): `|f| ⩽ τ_k` for a fixed
  `k ∈ ℕ`. The book's examples: `f = μ` has `κ = −1`, `k = 1`, `Q = 2`;
  `f = μχ` with `χ` non-principal has `κ = 0`, `k = 1` and `Q = exp(q^ε)`,
  by Theorem 12.1.
- **Coefficients** (book p. 133, PDF 143). (13.7):
  `c_j = (1/j!) (d^j/ds^j)|_{s=1} (s−1)^κ F(s)` and
  `c̃_j = (1/j!) (d^j/ds^j)|_{s=1} (s−1)^κ F(s)/s`, the Taylor coefficients at
  `s = 1`. (13.8): `c̃_j = Σ_{a=0}^{j} (−1)^a c_{j−a}` and
  `c_j = c̃_j + c̃_{j−1}`, with `c̃_{−1} = 0`. (13.9):
  `c_0 = c̃_0 = Π_p (1 + f(p)/p + f(p²)/p² + ⋯)(1 − 1/p)^κ`. The book proves
  `c_j, c̃_j ≪_{j,k} (log Q)^{j+2k}` in Lemma 13.5(a).
- **Theorem 13.2** (book p. 134, PDF 144). Fix `ε > 0` and `J ∈ ℕ`. Then
  for `x ⩾ e^{(log Q)^{1+ε}}`:
  (13.10) `Σ_{n⩽x} f(n) = ∫_2^x Σ_{j=0}^{J−1} c_j (log y)^{κ−j−1}/Γ(κ−j) dy
  + O(x (log Q)^{2k+J−1}/(log x)^{J+1−Re κ})`;
  (13.11) `= x Σ_{j=0}^{J−1} c̃_j (log x)^{κ−j−1}/Γ(κ−j)` + the same error.
  The implied constants depend on at most `k`, `J`, `ε` and the implied
  constant in (13.1) for `A` large enough in terms of `k`, `J` and `ε`.
- **Remark 13.3** (book p. 134). When `κ ∈ ℤ_{⩽0}` all the main terms
  vanish, because `1/Γ` is zero at `0, −1, −2, …`. Hence (13.12):
  `Σ_{n⩽x} f(n) ≪_{A,ε} x/(log x)^A` for `x ⩾ e^{(log Q)^{1+ε}}`.

At `k = 1` the error is `x (log Q)^{J+1}/(log x)^{J+1−κ}`, the form the
registered `theorem13_2_obligation` carries (§23.1).

### §25.2 Lemma 13.1 (Hankel's formula), book p. 132, proof p. 133

For `x > 1`, `α > 0` and `Re κ > 1`:
`(1/2πi) ∫_{(α)} x^s/s^κ ds = (log x)^{κ−1}/Γ(κ)`. If also `α > 1`:
`(1/2πi) ∫_{(α)} x^s/(s(s−1)^κ) ds = (1/Γ(κ)) ∫_1^x (log y)^{κ−1} dy`.

*Proof as printed.*
- The Mellin transform of `y ↦ 1_{y>1} (log y)^{κ−1}` is `s^{−κ}Γ(κ)`, since
  `∫_1^∞ (log x)^{κ−1} x^{−s−1} dx = s^{−κ}Γ(κ)` for `Re s > 0`.
- `1/s^κ` is absolutely integrable on every vertical line `Re s = α ≠ 0`.
- Mellin inversion (Theorem B.4) then gives the first formula.
- Integrating over `y ∈ [0, x]`, with `α + 1` in place of `α`, gives the
  second.

### §25.3 Lemma 13.5, book p. 136; proof pp. 138–140

Let `f` and `c_j` be as in Theorem 13.2, and let `F` be the Dirichlet series
of `f`. All implied constants may depend on `k` and on those in (13.1).

- **(a)** `F(s)(s−1)^κ` has a `C^∞`-extension to the half-plane `Re s ⩾ 1`.
- **(b)** `c_j ≪_j (log Q)^{j+2k}` for `j = 0, 1, 2, …`.
- **(c)** For `m ∈ ℤ_{⩾0}` and `ε > 0`:
  `F^{(m)}(s) ≪_{m,ε} |t|^ε + (log Q)^{m+3k}` for `σ ⩾ 1`, `|t| ⩾ 1/log Q`.
- **(d)** For `m, J ∈ ℤ_{⩾0}` and `|s−1| ⩽ 2/log Q` with `σ ⩾ 1`:
  `(−1)^m F^{(m)}(s) = Σ_{0⩽j<J} c_j Γ(κ−j+m)/Γ(κ−j) (s−1)^{j−m−κ}
  + O_{m,J}((log Q)^{J+2k} |s−1|^{J−m−Re κ})`.

*Proof, step by step.*
- **(a)** `ζ(s)(s−1)` is analytic and non-zero near `Re s ⩾ 1`, so it
  suffices to extend `Fζ^{−κ}`. Write `Fζ^{−κ} = GH`, where
  `G(s) = Π_p (1 − 1/p^s)^{κ−f(p)}` and `H(s) = Π_p (1 + f(p)/p^s + ⋯)/(1 − 1/p^s)^{−f(p)}`.
  - `H`'s factors are `1 + O(1/p^{2σ})`, by Taylor's theorem and (13.2), so
    `H` is analytic for `σ > 1/2` with bounded derivatives on `σ ⩾ 1`.
  - For `G`, (13.20):
    `(log G)^{(m)}(s) = Σ_{p, a⩾1} (−a log p)^m (f(p) − κ)/(a p^{as})`.
    This converges uniformly on compacta of `Re s ⩾ 1`, by (13.1) and
    partial summation, as in the proof of Theorem 4.5.
- **(b), (c)** Both follow from (13.21):
  `G^{(m)}(s) ≪_m max{|t|^ε, log Q}^{m+2k}` for `σ ⩾ 1`.
  - Part (c) uses `(ζ^κ)^{(m)} ≪_m (log Q)^{m+k}` when
    `1/log Q ⩽ |t| ⩽ 1`, and `(ζ^κ)^{(m)} ≪_m |t|^ε` when `|t| ⩾ 1` (from
    Exercise 8.4(c)).
  - (13.21) reduces, through `G = e^L` and Faà di Bruno, to (13.22):
    `|L(s)| ⩽ 2k log log N + O_ε(1)` and `L^{(m)}(s) ≪_{m,ε} (log N)^m`, for
    `m ⩾ 1`, `σ ⩾ 1`, `|t| ⩾ 1` and `N = exp(max{|t|^ε, log Q})`.
  - (13.22) is proved by adapting the proof of "Theorem 11.2". Fix
    `A > max{m, ε^{−1}}`, and use partial summation with (13.1) for the
    primes `p > N`. For `p ⩽ N` use the trivial bound
    `|f(p) − κ| ⩽ 2k`. The prime powers `a ⩾ 2` contribute `O_m(1)`.
  - **Citation note.** The numbered result on book p. 113 that this argument
    adapts, a partial-summation bound for `L^{(j)}(s, χ)`, is printed as
    **Lemma 11.2**. No result there is numbered Theorem 11.2.
- **(d)** Taylor's theorem gives (13.23):
  `F̃(s) := F(s)(s−1)^κ = Σ_{0⩽j<J} c_j (s−1)^j + E(s)`, with
  `E(s) = ∫_1^s F̃^{(J)}(z)(s−z)^{J−1}/(J−1)! dz`.
  - Dividing by `(s−1)^κ` and differentiating `m` times reduces (d) to
    (13.24): `E^{(ℓ)}(s)(s−1)^{−κ−m+ℓ} ≪_m |s−1|^{−Re κ−m+J}(log Q)^{J+2k}`.
  - (13.24) follows by induction on `ℓ`, using the bound
    `F̃^{(n)} ≪_n (log Q)^{n+2k}` from (13.21).

### §25.4 The proof of Theorem 13.2, book pp. 137–138

Implied constants may depend on `k`, `J`, `ε`, and an integer `m` chosen in
terms of them. Since (13.1) and (13.2) force `|κ| ⩽ k`, the dependence on `κ`
is absorbed into `k`.

1. **Weighted sum and smoothed Perron.** Work with `f(n)(log n)^m`. Set
   (13.15) `T = (log x)^{2k+J+1}` and
   `w(s) = T[(1 + 1/T)^{s+1} − 1]/(s+1)`. Then (7.3) gives (13.16):
   `Σ_{n⩽x} f(n)(log n)^m = ((−1)^m/2πi) ∫_{Re s = 1+1/log x} F^{(m)}(s)w(s)x^s/s ds + R`,
   with `|R| ⩽ Σ_{x<n⩽x+x/T} |f(n)|(log n)^m`.
2. **The remainder** (13.17). Since `|f| ⩽ τ_k` and `T` is a power of
   `log x`, Theorem 7.4 gives `|R| ≪ x(log x)^{m+k−1}/T ⩽ x(log x)^{m−k−1−J}`.
3. **Split the line.** Write the integral as `I_1 + I_2 + I_3`, with
   `|Im s| ⩽ 1/log Q`, then `1/log Q < |Im s| ⩽ T²`, then the rest.
4. **`I_3`** (13.18). Use `|F^{(m)}(s)| ⩽ Σ|f(n)|(log n)^m/n^{1+1/log x}
   ≪ (log x)^{m+k}`, by `|f| ⩽ τ_k`, Theorem 7.4 and partial summation, and
   `|w(s)| ≪ T/|t|`. Hence `I_3 ≪ x(log x)^{m+k}/T = x(log x)^{m−J−k−1}`.
5. **`I_2`** (13.19). For `1/log Q ⩽ |t| ⩽ T²` and `m` large,
   `w(s) ≪ T`. Lemma 13.5(c), with `log x ⩾ (log Q)^{1+ε}`, gives
   `F^{(m)}(s) ≪ |t|^{1/2} + (log Q)^{m+3k} ≪ (log x)^{m−J−k−1}/T³`. Hence
   `I_2 ≪ x(log x)^{m−J−k}`.
6. **`I_1`.** On the segment `L = [1+1/log x − i/log Q, 1+1/log x + i/log Q]`:
   - Lemma 13.5(d) expands `F^{(m)}`; on `L`, `w(s) = 1 + O(1/T)` and
     `(s−1)^{j−m−κ} ≪ (log x)^{m+Re κ−j}`.
   - Hence
     `I_1 = Σ_{j<J} Γ(κ−j+m)/Γ(κ−j) · (c_j/2πi) ∫_L x^s/(s(s−1)^{m+κ−j}) ds + O(E)`,
     with `E = x(log x)^{m+Re κ−J}(log Q)^{J+2k−1}`.
   - For `m ⩾ J + 2 + k`, the rest of the line `Re s = 1+1/log x`,
     `|t| ⩾ 1/log Q`, contributes `≪ x(log Q)^{m+Re κ−j−1}`.
   - So Lemma 13.1 evaluates each integral as
     `∫_2^x (log y)^{m+κ−j−1}/Γ(m+κ−j) dy + O(x(log Q)^{m+Re κ−j−1})`.
   - Therefore `I_1 = ∫_2^x P(log y)(log y)^m dy + O(E)`, with
     `P(w) = Σ_{j<J} c_j w^{κ−j−1}/Γ(κ−j)`.
7. **Assembly.** Combining with (13.16)–(13.19),
   `Σ_{n⩽x} f(n)(log n)^m = ∫_2^x P(log y)(log y)^m dy + O(E)`. Partial
   summation removes the weight `(log n)^m` and gives (13.10). Expanding
   `∫_2^x (log y)^{β−1}/Γ(β) dy` by repeated integration by parts, as in
   Example 1.6, gives (13.11).

**At `κ ∈ {0, −1}`.** `P ≡ 0`, because every `1/Γ(κ−j)` vanishes. Step 6
then gives `I_1 = O(E)` with no main term. Even so, the proof as printed
still runs through Lemma 13.5(a)–(d), Lemma 13.1 and the `C^∞`-extension
of `F(s)(s−1)^κ`. At `κ = −1`, `(s−1)^κ F(s) = F(s)/(s−1)`, and
`ζ^{−κ} = ζ`. At `κ = 0` no power of `ζ` enters. So at these `κ` no
non-integer power is needed.

### §25.5 The results the proof cites

- **(7.3)**, book p. 72 (PDF 82). Smoothed Perron, for `α > 1`:
  `Σ_{n⩽x} f(n) = (1/2πi) ∫_{(α)} F(s)(x^s/s)·[(1+1/T)^{s+1}−1]/((s+1)/T) ds
  + O(Σ_{x<n⩽x+x/T} |f(n)|)`.
  It comes from the trapezoid weight `δ_T` and Mellin inversion
  (Theorem B.4, with `α_1 = 1`, `α_2 = ∞`). The integral converges
  absolutely.
- **Theorem 7.4**, book p. 76 (PDF 86). Fix `k ∈ ℤ_{⩾2}` and `ε > 0`. There
  is a polynomial `P_k` of degree `k − 1` and leading coefficient
  `1/(k−1)!` with `Σ_{n⩽x} τ_k(n) = xP_k(log x) + O_{k,ε}(x^{k/(k+2)+ε})`
  for `x ⩾ 1`. At `k = 1`, `τ_1 = 1` and the count is elementary.
- **Exercise 8.4**, book pp. 92–93 (PDF 102–103). With `c_1` the constant of
  Theorem 8.3 and `δ_t = c_1/log(|t|+2)`:
  - (a) `(ζ′/ζ)(s) ≪ log²|t|` for `σ ⩾ 1 − 0.5δ_t`, `|t| ⩾ 3`;
  - (b) the same bound improved to `log|t|`;
  - (c) `|log ζ(s)| ⩽ log log|t| + O(1)` for `σ ⩾ 1 − 0.5δ_t`, `|t| ⩾ 3`;
  - (d) `Σ_{n⩽x} μ(n) ≪ x e^{−c_2√log x}` for some `c_2 > 0`.

  The hints use Lemma 8.5 and Theorem 7.2. It is an exercise: the book gives
  hints, not a proof.
- **Theorem 8.3**, book p. 86 (PDF 96). There is `c > 0` with `ζ(s) ≠ 0` for
  `σ ⩾ 1 − c/log(|t|+2)`. This is the classical zero-free region.
- **Lemma 8.5**, book p. 89 (PDF 99), a variation of Borel–Carathéodory.
  Let `f(z) = Σ_{n⩾0} c_n z^n` be analytic on `|z| ⩽ R`, with `f(0) = 0` and
  `Re f ⩽ M` on `|z| = R`. Then `|c_n| ⩽ 8M/R^n` for `n ⩾ 1`, and
  `|f^{(k)}(z)| ⩽ 8k!M/(ε^{k+1}R^k)` for `|z| ⩽ (1−ε)R`.
- **Lemma 11.2**, book p. 113 (PDF 123), cited as "Theorem 11.2". For
  `χ` non-principal mod `q`, `j ⩾ 0` and `1/2 ⩽ σ ⩽ 2`:
  `|L^{(j)}(s, χ)| ≪_j Q^{max{0,1−σ}}(log Q)^{j+1}`, with `Q = √q(|t|+2)`.
  The proof is partial summation with Pólya–Vinogradov; Lemma 13.5 adapts the
  splitting at `N`, not the character input.
- **Theorem 4.5**, book p. 47 (PDF 57). A Dirichlet series converging at
  `s_0` converges uniformly on compact subsets of `σ > σ_0` and is
  holomorphic there; the proof is partial summation, (4.11).
- **Example 1.6**, book p. 11 (PDF 21). The asymptotic expansion of
  `li(x) = ∫_2^x dy/log y` by repeated integration by parts.
- **Theorem B.4**, book p. 340 (PDF 350). Mellin inversion. Let `g` be
  piecewise continuously differentiable, with `x ↦ |g(x)|x^{σ−1}` in
  `L¹(ℝ_{>0})` for `σ ∈ (α_1, α_2)`. Then `G(s) = ∫_0^∞ g(x)x^{s−1}dx` is
  holomorphic in that strip, and
  `(g(x⁺)+g(x⁻))/2 = (1/2πi) lim_{T→∞} ∫_{Re s = α, |Im s| ⩽ T} G(s)x^{−s} ds`.
  The proof is Fourier inversion (Theorem B.2), where the chain stops:
  mathlib has Fourier inversion and Mellin inversion.

**What the proof uses, in sum.** Three groups of tools:
- complex analysis on vertical lines: Mellin inversion, smoothed Perron, and
  Hankel's formula for the main terms;
- the analytic continuation of `(s−1)ζ(s)` and its non-vanishing near
  `Re s ⩾ 1`, quantitatively through Exercise 8.4(c), that is, the
  zero-free region (Theorem 8.3) and Borel–Carathéodory (Lemma 8.5);
- the divisor-sum asymptotic (Theorem 7.4), with Dirichlet-series
  convergence (Theorem 4.5) and partial summation.

At `k = 1` the divisor bound is trivial and `τ_1 = 1`.

### §25.6 The mathlib inventory (pinned `fc4f59e5`)

Each name was checked with `#check` in an uncommitted scratch file. Names are
given as printed.

| need | in mathlib | names |
|---|---|---|
| `ζ`, its meromorphic continuation, the pole at 1 and the residue | yes | `riemannZeta`, `differentiableAt_riemannZeta` (for `s ≠ 1`), `riemannZeta_residue_one`, `isBigO_riemannZeta_sub_one_div` |
| `ζ(s) ≠ 0` for `Re s ⩾ 1` | yes | `riemannZeta_ne_zero_of_one_le_re`, `riemannZeta_ne_zero_of_one_lt_re`; for `L(s, χ)`: `DirichletCharacter.LFunction_ne_zero_of_one_le_re` |
| analyticity of `(s−1)ζ(s)` near `Re s ⩾ 1` | in pieces | `differentiableAt_riemannZeta` and `riemannZeta_residue_one`; no packaged entire function `(s−1)ζ(s)` was found |
| a quantitative zero-free region (Theorem 8.3) | **absent** | none found |
| bounds for `ζ`, `ζ′/ζ` or `log ζ` near `Re s = 1` for large `|t|` (Exercise 8.4) | **absent** | only the local behaviour at `s = 1`: `DirichletCharacter.LFunctionTrivChar_isBigO_near_one_horizontal`, `DirichletCharacter.LFunction_isBigO_horizontal` |
| Dirichlet series: convergence, derivatives, products | yes | `LSeries`, `LSeriesSummable`, `LSeries_deriv`, `LSeries_iteratedDeriv`, `LSeries_analyticOnNhd`, `LSeries_convolution`, `ArithmeticFunction.LSeries_mul`, `ArithmeticFunction.LSeries_zeta_eq_riemannZeta`, `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`, `LSeries_eq_mul_integral` |
| Euler products | yes, for `ζ` and `L(s, χ)` | `riemannZeta_eulerProduct_tprod`, `riemannZeta_eulerProduct_exp_log`, `DirichletCharacter.LSeries_eulerProduct_exp_log` |
| complex powers `(s−1)^κ F(s)` | not needed | at `κ ∈ {0, −1}` these are `F(s)` and `F(s)/(s−1)`; `Complex.cpow_intCast` if wanted |
| `Γ`, `1/Γ` and its zeros | yes | `Complex.Gamma`, `Complex.Gamma_eq_zero_iff` (with mathlib's convention `Γ(−m) = 0`), `Complex.differentiable_one_div_Gamma`, `Complex.Gamma_ne_zero_of_re_pos` |
| Perron's formula | **absent** | the project has the truncated form, `perron_lemma` (`Analytic/Perron.lean`, Brief 61, constant 2) |
| Mellin inversion and vertical-line integrals | yes, in part | `mellin`, `mellinInv`, `mellinInv_mellin_eq`; rectangles: `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` |
| Hankel's formula (Lemma 13.1) | **absent** | derivable from `mellinInv_mellin_eq` and the `Γ` integral |
| Borel–Carathéodory (Lemma 8.5) | partly | `Complex.borelCaratheodory` bounds `‖f z‖`; the coefficient and derivative bounds of Lemma 8.5 are not there |
| Abel summation | yes | `sum_mul_eq_sub_integral_mul` (used in Brief 67) |
| Möbius and von Mangoldt identities | yes | `ArithmeticFunction.vonMangoldt_sum`, `ArithmeticFunction.vonMangoldt_mul_zeta`, `ArithmeticFunction.moebius_mul_coe_zeta`, `ArithmeticFunction.log_mul_moebius_eq_vonMangoldt` |
| the Prime Number Theorem | yes, without error term | `Chebyshev.tendsto_psi_div_atTop`, `ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop`, via Wiener–Ikehara (`WienerIkehara.tendsto_sum_div`) |
| PNT with an error term, or `Σ μ(n) ≪ x/(log x)^A` | **absent** | none found |

**What the project already has.** `perron_lemma` with
`perronMean_one_sub_half` and the deformation lemmas (Brief 61). Abel
summation in use (Brief 67's `π → θ` step). Character orthogonality and
reduction (`CoprimeReduction.lean`). The divisor-arithmetic bounds of Brief
54. Brief 67's machinery for `f = 1_{(n,n₀)=1}μχ` (multiplicativity, prime
values). The `Λ`-convolution identities of Briefs 63–64.

### §25.7 Shorter routes for `k = 1`, `κ ∈ {0, −1}`

Only opened sources are cited.

- **Exercise 14.8**, book p. 155 (PDF 165), starred. Let `f` be multiplicative
  with `|f| ⩽ τ_k`, and suppose `|Σ_{p⩽x} f(p) log p| ⩽ Mx/(log x)^A` for
  `x ⩾ 2`, for some `M, A > 0`. Then there is `M′ = M′(k, A, M)` with
  (14.31) `|Σ_{n⩽x} f(n)| ⩽ M′x/(log x)^{A−k+1}` for `x ⩾ 2`.
  - The hint: reduce to `f = τ_f`; prove
    `Σ_{n⩽x} f(n) log n = Σ_{ab⩽x, a⩽x^ε} Λ_f(a)f(b) + O_{ε,k,A,M}(x/(log x)^{A−k})`;
    then induct on the dyadic interval `(2^{J−1}, 2^J]` containing `x`.
  - Here `τ_f` is defined at (14.3), book p. 144:
    `τ_f(p^m) = binom(f(p)+m−1, m)`.
  - The identity `f log = Λ_f ∗ f` is (14.1), book p. 143.
  - This is an **elementary** route to the `κ = 0` case: no contour
    integration and no `ζ`.
  - It covers `κ = 0` only: its hypothesis is that the prime sum is small.
  - Its hypothesis is for every `x ⩾ 2`, whereas (13.1) starts at `x ⩾ Q`.
    For `2 ⩽ x < Q` the trivial bound `|Σ_{p⩽x} f(p) log p| ⩽ θ(x) ≪ x`
    supplies it with `M ≍ (log Q)^A` plus the (13.1) constant.
  - It also depends on how `M′` depends on `M`, which the exercise does not
    state. The plan (`docs/theorem13_2_plan.md`) treats both as risks to
    settle first.
- **Exercise 14.9**, book p. 155: for `f` satisfying (13.1) with a fixed
  `A > 1` and (13.2), write `f = τ_κ ∗ g` and apply Exercise 14.8 to `g`.
  - At `κ = −1`, `τ_{−1} = μ`. This route needs `Σ_{n⩽x} μ(n)` with a
    log-power saving: the Prime Number Theorem with an error term.
  - The book's proof of that is Exercise 8.4(d), through the zero-free region
    (Theorem 8.3).
  - mathlib has neither.
- **Exercise 3.15** (Landau), book p. 43: the Prime Number Theorem is
  elementarily equivalent to `Σ_{n⩽x} μ(n) = o(x)`. This gives no saving, so
  it is not enough.
- **Exercise 13.6**, book p. 141: the Selberg–Delange contour route
  (Tenenbaum II.5) to Theorem 13.2 for `τ_κ`. It is a different contour
  argument, not a shorter one.

No opened source gives an elementary route to the `κ = −1` case with
log-power savings. That case reduces, by Exercise 14.9, to the Möbius form of
the Prime Number Theorem with error term `x/(log x)^A`.

## §26 Brief 69 — Theorem 13.2, part 1: `Λ_f`, `τ_f`, Exercise 14.8 and the case `κ = 0`

Lean module: `lean/PsiQ2/SophieGermain/LowerBound/MeanValueElementary.lean`.
The sources were read at the page image of the author's preliminary copy of
GSM 203 (book page = zero-based PDF index − 10). Formulas are given as
printed. The connecting prose is paraphrased, with short quotations only.

### §26.1 Book §14.1, pages 143–145 (PDF 153–155)

- **(14.1)**, book p. 143. For `f` with Dirichlet series `F`, the identity
  `F′ = (F′/F)·F` gives `f log = Λ_f ∗ f`, where `Λ_f` is the arithmetic
  function of the Dirichlet series `−F′/F`. It generalises von Mangoldt's
  function (the case `f = 1`). The book notes that `Λ_f(p) = f(p) log p`.
- **Support**, book p. 144. Like `Λ`, the function `Λ_f` is supported on
  prime powers (the book cites Exercise 4.7).
- **Example 14.1**, book p. 144.
  - (a) If `f = τ_κ`, then `F = ζ^κ` and `Λ_f = κΛ`.
  - (b) If `f = μ²κ^ω`, then `Λ_f(p^m) = (−1)^{m−1}κ^m log p`, which grows
    exponentially in `m` when `|κ| > 1`.
- **(14.2)**, book p. 144:
  `Σ_{n⩽x} f(n) log n = Σ_{a⩽x} Λ_f(a) Σ_{b⩽x/a} f(b)`.
- **(14.3)**, book p. 144. `τ_f` is the multiplicative function whose formal
  Dirichlet series is `Π_p (1 − 1/p^s)^{−f(p)}`, that is,
  `τ_f(p^m) = binom(f(p) + m − 1, m)` for all prime powers `p^m`.
  - Its Dirichlet inverse is `τ_{−f}`.
  - `Λ_{τ_f}(p^m) = f(p) log p` for all prime powers `p^m`.
- **The decomposition**, book p. 144. Write `f = τ_f ∗ r_f`; then `r_f` is
  supported on square-full integers.
- **(14.4)**, book pp. 144–145. `r_f` often satisfies
  `Σ_{n⩽x} |r_f(n)| ≪ x^{1−δ}` for `x ⩾ 1`, for some fixed `δ > 0`.
  - If `|f| ⩽ τ_k`, then `|r_f| = |f ∗ τ_{−f}| ⩽ τ_{2k}`, and (14.4) holds
    for every `δ < 1/2`.
  - The book cites Exercises 2.9(f) and 1.6(b) for this.
- **(14.5)–(14.6)**, book p. 145: the hyperbola method that combines (14.4)
  with the partial sums of `τ_f`. Brief 69 uses only the identity
  `Σ_{n⩽x} f(n) = Σ_{r⩽x} r_f(r) Σ_{b⩽x/r} τ_f(b)` from it.

**What Brief 69 formalises, and how.**

| book | Lean | route |
|---|---|---|
| (14.1), for every `f` with `f(1) = 1` | `lamF`, `sum_divisors_lamF`, `lamF_mul` | `Λ_f` is defined by the recursion that (14.1) gives at `n`, `Λ_f(n) = f(n) log n − Σ_{d∣n, d<n} Λ_f(d) f(n/d)` (well-founded recursion on `n`), so (14.1) holds by definition. `eq_lamF_of_sum` proves uniqueness. |
| support on prime powers | `lamF_eq_zero_of_not_isPrimePow` | (14.1) is checked multiplicatively (`sum_divisors_of_prime_pow`), then uniqueness applies |
| `Λ_f(p) = f(p) log p` | `lamF_prime` | |
| (14.3) | `tauF`, `tauF_prime_pow`; the coefficient is `gbin`, equal to mathlib's `Ring.multichoose` (`gbin_eq_multichoose`) | |
| inverse `τ_{−f}` | `tauF_mul_tauF_neg` | Vandermonde for `Ring.multichoose` |
| `Λ_{τ_f}(p^m) = f(p) log p` | `lamF_tauF_eq`, `lamTau_prime_pow` | |
| `|Λ_{τ_f}| ⩽ kΛ` | `norm_lamTau_le` | |
| `|τ_f| ⩽ τ_k` | `norm_tauF_le` | for every `k`, not only `k ∈ {1, 2}` |
| `τ_k` | `tauK`, `tauK_succ` (`τ_{k+1} = τ_k ∗ 1`), `tauK_one_apply`, `tauK_two_apply` (`τ_2` = number of divisors) | |
| `f = τ_f ∗ r_f`, `r_f(p) = 0` | `remF`, `tauF_mul_remF`, `remF_prime` | |
| `|r_f(p^m)| ⩽ τ_{2k}(p^m)` | `norm_remF_prime_pow_le` | |
| (14.4) | `remWeight_sum_le`, `rem_sum_le`, `rem_sum_div_le` | below |
| (14.2) | `sum_mul_log_eq`, `sum_mul_log_split` | |

**The bound (14.4).** Brief 69 proves the weighted form
`Σ_{n⩽N} |r_f(n)| n^{−3/4} ⩽ W` (`remWeight_sum_le`). `W` depends only on
`k` and holds uniformly over every multiplicative `f` with `|f| ⩽ τ_k`.

- The proof uses mathlib's finite Euler product over smooth numbers
  (`EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum`),
  `r_f(p) = 0`, and `τ_{2k}(p^m) ⩽ (m + 1)^{2k}`.
- It does not use the book's Exercises 2.9(f) and 1.6(b).
- **Consequences:**
  - (14.4) with `δ = 1/4`: `Σ_{n⩽N} |r_f(n)| ⩽ W N^{3/4}` (`rem_sum_le`).
    The book allows any `δ < 1/2`, so this exponent is within its range.
  - The tail bound `Σ_{R<n⩽N} |r_f(n)|/n ⩽ W R^{−1/4}` (`rem_sum_div_le`).

**Differences from the expected shapes.** The brief asked for `k ∈ {1, 2}`;
every WS1 statement holds for all `k`, at no extra cost. Λ_f is defined for
every `f` with `f(1) = 1`, not prime power by prime power.

### §26.2 Exercise 14.8, book p. 155 (PDF 165)

**As printed** (read at the page image; quoted formulas, paraphrased prose).
Exercise 14.8 is starred. Let `f : ℕ → ℂ` be multiplicative with `|f| ⩽ τ_k`
for some `k ∈ ℕ`, and assume

    |Σ_{p⩽x} f(p) log p| ⩽ Mx/(log x)^A      (x ⩾ 2)

for some `M, A > 0`. The exercise asks to show that there is `M′ = M′(k, A, M)`
with

    (14.31)   |Σ_{n⩽x} f(n)| ⩽ M′x/(log x)^{A−k+1}      (x ⩾ 2).

The printed hint has three steps:

1. Reduce to the case `f = τ_f`.
2. Prove that
   `Σ_{n⩽x} f(n) log n = Σ_{ab⩽x, a⩽x^ε} Λ_f(a)f(b) + O_{ε,k,A,M}(x/(log x)^{A−k})`
   for all `x ⩾ 2` and each fixed `ε ∈ (0, 1)`.
3. Induct on the dyadic interval `(2^{j−1}, 2^j]` containing `x`.

The exercise does not say how `M′` depends on `M`.

**What Brief 69 proves** (`exercise14_8_linear_of_le`, and
`exercise14_8_linear` for `k ∈ {1, 2}`): (14.31) with `M′ = c₁M + c₂`, where
`c₁` and `c₂` depend only on `k` and `A`, for every natural `x ⩾ 2`.

| route step | Lean |
|---|---|
| the prime sum gives the partial sums of `Λ_{τ_f}`: the prime powers `p^m`, `m ⩾ 2`, add at most `k(ψ − θ)(t) ⩽ 2k√t log t` | `lamTau_partial_sum_le` |
| the log weight `S(N) log N = Σ_{n⩽N} F(n) log n + Σ_{1⩽m<N} S(m)(log(m+1) − log m)` (discrete form of the integral) | `psum_mul_log_eq`, `sum_mul_sub_eq` |
| (14.2) split at `Y = ⌊N^ε⌋` | `sum_split_swap` |
| range `a ⩽ Y`, by the inductive hypothesis at `N/a` | `first_sum_le` |
| range `a > Y`: the only place `M` enters, and it enters linearly | `norm_sum_Ioc_le`, `second_sum_le` |
| the log-weight term | `integral_term_le`, `sum_inv_log_rpow_le` |
| the step, for `N` above an explicit set of conditions | `step_bound`, `GoodScale`, `eventually_goodScale` |
| strong induction; below the threshold the trivial bound `N(1 + log N)^{k−1}` | `tau_sum_bound` |
| back from `τ_f` to `f` through `f = τ_f ∗ r_f`, split at `r ⩽ ⌊√N⌋` | `transfer_bound`, `psum_bound_succ`, `tail_factor_le` |

**Differences from the printed exercise.**

- `A ⩾ k` is assumed, where the book allows any `A > 0`. Then `A − k + 1 ⩾ 1`.
  For `A < k − 1` the printed bound grows faster than the trivial one, so this
  costs nothing.
- The induction is strong induction on `N`, not the book's dyadic induction.
  The parameter is `ε = 1/(8(k+1)2^{A−k+1})`, a function of `k` and `A` only.
- `x` is a natural number. The hypothesis on the prime sum is used only at
  natural `x`.
- The linearity in `M` is the point the brief required. The constant is
  `B = 2·cSec(k, A)·(M + c_P) + 2 + B₀`, and `B₀` (the trivial bound below the
  threshold) does not depend on `M`.

### §26.3 The case `κ = 0`, and the obligation register (the §23.3 successor)

**What is proved** (`MeanValueElementary.lean`, section `KappaZero`).

- `theorem13_2_kappa_zero` is the body of the frozen `theorem13_2_obligation`
  with `κ` set to `0`. It is proved with no hypothesis.
- `theorem13_2_case κ` is that body at a fixed `κ`.
  `theorem13_2_case_zero : theorem13_2_case 0` is the same proof term, so the
  literal statement is the instance and not a reformulation.
- `theorem13_2_obligation_iff` shows that `theorem13_2_obligation` is exactly
  `theorem13_2_case 0 ∧ theorem13_2_case (-1)`.

The proof feeds Exercise 14.8 (`k = 1`, `A = J + 1`) the bound below `Q`:
`|Σ_{p⩽x} f(p) log p| ⩽ θ(x) ⩽ (log 4)x` (`Chebyshev.theta_le_log4_mul_x`).
That gives `M = |C(J+1)| + (log 4)(log Q)^{J+1}`. Exercise 14.8's constant is
linear in `M`, and `(log Q)^{J+1} ⩾ (log 2)^{J+1}` absorbs the term not
proportional to `(log Q)^{J+1}`. `K` depends only on `J` and `C`. The bound
holds for every `x ⩾ 2`, so the obligation's range
`x ⩾ exp((log Q)^{1+ε})` is not needed at `κ = 0`.

**Register.**

| hypothesis | status after Brief 69 | note |
|---|---|---|
| `theorem13_2_obligation` | **open**, frozen | Its case `κ = 0` is proved as a separate theorem. The case `κ = −1` (Exercise 14.9 route, spec appendix A2) is Brief 70's work. The audit still reports it open: no theorem concludes it. |
| `siegelWalfisz_obligation` | open | Unchanged. It is the only prime-distribution input behind the Bombieri–Vinogradov theorem. |
| `corollary13_4_obligation`, `smallConductorInput_obligation`, `primeInputForThm13_2` | reduced | Unchanged. |
| `wellFactorableBV_obligation`, `typeI_obligation`, Chen-chain inputs | unchanged | Not touched. |

The Bombieri–Vinogradov theorem for `Λ` is still conditional on
`theorem13_2_obligation` and `siegelWalfisz_obligation`. Everything Brief 69
proves is unconditional and elementary. It proves nothing about the
distribution of primes: the hypothesis of Exercise 14.8 is that the prime sum
is already small.

## §27 Brief 70 — Theorem 13.2, part 2: the case `κ = −1` from Siegel–Walfisz

Lean module: `lean/PsiQ2/SophieGermain/LowerBound/MoebiusPNT.lean`. The
sources were read at the page image of the author's preliminary copy of
GSM 203 (book page = zero-based PDF index − 10). Formulas are given as
printed. The connecting prose is paraphrased, with short quotations only.

### §27.1 Sources, for the record

These entries are for the record only. Brief 70 follows the reviewer's
derivation (appendix A2 of the Brief 69 spec), and it is not presented as a
citation of the book.

- **Exercise 14.9**, book p. 155 (PDF 165), starred. Let `f` be a
  multiplicative function satisfying (13.1) for some fixed `A > 1` and
  `κ ∈ ℂ`, and assume (13.2). The exercise asks to estimate the partial sums
  of `f`. The hint: write `f = τ_κ ∗ g` and use Exercise 14.8 on `g`. The
  exercise states no target bound.
- **`τ_κ`**, book p. 131 (PDF 141), under "Generalized divisor functions".
  `τ_κ` is the arithmetic function whose Dirichlet series is `ζ(s)^κ`, and
  (13.3) gives `τ_κ(p^a) = binom(κ + a − 1, a)`. At `κ = −1` this is
  `binom(a − 2, a)`, which is `1, −1, 0, 0, …` for `a = 0, 1, 2, 3, …`, so
  `τ_{−1} = μ`. In Brief 69's notation this is `tauF` of the constant `−1`
  (Brief 69's (14.3)); Brief 70 uses mathlib's `μ` directly.
- **Page 131 also says** that `f = μ` satisfies (13.1) with `κ = −1`, `k = 1`
  and `Q = 2`. That is the statement `Σ_{p⩽x} μ(p) log p = −θ(x)`, so it is
  the Prime Number Theorem with log-power error for `θ`. It is not a bound for
  `Σ μ(n)`.
- **Exercise 3.15** (Landau), book p. 43 (PDF 53), starred. It proves that
  the Prime Number Theorem is equivalent to `Σ_{n⩽x} μ(n) = o(x)`, through
  `−μ log = μ ∗ (Λ − 1) + δ` (part (a)(i)). It is the `o(x)` form and gives
  no saving.
- **Chapter 13 introduction**, book p. 130 (PDF 140). Landau's elementary
  equivalence is recalled as `Σ_{n⩽x} μ(n) = o(x)` (citing Exercise 3.15), and
  the Riemann Hypothesis as `|Σ_{n⩽x} μ(n)| ⩽ x^{1/2+o(1)}` (citing
  Exercise 8.6).

On these pages I found no statement that derives
`Σ_{n⩽x} μ(n) ≪ x/(log x)^A` from the Prime Number Theorem with an error
term. The identity of Exercise 3.15(a)(i) is the one the reviewer's induction
starts from.

### §27.2 What is proved

All in `MoebiusPNT.lean`, namespace `PsiQ2.MoebiusPNT`.

- **The Prime Number Theorem with log-power error.** `pntLogPowerError` is a
  named `Prop` (not an obligation): for every `A > 0` there is `C` with
  `|ψ(y) − y| ⩽ C y/(log y)^A` for every real `y ⩾ 2`, where `ψ` is mathlib's
  `Chebyshev.psi`. `pntLogPowerError_of_siegelWalfisz` proves it from
  `siegelWalfisz_obligation`. The proof takes `θ` at `q = 1` through Brief 67's
  `theta_bound`, uses `|liAbel N − N| ⩽ 2 + 2 log N`, and bounds
  `ψ − θ ⩽ 2√y log y` (mathlib's `Chebyshev.psi_sub_theta_le`). Arguments
  below Siegel–Walfisz's threshold are absorbed through `(log y₀)^A`.
  `theta_form_of_pnt` is the θ form used in the κ = −1 case.
- **The Möbius sum.** `moebius_sum_le_of_pnt` proves that
  `|Σ_{n⩽x} μ(n)| ⩽ B x/(log x)^A` for every natural `x ⩾ 2`, given
  `pntLogPowerError`. The proof is the reviewer's induction (Brief 69 spec,
  appendix A2):
  - `μ log = −Λ ∗ μ` (`moebius_mul_log_eq`), hence
    `Σ μ(n) log n = −Σ_a (Λ(a) − 1) M(N/a) − 1`, using `Σ_a M(N/a) = 1`;
  - the `a = 1` term moved to the left;
  - the split at `a ⩽ N^ε` with `ε = 1/(32·2^A)`, reusing Brief 69's
    `sum_split_swap`, `second_sum_le` and `integral_term_le`;
  - strong induction above an explicit threshold (`eventually_goodScaleM`),
    with the trivial bound below it.
  There is no loss of exponent.
- **The case `κ = −1`.** `theorem13_2_case_neg_one_of_pnt` proves it from
  `pntLogPowerError`. The steps:
  - Put `g = f ∗ 1` (`gF`). It is multiplicative, `|g| ⩽ τ₂`,
    `g(p) = f(p) + 1` and `μ ∗ g = f`.
  - So `Σ_{p⩽x} g(p) log p = Σ f(p) log p + θ(x)`, which is at most
    `(|C(A)| + C_θ + 2(log 4)(log Q)^A) x/(log x)^A` for every `x ⩾ 2`
    (`prime_sum_gF_le`).
  - Exercise 14.8 at `k = 2` (`exercise14_8_linear`) bounds the partial sums
    of `g` with exponent `A − 1`.
  - The split of `Σ_{n⩽N} f(n) = Σ_a μ(a) Σ_{b⩽N/a} g(b)` at
    `a ⩽ N^{1/4}` (`sum_f_hyperbola_le`) gives
    `(2^A C_g + 8·8^A B_μ + (log 256)^{A−2}) N/(log N)^{A−2}`.
  - With `A = J + 4 + 3/ε` and `(log Q)^{1+ε} ⩽ log x`, the factor
    `(log Q)^A/(log x)^{A−2}` is at most
    `(log Q)^{J+1}/(log x)^{J+2}` (`logQ_trade`). The part not proportional
    to `(log Q)^A` is absorbed by `(log Q)^{J+1} ⩾ (log 2)^{J+1}`, and
    `x` with `log x < 1` (that is, `x = 2`) by the trivial bound.
  - `K` depends only on `ε`, `J` and `C` (given the hypothesis), uniformly in
    `f` and `Q`.
- **Endpoints.**
  - `theorem13_2_obligation_of_siegelWalfisz` goes through
    `theorem13_2_obligation_iff`, `theorem13_2_case_zero` (Brief 69) and the
    κ = −1 case.
  - `corollary13_4_of_siegelWalfisz` and `bombieriVinogradov_of_siegelWalfisz`
    are compositions with Brief 67's `corollary13_4_of_theorem13_2` and
    `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz`.

### §27.3 The obligation register (the §26.3 successor)

The statuses are the machine audit's (`OBLIGATIONS_baseline.txt`).

| hypothesis | status after Brief 70 | note |
|---|---|---|
| `siegelWalfisz_obligation` | **open** | Not proved here. It is ineffective (Siegel's theorem). It is now the only named hypothesis behind the Bombieri–Vinogradov theorem for `Λ`. |
| `theorem13_2_obligation` | **reduced**, frozen | Implied by `siegelWalfisz_obligation` (`theorem13_2_obligation_of_siegelWalfisz`). Not proved. |
| `pntLogPowerError` | **reduced** | Implied by `siegelWalfisz_obligation`. A named `Prop`, not an obligation. |
| `corollary13_4_obligation`, `smallConductorInput_obligation`, `primeInputForThm13_2` | reduced, frozen | Unchanged in status. `corollary13_4_obligation` now also follows from Siegel–Walfisz alone. |
| `wellFactorableBV_obligation`, `typeI_obligation`, Chen-chain inputs | unchanged | Not touched. |

**Closure check.** The audit reports `bombieriVinogradov_of_siegelWalfisz`
with premises exactly `[siegelWalfisz_obligation]`. In its dependency closure
`theorem13_2_obligation`, `corollary13_4_obligation`,
`smallConductorInput_obligation`, `primeInputForThm13_2` and
`pntLogPowerError` appear only as statements that are proved. Nothing is
inside or unjustified. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.

The Bombieri–Vinogradov theorem for `Λ` is now conditional on Siegel–Walfisz
alone. The Möbius bound and the κ = −1 case are proved from a hypothesis
about primes; they are not unconditional. This is not the Sophie Germain
conjecture and not evidence for it. The Bombieri–Vinogradov theorem for `Λ`
is not the weighted, well-factorable input a Chen-type theorem for `2p + 1`
needs.

## §28 Brief 71 — the Chen boundary, part 1: the distribution layer from Siegel–Walfisz

Lean module: `lean/PsiQ2/SophieGermain/LowerBound/ChenDistribution.lean`.
This section is written here, not in `docs/sg_chen_bridge.md`, because this
file has carried the obligation register since §21 (the §27.3 successor is
§28.3). `docs/sg_chen_bridge.md` §2 and §7 remain the reference for how the
Chen obligations were registered (Brief 48).

Sources were read at the page image. [MS2017] is K. Matomäki and X. Shao,
*Vinogradov's three primes theorem with almost twin primes*,
arXiv:1512.03213v2 (6 Jan 2017); pages are those of that PDF. GSM 203 pages
are book pages (PDF index = book page + 10).

### §28.1 Hypothesis 6.3, the level-1/2 remark, and the observation check

**Hypothesis 6.3** ([MS2017] p. 15). Fix `ε ∈ (0, 0.1)`, non-negative weights
`(ωₙ)`, an admissible pair `L₁(n) = u₁n + v₁`, `L₂(n) = u₂n + v₂`, and real
`x ⩾ 2`. As printed:

1. Primes represented by `L₁` are well distributed in progressions:
   `Σ_{r, (r, u₂(u₂v₁−u₁v₂))=1} μ(r)²λ_r ( Σ_{x⩽n<2x, r|L₂(n), L₁(n)∈ℙ} ωₙ
   − (u₁/φ(ru₁)) Σ_{x⩽n<2x} ωₙ/log L₁(n) ) ⩽ Σ_{x⩽n<2x} ωₙ/(log x)^{10}`,
   whenever `λ` is well-factorable of level `x^{1/2−ε}`, or
   `λ = 1_{p∈[P,P′)} ∗ λ′` with `λ′` well-factorable of level `x^{1/2−ε}/P`
   and `2P ⩾ P′ ⩾ P ∈ [x^{1/10}, x^{1/3−ε}]`.
2. Almost-primes represented by `L₂` are well distributed: for `j = 1, 2`,
   `Σ_{r, (r, u₁(u₁v₂−u₂v₁))=1} μ(r)²λ_r ( Σ_{x⩽n<2x, r|L₁(n), L₂(n)∈B_j} ωₙ
   − (1/φ_{L₂}(r)) Σ_{x⩽n<2x, L₂(n)∈B_j} ωₙ ) ⩽ Σ ωₙ/(log x)^{10}`
   for `λ` well-factorable of level `x^{1/2−ε}`, with `B₁`, `B₂` as in (6.2).
3. `(ωₙ)` is not concentrated in `B_j`:
   `Σ_{x⩽n<2x, L₂(n)∈B_j} ωₙ ⩽ (1 + o(1)) (|B_j ∩ [L₂(x), L₂(2x))|/φ(u₂))
   · (1/x) Σ_{x⩽n<2x} ωₙ`.

The well-factorable definition is on the same page, just before the
hypothesis (recorded verbatim in `docs/sg_chen_bridge.md` §8.1).

**The registered instances match.** At `L₁(n) = n + 1`, `L₂(n) = 2n + 3`,
`ωₙ = 1`:
- `u₂(u₂v₁ − u₁v₂) = 2·(2 − 3) = −2`, so the coprimality is `r` odd;
- `r | L₂(n)` with `p = n + 1` is `r | 2p + 1`, with `p ∈ [x + 1, 2x + 1)`
  (`msPrimeAPCount`);
- the main term is `(1/φ(r)) Σ_{x⩽n<2x} 1/log(n + 1)` (`msRemainder`, with
  `u₁ = 1`);
- the level is `x^{1/2−ε}`, and `ε < 1/10` matches `ε ∈ (0, 0.1)`;
- `Σ ωₙ = x`, so the bound is `x/(log x)^{10}`.

One difference in form. The printed (1) and (2) bound the signed sum from
above, with no absolute value. The registered obligations bound its absolute
value. These are equivalent: `−λ` is well-factorable whenever `λ` is (negate
one factor), so the one-sided statement for all `λ` gives the two-sided one.

**The level-1/2 remark** ([MS2017] p. 35, Appendix B.1, proof of Lemma 8.1).
In the major-arc case `q | Q`, the authors bound the sum over
`r ⩽ x^{1/2−ε}` of the maximum over classes of the absolute remainder, pass to
moduli `d ⩽ x^{1/2−ε/2}`, and conclude that the claim follows from the
Bombieri–Vinogradov prime number theorem. That is a sum of absolute remainders
at level `x^{1/2−ε}`, bounded by Bombieri–Vinogradov. The proof of Lemma 8.2,
on the same page, reduces the type-II case in the same way to "type II
information used in the proof of the Bombieri–Vinogradov prime number
theorem" (citing Iwaniec–Kowalski Theorem 17.4). The paper has no general
sentence saying that Hypothesis 6.3(1) at level `1/2` follows from
Bombieri–Vinogradov; page 35 is where it uses that fact.

**The observation, checked against the definitions** (`AnalyticObligations.lean`,
`WellFactorable.lean`) before any Lean:

- `wellFactorableBV_obligation`, part (1): the sum is
  `Σ_{r⩽⌊x^{1/2−ε}⌋, r odd squarefree} λ(r) msRemainder x r`, and
  `MSWellFactorable λ R` includes `|λ(d)| ⩽ 1` for every `d ⩽ R`. So the
  coefficient is bounded by 1 on the whole range.
- Part (2): the sum runs to `⌊2x^{1/2−ε}⌋` with coefficient
  `(1_{p∈[P,P′)} ∗ λ′)(r) = Σ_{m|r} 1_{p∈[P,P′)}(m) λ′(r/m)`. Here
  `|λ′(k)| ⩽ 1` for `k ⩽ x^{1/2−ε}/P`, and `λ′(k) = 0` for larger `k ⩾ 1` by
  the support lemma (`wellFactorable_support`, applicable since
  `x^{1/2−ε}/P ⩾ x^{1/6} ⩾ 1`). So the coefficient is at most the number of
  divisors of `r`, that is `τ(r)`.
- `typeI_obligation`, `typeII_obligation`: `msBilinearRemSum` is
  `Σ_{m⩽M, n⩽N, mn odd squarefree} α(m)β(n) msRemainder x (mn)` with
  `|α|, |β| ⩽ 1` and `MN ⩽ x^{1/2−ε}`. Grouping by `d = mn` gives coefficients
  bounded by `τ(d)` on odd squarefree `d ⩽ x^{1/2−ε}` (terms with `m = 0` or
  `n = 0` vanish, since `0` is not odd).
- All three weight the same `msRemainder x r`. No level exceeds
  `2x^{1/2−ε}`, and no coefficient is unbounded.

The observation is correct for all three obligations, and WS2 proceeds for
each.

### §28.2 Groundwork for the positive count (WS4; extraction and planning only)

No Lean was written toward this. The plan built from it is
`docs/chen_positivity_plan.md`.

**1. The linear sieve, at the page.**

- [MS2017] Lemma A.1 (p. 30) is the linear sieve with a well-factorable
  error term, attributed to Iwaniec [12], with the statement taken from
  [3, Theorems 12.19 and 12.20] (Friedlander–Iwaniec, *Opera de Cribro*).
  Its hypotheses:
  - `2 ⩽ z ⩽ D^{1/2}` and `s = log D/log z`;
  - `ε` small, and `L(ε) = e^{1/ε³}` coefficient systems;
  - the dimension-one condition: the product of `(1 − g(p)/p)^{−1}` over
    `z₁ ⩽ p < z₂` is at most `K log z₂/log z₁`.

  Its conclusion: `S(A, z) ⩽ XV(z)(F(s) + O_K(ε)) + Σ_{l<L(ε)} Σ_{d|P(z)}
  λ_l^+(d) r(A, d)`, and the matching lower bound with `f(s) − O_K(ε)` and
  `λ_l^−`, where each `λ_l^±` is well-factorable of level `D`. The sieve
  functions are the continuous solutions of:
  - `sF(s) = 2e^γ` for `1 ⩽ s ⩽ 3`;
  - `sf(s) = 0` for `1 ⩽ s ⩽ 2`;
  - `(sF(s))′ = f(s − 1)` for `s > 3`;
  - `(sf(s))′ = F(s − 1)` for `s > 2`.

  The setting (p. 29): `|A_d| = g(d)X/d + r(A, d)` for squarefree `d`, with
  `g` multiplicative, and `V(z) = Π_{p|P(z)}(1 − g(p)/p)`.
- GSM 203 sets up sieve theory through three axioms:
  - Axiom 1 (p. 185): `A_d = ν(d)X/d + r_d` for `d | P`, with
    `ν(p) < p`;
  - Axiom 2 (p. 187): the Iwaniec condition with dimension `κ`;
  - Axiom 3 (p. 188): `Σ_{d⩽D, d|P} τ_m(d)|r_d| ⩽ X/(log X)^A`. `D` is the
    level of distribution; ch. 19 uses `m = 1`.

  Further results:
  - Theorem 18.11 (p. 190), the Fundamental Lemma: under Axioms 1–2,
    `S(A, P) = (1 + O(u^{−u/2}))X Π(1 − ν(p)/p) + O(Σ_{d⩽y^u, d|P} |r_d|)`.
    Part (b), with Axiom 3 and `D ⩾ y^{u_κ}`, gives
    `X/100 · Π ⩽ S(A, P) ⩽ 5X · Π`.
  - Theorem 19.1 (p. 195) is the weight-level form: `|λ^±| ⩽ 1`, support
    in `d | P`, `d ⩽ D`.
  - Buchstab's identity is (19.1) on p. 192.
  - The beta sieve (pp. 200–202): Iwaniec's inequalities
    `f(u) + o(1) ⩽ S(A, P)/Π(1 − ν(p)/p) ⩽ F(u) + o(1)` under Axioms 1–3,
    with `u = log D/log y`, and the delay-differential system
    `u^κF = A` (`u ⩽ β + 1`), `u^κf = B` (`u ⩽ β`), with the derivative
    equations above. At `κ = 1`, `A = 2e^γ`, `B = 0`, `β = 2` (p. 202).
    The book states this without proof and points to Friedlander–Iwaniec
    ch. 11.

  So Koukoulopoulos gives the classical linear sieve in remainder-sum form
  (Axiom 3, `m = 1`), but only as a cited statement. The fundamental lemma
  is proved in full.
- Not opened, and not cited here as read: Friedlander–Iwaniec ch. 11–12,
  Halberstam–Richert ch. 8 and 11, and Halberstam 1975. The classical
  Jurkat–Richert theorem is therefore recorded only in the GSM 203 form
  above.
- Closed forms derived from the system (derivations, not printed text):
  - `F(s) = 2e^γ/s` for `s ⩽ 3`;
  - `f(s) = 2e^γ log(s − 1)/s` for `2 ⩽ s ⩽ 4`;
  - `F(s) = (2e^γ/s)(1 + ∫_2^{s−1} log(t − 1)/t dt)` for `3 ⩽ s ⩽ 5`;
  - `f(s) = (2e^γ/s)(log(s − 1) + ∫_3^{s−1} (dt/t) ∫_2^{t−1} log(u − 1)/u du)`
    for `4 ⩽ s ⩽ 6`.
- With classical level-1/2 input, the remainder-sum form is enough. In the
  project's instance the remainder sums are exactly the ones WS2 bounds:
  `msRemainder` against `τ`-bounded weights at level `2x^{1/2−ε}`.

**2. The Chen assembly, at the page ([MS2017] §A.2–A.5, pp. 30–33).** The
weighted sum is `S = S₁ − ½S₂ − ½T₁ − T₂` (p. 31).

| term | sieve, `z`, level | `s` | distribution input | constant it contributes |
|---|---|---|---|---|
| `S₁ = S(A, x^{1/10})` | lower bound, `z = x^{1/10}`, `D = x^{1/2−ε}` | `5 − 10ε` | Hypothesis 6.3(1), part 1 (`wellFactorableBV_obligation`, first conjunct) | `XV₁(x^{1/10}) f(5 − 10ε)` |
| `S₂ = Σ_{x^{1/10}⩽p<x^{1/3−ε}} S(A_p, x^{1/10})` | upper bound, `z = x^{1/10}`, level `x^{1/2−ε}/p` | `5 − 10ε − 10 log p/log x` | Hypothesis 6.3(1), part 2 (the convolution form) | `Σ_p (g₁(p)/p) XV₁ F(s_p)`, which becomes `∫_{1/10}^{1/3−ε} F(5 − 10ε − 10t) dt/t` |
| `T₁`, `T₂` (switched) | upper bound on `S(B^{(j)}, x^{1/6})`, `z = x^{1/6}`, `D = x^{1/2−ε}` | `3 − 6ε` | Hypothesis 6.3(2) (`almostPrimeDistribution_obligation`) for the remainder; Hypothesis 6.3(3) with (6.3) for `X_j` | `X_j V₂(x^{1/6}) F(3 − 6ε)`, with `X_j ⩽ (δ(B_j) + o(1))(u₂/φ(u₂))/log x · Σω` |

The normalisations: `X = (u₁/φ(u₁)) Σ ω_n/log L₁(n)`, and
`V(x^{1/6}) = (3/5 + o(1))V(x^{1/10})` with `V(x^{1/10}) ≫ 𝔖(L)/log x`
(p. 33). The densities (6.3) (p. 16) are double integrals of
`1/(α₁α₂(1 − α₁ − α₂))`:
- `δ(B₁)`: `α₁` over `[1/10, 1/3 − ε]` and `α₂` over `[1/3 − ε, (1 − α₁)/2]`;
- `δ(B₂)`: `α₁` over `[1/3 − ε, 1/3]` and `α₂` over `[α₁, (1 − α₁)/2]`.

The paper calls (6.3) straightforward; it is not part of Hypothesis 6.3. The
sifting level `x^{1/6}` of the switched sums is the `z` of the sieve; their
level of distribution is still `x^{1/2−ε}` (p. 33). This sharpens the
wording of `docs/sg_chen_bridge.md` O3.

**The numerical margin.** As `ε → 0`, the quantity to be shown positive (p. 33) is
`f(5) − ½∫_{1/10}^{1/3} F(5 − 10t) dt/t − ½·(3/5)·F(3)·δ(B₁)|_{ε=0}`,
since `δ(B₂) → 0`. The paper refers to Halberstam–Richert ch. 11 for its
positivity (not opened). Floating-point values (mpmath at 30 digits; not a
rigorous computation, not checked by Lean):

| quantity | value |
|---|---|
| `2e^γ` | 3.562144836 |
| `f(5)` | 0.9982417245 |
| `∫_{1/10}^{1/3} F(5 − 10t) dt/t` | 1.523876243 |
| `F(3) = 2e^γ/3` | 1.187381612 |
| `δ(B₁)` at `ε = 0` | 0.490995201 |
| margin | **0.0614040013** (about `0.0172·2e^γ`) |

The margin is positive with level-1/2 input alone: every input is at level
`x^{1/2−ε}`. It is small, about 6% of `f(5)`, so a machine-checked version
needs rigorous enclosures of the three integrals to roughly two significant
digits each. The `O_K(ε)` and `o(1)` losses vanish only in the limit, so the
formal statement must fix one `ε` with the margin still positive.

**3. Inventory** (mathlib at the pinned version, names checked with `#check`
in an uncommitted scratch file).
- Euler–Mascheroni: `Real.eulerMascheroniConstant`, with
  `Real.one_half_lt_eulerMascheroniConstant` and
  `Real.eulerMascheroniConstant_lt_two_thirds`. Present.
- Mertens' third theorem `Π_{p⩽z}(1 − 1/p) ∼ e^{−γ}/log z`: **absent** from
  mathlib. The project has Mertens-type upper bounds only:
  `sum_primesLE_reciprocal_le_log_log_add` and
  `sum_primesLE_log_div_le_log_add_log4` (`BrunMertensRefined.lean`), with
  no `e^{−γ}`. The Chen margin needs the exact constant only through ratios
  (`V(x^{1/6})/V(x^{1/10}) → 3/5` and `F`, `f` against `V`), so
  `V(z) = c/log z · (1 + o(1))` with any `c` suffices, plus the `2e^γ` that
  the sieve functions carry. That pairing (`2e^γ` against `e^{−γ}`) is what
  Mertens' constant supplies, so both are needed unless the sieve is
  normalised differently.
- `V(z)` asymptotics for `ω(p) = 1` on odd `p` (`g₁(p) = p/(p − 1)` in the
  instance): absent.
- The fundamental lemma: absent from mathlib. GSM 203 proves it in full
  (Theorem 19.1, pp. 195–199) by Brun-type truncation. The project's Brun
  machinery (`BrunSieve.lean`, `BrunTruncation.lean`, `BrunEndpoint.lean`,
  ending in `sgSurvivorCount_ge_quarter_eulerProduct`) is a pure Brun sieve
  of the same family and is the natural base.
- Selberg's upper sieve: `Mathlib/NumberTheory/SelbergSieve.lean` provides
  the `BoundingSieve` and `SelbergSieve` structures and
  `BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius` (an upper
  Möbius function bounds the sifted sum by main sum plus error sum), with
  the `Λ²` construction. The Selberg main-term asymptotic is not there.
- Buchstab's identity: absent from mathlib.
- Rigorous numerics: mathlib has decimal bounds for constants
  (`Real.exp_one_lt_d9`, `Real.log_two_gt_d9`, the Euler–Mascheroni bounds
  above) and monotonicity of interval integrals
  (`intervalIntegral.integral_mono_on`). There is no interval-arithmetic or
  verified-quadrature tactic. Enclosures of `∫ log(t − 1)/t` would have to
  be built by hand from monotone Riemann sums (the integrands are monotone
  on the relevant ranges), or by series bounds.

**4. The two remaining distribution obligations.**
- `nonConcentration_obligation` **is elementary at this instance, and looks
  provable without any analytic input.** It compares
  `msBTotal x B = #{n ∈ [x, 2x) : 2n + 3 ∈ B}` with
  `msBValueCount x B = #{m ∈ [2x + 3, 4x + 3) : m ∈ B}`. Every element of
  `B₁` or `B₂` is a product of three primes each at least `x^{1/10}`, hence
  odd once `x^{1/10} > 2`. The map `n ↦ 2n + 3` is a bijection from
  `[x, 2x)` onto the odd numbers of `[2x + 3, 4x + 3)`. So the two counts are
  equal for `x > 2^{10}`, and the obligation holds with `c` arbitrary.
  This is a finding about the registered statement. [MS2017]'s Hypothesis
  6.3(3) (p. 15) is about the concentration of general weights `ω_n`, and at
  `ω ≡ 1` and `u₂ = 2` it degenerates to this identity. The
  prime-number-theorem-scale content that `sg_chen_bridge.md` O3 and the
  frozen docstring attribute to it is the density asymptotic (6.3)
  (p. 16), which is not part of the registered obligation. (6.3) is still
  needed by the assembly, inside `chenL3MissingSpan`. It follows from the
  Prime Number Theorem with an error term (available from Siegel–Walfisz,
  `pntLogPowerError_of_siegelWalfisz`) by partial summation over `p₁, p₂`.
  This check is on paper only; proving it is the first step of the plan.
- `almostPrimeDistribution_obligation` is not stronger than the literature
  supports. Its weights are 1-bounded on odd squarefree `r ⩽ x^{1/2−ε}`, so
  it reduces to the absolute remainder sum of the switched count.
  - For odd `r`, `r | n + 1 ⟺ 2n + 3 ≡ 1 (mod r)`, so the switched count is
    the number of `b ∈ B_j` in `[2x + 3, 4x + 3)` with `b ≡ 1 (mod r)`.
  - The main term is `1/φ(2r) = 1/φ(r)` times the total. The `b` sharing a
    prime factor `p ⩾ x^{1/10}` with `r` cost `O(x^{9/10}(log x)²)` in
    total.
  - What it needs is Bombieri–Vinogradov at level `1/2` for the
    products `p₁p₂p₃` in the ranges `B_j` in the single class `1 (mod r)`. This is a
    bilinear Bombieri–Vinogradov theorem for `α ∗ β` with one factor a prime
    in a long range.
  - In the project's terms, the route is Koukoulopoulos' ch. 26 frame
    already built: the large-sieve type-II bound (Theorem 26.6, Brief 62)
    for 1-bounded `α, β` with both supports at least a power of `x`, plus
    Siegel–Walfisz at small conductors for the prime factor. This is the
    same split as Briefs 61–65, with `Λ` replaced by the `B_j` indicator.
  - The technical obstacle is that `B_j`'s upper bound
    `p₂ ⩽ (L₂(2x)/p₁)^{1/2}` couples the variables, so they must be
    separated first, by dyadic decomposition with a smooth or Perron-type
    cut-off. [MS2017] does this through its own type-II lemmas (§10.2,
    p. 29; Lemma 8.2, reduced to Iwaniec–Kowalski Theorem 17.4 on p. 35).
  - It is multi-brief, but uses only machinery the project has.

### §28.3 What is proved, and the obligation register (the §27.3 successor)

All declarations are in `lean/PsiQ2/SophieGermain/LowerBound/ChenDistribution.lean`,
namespace `PsiQ2.ChenDistribution`, conditional on `siegelWalfisz_obligation`,
which is not proved and is ineffective.

- `chenRemainder_sum_le_of_siegelWalfisz` (WS1): for every `A, ε > 0`,
  eventually `Σ_{r ⩽ 2x^{1/2−ε}, r odd} |msRemainder x r| ⩽ x/(log x)^A`.
- `divisorWeighted_remainder_le_of_siegelWalfisz` (WS2): the same with any
  coefficients `|c_r| ⩽ τ(r)` on any subset of those moduli.
- `wellFactorableBV_of_siegelWalfisz`, `typeI_of_siegelWalfisz`,
  `typeII_of_siegelWalfisz` (WS2): the three frozen obligations, each as
  stated.
- `chenDistributionInputs_of_siegelWalfisz` and
  `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap` (WS3):
  the Chen chain re-anchored, with exactly the four hypotheses
  `siegelWalfisz_obligation`, `almostPrimeDistribution_obligation`,
  `nonConcentration_obligation` and `chenL3MissingSpan`.

The statuses are the machine audit's (`OBLIGATIONS_baseline.txt`).

| hypothesis | status after Brief 71 | note |
|---|---|---|
| `siegelWalfisz_obligation` | **open** | Not proved; ineffective. It now also supplies three of the Chen chain's distribution obligations. |
| `wellFactorableBV_obligation` | **reduced**, frozen | Implied by `siegelWalfisz_obligation` (`wellFactorableBV_of_siegelWalfisz`). Before Brief 71 the audit already read "reduced" only through the `ChenDistributionInputs.wfBV` projection; it is now reduced in substance. |
| `typeI_obligation` | **reduced**, frozen | Implied by `siegelWalfisz_obligation` (`typeI_of_siegelWalfisz`). The audit moved it from open to reduced. |
| `typeII_obligation` | **reduced**, frozen | Implied by `siegelWalfisz_obligation` (`typeII_of_siegelWalfisz`); as for `wellFactorableBV`, reduced in substance now, not only through a projection. |
| `almostPrimeDistribution_obligation` | reduced\* (open in substance), frozen | Not touched. [MS2017] Hypothesis 6.3(2); a bilinear Bombieri–Vinogradov for `p₁p₂p₃ ∈ B_j` (§28.2 item 4). |
| `nonConcentration_obligation` | reduced\* (open in substance), frozen | Not touched. §28.2 item 4 records, from a check on paper, that at this instance its two counts are equal; not yet proved. |
| `chenL3MissingSpan` | **open** | The linear sieve with its constants; the whole positivity lives here. |

\* Concluded only by the projections out of the bundle `ChenDistributionInputs`.

**Closure check.** The audit reports
`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap` with
premises exactly `[almostPrimeDistribution_obligation, chenL3MissingSpan,
nonConcentration_obligation, siegelWalfisz_obligation]`. In its closure
`wellFactorableBV_obligation`, `typeII_obligation`, `theorem13_2_obligation`,
`corollary13_4_obligation`, `smallConductorInput_obligation`,
`primeInputForThm13_2` and `pntLogPowerError` appear only as statements that
are proved; nothing is unjustified. Axioms: `propext`, `Classical.choice`,
`Quot.sound`.

No positive Chen-weighted count is proved. Chen's theorem is known; nothing
here is new, and nothing here is evidence about Sophie Germain primes. The
derivation of the three obligations is a standard use of Bombieri–Vinogradov,
written out, not a citation.

## §29 Brief 72 — the first positive count: the fundamental lemma, and Ω(2p + 1) ≤ 7 conditional on Siegel–Walfisz

The aim is the first lower bound in the project for primes `p`, rather than
for sieve survivors. It is conditional on `siegelWalfisz_obligation`, which is
not proved and is ineffective. The result is of a known type (GSM 203
Corollary 18.13 states it for `p + 2`), far weaker than Chen's theorem, and
it says nothing about Sophie Germain primes.

### §29.1 Extraction at the page (GSM 203; book page = zero-based PDF index − 10)

The mathematical statements below are recorded exactly; the prose around
them is paraphrased.

**1. The axioms (pp. 185–188).** The setting: a sequence `A = (a_n)` of
non-negative reals with finite total mass, a set of primes `P`, and
`S(A, P) = Σ_{(n,P)=1} a_n`, with `A_d = Σ_{d|n} a_n` ((18.2)).
- *Axiom 1* (p. 185): there are a multiplicative function `ν`, a parameter
  `X` and remainders `(r_d)_{d|P}` with `A_d = (ν(d)/d)·X + r_d` for all
  `d | P`, and `ν(p) < p` for all `p ∈ P`. The density is
  `δ(d) = ν(d)/d ∈ [0, 1]` ((18.5)).
- *Axiom 2* (p. 187, the Iwaniec condition): there are constants `κ ⩾ 0`
  and `C > 0` with
  `Π_{p∈P∩(y₁,y₂]} (1 − ν(p)/p)^{−1} ⩽ (1 + C/log y₁)·(log y₂/log y₁)^κ`
  uniformly for `3/2 ⩽ y₁ ⩽ y₂ ⩽ max P`. `κ` is the sifting dimension.
  The table on p. 187 lists Example 18.4 (the primes `p` with `p + 2`
  sifted) as `ν(p) = 1_{p>2}·p/(p − 1)`, `κ = 1`.
- *Axiom 2′* (p. 188): `Σ_{p∈P∩[1,w]} ν(p) log p/p = κ log w + O(1)` and
  `ν(p) ⩽ min{(1 − ε)p, k}`. It implies Axiom 2 with `C = C(ε, k, κ)`.
- *Axiom 3* (p. 188): there are `A > 0`, `m ∈ ℕ` and `D ⩾ 1` with
  `Σ_{d⩽D, d|P} τ_m(d)|r_d| ⩽ X/(log X)^A`. `D` is the level of
  distribution; ch. 19 uses `m = 1`.

**2. Theorem 18.11 (p. 190).** Assume Axioms 1 and 2 for some `κ, C > 0`.
Put `y = max P` and `u_κ = 1 + 2/(e^{0.53/κ} − 1)`; the book notes
`1 < u_κ < 1 + 3.8κ`.
- (a) Uniformly for `u ⩾ 1`,
  `S(A, P) = (1 + O_{κ,C}(u^{−u/2}))·X·Π_{p∈P}(1 − ν(p)/p) + O(Σ_{d⩽y^u, d|P} |r_d|)`.
- (b) Assume Axiom 3 with `m = 1`, `A = κ + 1` and `D ⩾ y^{u_κ}`. If
  `log X ≫ log y` and `D, X` are large in terms of `κ, C`, then
  `(X/100)·Π(1 − ν(p)/p) ⩽ S(A, P) ⩽ 5X·Π(1 − ν(p)/p)`.

The proof of 18.11 from 19.1 is on p. 196. With `λ^±` from 19.1, `S(A, P)` is
at most `X Σ λ^+(d)ν(d)/d + R^+` ((19.9)) and at least
`X Σ λ^−(d)ν(d)/d + R^−` ((19.10)), where `R^± = Σ λ^±(d) r_d`. So
`|R^±| ⩽ Σ_{d|P, d⩽D} |r_d|`.

**3. Corollary 18.13 (pp. 190–191)** states `π₂(x) ≪ x/(log x)²` and
`#{p ⩽ x : Ω(p + 2) ⩽ 7} ≫ x/(log x)²`. The proof:
- It takes `A = {p + 2 : p ⩽ x}` and `P = {p ⩽ x^{1/7.8}}`.
- It applies 18.11(b) with `X = li(x)` and `ν(d) = 1_{(d,2)=1}·d/φ(d)`,
  at level `D ≍ √x/(log x)^{100}`, assuming Bombieri–Vinogradov.
- Mertens' third estimate gives `S(A, P) ≍ x/(log x)²`.
- An integer up to `x + 2` has at most seven prime factors above
  `x^{1/7.8}`.

The constant `u₁` enters only through the condition `D ⩾ y^{u₁}`: here
`log D/log y → 7.8/2 = 3.9 > u₁ ≈ 3.8615`. Remark 18.14 says Chen improved 7
to 2, and points to Friedlander–Iwaniec §25.6 and Halberstam–Richert ch. 11.

**4. Theorem 19.1 (p. 195) and its proof (pp. 196–199).**
- *Statement.* Let `κ > 0`, `C ⩾ 1`, `y ⩾ 1`, `P ⊆ {p ⩽ y}` and `D = y^u`
  with `u ⩾ u_κ`. If `D` is large in terms of `κ` and `C`, there are
  `λ^±` with:
  - (a) `λ^±(1) = 1`, `|λ^±| ⩽ 1`, and `supp λ^± ⊂ {d | P : d ⩽ D}`;
  - (b) `(1 ∗ λ^−)(n) ⩽ 1_{(n,P)=1} ⩽ (1 ∗ λ^+)(n)` for all `n`;
  - (c) for every multiplicative `ν` with `0 ⩽ ν(p) < p` on `P` that
    satisfies Axiom 2 with `κ, C`: `(11/10³)·V ⩽ Σ λ^−ν/d ⩽ Σ λ^+ν/d ⩽ 4.9·V`
    with `V = Π_{p∈P}(1 − ν(p)/p)`, and `Σ λν/d = (1 + O(u^{−u/2}))·V`.
- *Buchstab's identity* (19.1), p. 192:
  `S(A, P) = Σ_n a_n − Σ_{p₁∈P} Σ_{P^−(m)⩾p₁} a_{p₁m}`, where `P^−(n)` is the
  least prime factor of `n` in `P` (and 1 if there is none). Iterating it
  and discarding terms (p. 193) gives `S ⩽ Σ_{d∈D^+} μ(d)A_d` ((19.2)) and
  `S ⩾ Σ_{d∈D^−} μ(d)A_d` ((19.4)). Here `D^±` consists of
  `d = p₁⋯p_r` with `p₁ > ⋯ > p_r` in `P`, and `(p₁,…,p_j) ∈ Π_j` for every
  odd `j` (`D^+`, (19.3)) or every even `j` (`D^−`, (19.5)).
- *The cut-offs* (p. 195): `Π_j` is the set of decreasing tuples with
  `p_j ⩽ y_j` ((19.7)). The parameters `y_{2j−1} = y_{2j}` are `y` for
  `j ⩽ J`, `y^{α^{j−J}}` for `J < j ⩽ K`, and `w` after that ((19.8)).
- *Parameters* (p. 197): `w = ε log y/2`. For `u_κ ⩽ u ⩽ u*`, `J = 0` and
  `α = e^{−0.53001/κ}`; for `u > u*`, `α = e^{−5/u}` and `J = ⌈3u/10⌉`.
  `λ^±(d) = 1_{d∈D^±}μ(d)`.
- *Support (a)* (p. 197): write `d = p₁⋯p_s d₀`, where the `p_i > w` and
  `d₀` is a product of primes `⩽ w`. The Prime Number Theorem gives
  `d₀ ⩽ Π_{p⩽w} p ⩽ y^ε`, and then (19.11):
  `log d/log y ⩽ ε + 2J + 1 + 2Σ_{j⩾J+1} α^{j−J} ⩽ ε + 2J + 1 + 2/(α^{−1} − 1)`.
  For `J = 0` this is at most `u` once `ε` is small, by the definition of
  `u_κ`. The same holds for `D^+`.
- *Property (b)* (p. 197): it follows from the indicator form of Buchstab
  (19.12), or by applying (19.2) and (19.4) to `a_k = 1_{k=n}`.
- *The main term (c)* (pp. 197–199):
  - Put `V(z) = Π_{p∈P, p<z}(1 − ν(p)/p)` and `β = −κ log α`. From Axiom 2,
    (19.13) gives `V(y_{2j−h})/V(y) ⩽ (1 + C/log w)·α^{−κ(j−J)} ⩽ exp((j − J)β + ε)`,
    once `w ⩾ e^{C/ε}`.
  - With `ν(p)/p ⩽ −log(1 − ν(p)/p)`, (19.14) gives
    `Σ_{p∈P∩(y_{2j−h},y]} ν(p)/p ⩽ (j − J)β + ε`.
  - Each `d ∉ D^−` factors uniquely at its first bad even position. So
    `V(y) − Σ λ^−ν/d = Σ_{j>J} V_{2j}` ((19.17); (19.16) for `D^+`), where
    `V_m` sums `ν(p₁)⋯ν(p_m)/(p₁⋯p_m)·V(p_m)` over decreasing chains with
    `p_m > y_m` and the parity conditions.
  - Dropping the conditions and symmetrising gives
    `V_m ⩽ V(y_m)·(Σ_{p∈P∩(y_m,y]} ν(p)/p)^m/m!`, hence
    `Σ_{j>J} V_{2j−h} ⩽ V(y) Σ_{ℓ⩾1} e^{βℓ+ε}(βℓ + ε)^{2J+2ℓ−h}/(2J + 2ℓ − h)!`
    ((19.18)).
  - At `J = 0`, `βℓ + ε ⩽ 0.53002ℓ`. The book bounds the resulting series
    by `1 − 11/10³` for `h = 0` and by `3.9` for `h = 1`, a fact it reports
    as checked numerically. The `u > u*` case gives `u^{−u/2}`.
- *Lemmas cited:* Buchstab's identity (proved on the spot), the Prime
  Number Theorem (only to bound `Π_{p⩽w} p ⩽ y^ε`; Chebyshev's
  `θ(w) ⩽ w log 4` suffices), `n! ⩾ (n/e)^n` (only for `u > u*`), and
  `ν(p)/p ⩽ −log(1 − ν(p)/p)`.

**The `2p + 1` instance against the axioms.** The setting:
- `A = {2p + 1 : x < p ⩽ 2x, p prime}` (so `a_n = 1` at those values);
- `P` = the odd primes below `z`;
- `X = Σ_{x⩽n<2x} 1/log(n + 1)` (`msLogWeightSum x`);
- `ν(d)/d = 1/φ(d)` for odd squarefree `d`, so `ν(q) = q/(q − 1)` for odd
  primes `q`, with 2 not sifted (every `2p + 1` is odd).

Then `A_d = msPrimeAPCount x d` (`p ∈ [x + 1, 2x + 1)` with `d | 2p + 1`),
and `r_d = A_d − X/φ(d)` is exactly `msRemainder x d`. Every `d | P` is odd,
and `d ⩽ D ⩽ 2x^{1/2−ε}` lies in the range of
`chenRemainder_sum_le_of_siegelWalfisz`. The dimension is `κ = 1`, as in the
book's Example 18.4, which has the same `ν`. **The instance needs no
different `X`, no different `ν`, and no remainder beyond Brief 71's.**

**What this brief formalises, and how it differs from the book.**
- Theorem 19.1 is formalised at `κ = 1`, in the regime `J = 0`, and for the
  lower-bound sieve `λ^−` only: support, the sieve inequality, and the lower
  bound on `Σ λ^−ν/d`. The upper-bound sieve and the `u^{−u/2}` asymptotic
  are not formalised; neither is needed for the count.
- The book's `α = e^{−0.53001}` serves every `u ⩾ u₁ ≈ 3.8615`. The count
  only needs `u ⩾ 3.89`, so the formalisation takes `α = 59/100`. Then
  `1 + 2/(α^{−1} − 1) = 159/41 ≈ 3.878`, and the series in (19.18) is a
  series of rationals:
  `Σ_ℓ (100/59)^ℓ (0.528ℓ)^{2ℓ}/(2ℓ)! ≈ 0.9346`.
  So the constant in (c) is `3/50` rather than `11/10³`. This is a choice of
  parameter inside the book's argument, made because the formal statement
  needs only `u ⩾ 3.89` and the margin makes the numerical step provable.
  It is not a different argument.
- The count takes `z = x^{5/39}` (the book's `x^{1/7.8}`) and
  `D = x^{1/2−1/1000}`, so `log D/log z = 3.8922`.

### §29.2 What is proved, and the obligation register (the §28.3 successor)

Four new files under `lean/PsiQ2/SophieGermain/LowerBound/`:

- `NonConcentration.lean` (WS1), namespace `PsiQ2.NonConcentration`:
  - `nonConcentration_obligation_holds : nonConcentration_obligation`, proved
    outright. At the registered instance the two counts the obligation
    compares are equal, through the bijection `n ↦ 2n + 3` onto the odd
    numbers (§29.1, `docs/corrections.md`). This is a statement about the
    registration, not a Chen-type advance.
  - `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_switched`:
    the Chen chain with three hypotheses, `siegelWalfisz_obligation`,
    `almostPrimeDistribution_obligation` and `chenL3MissingSpan`.
- `MertensTwoSided.lean` (WS2), namespace `PsiQ2.MertensTwoSided`:
  - `sum_prime_reciprocal_Ioc_le`: for `2 ⩽ Y ⩽ N`,
    `Σ_{Y<p⩽N} 1/p ⩽ log log N − log log Y + 6/log Y`;
  - `prod_inv_one_sub_le`: for `3/2 ⩽ y₁ ⩽ y₂` and any set `S` of odd primes
    in `(y₁, y₂]`, `∏_{p∈S} (1 − 1/(p − 1))^{−1} ⩽ (1 + C₀/log y₁)(log y₂/log y₁)`
    with `C₀ = dimConst = 22e^{32}`: the dimension condition (Axiom 2 at
    `κ = 1`) for the density `1/(p − 1)`;
  - `prod_one_sub_ge`: `c₀/log N ⩽ ∏_{2<p⩽N} (1 − 1/(p − 1))` with
    `c₀ = vConst = exp(−(6/log 2 + 2 − log log 2))`.
  Both constants are explicit and crude; `e^γ` is never needed, because the
  count needs only a lower bound for `V`.
- `FundamentalLemma.lean` (WS3), namespace `PsiQ2.FundamentalLemma`:
  `fundamental_lemma_lower`, unconditional. For a set of primes `P ⊆ [2, y]`,
  a density `0 ⩽ g < 1` with the dimension condition (constant `C`,
  `C/log w ⩽ 10^{−4}`, `2 ⩽ w ⩽ y`), any finite family `n : I → ℕ` and any
  `X ⩾ 0`, if `#{i : d | n_i} = X ∏_{q|d} g(q) + R_d` for every `d` in the
  support `Dset P y w`, then
  `#{i : (n_i, ∏P) = 1} ⩾ X ∏_{q∈P}(1 − g(q))/5 − Σ_{d∈Dset} |R_d|`.
  The support satisfies `log d ⩽ (799/201) log y + (log 4) w` (`Dset_log_le`).
- `ChenPositiveCount.lean` (WS4), namespace `PsiQ2.ChenPositiveCount`:
  - `chenType_positiveCount_of_siegelWalfisz`: `∃ c > 0`, eventually
    `c x/(log x)² ⩽ #{x < p ⩽ 2x : p prime, (2p + 1, primorial ⌊x^{50/399}⌋) = 1}`,
    with `c = c₀/20`;
  - `exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz`: for every
    `P₀` there is a prime `p > P₀` with `Ω(2p + 1) ⩽ 7` (`k = 7`, from
    `z^8 = x^{400/399} > 4x + 1`).
  Both assume `siegelWalfisz_obligation` only; it enters solely through
  Brief 71's `chenRemainder_sum_le_of_siegelWalfisz` at `A = 3`,
  `ε = 1/1000`. The range of `x` is not effective.

**Changes from the §29.1 plan.**
- `α = 299/500` instead of `59/100`. Then `(1 + α)/(1 − α) = 799/201 ≈ 3.975`,
  the series of (19.18) is bounded by `0.7925` (an exact 19-term partial sum
  `⩽ 0.6936` plus a geometric tail `⩽ 0.0989` from Stirling with ratio
  `409/500`), and with the factor `1 + 10^{−4}` from `C/log w` the defect is
  at most `(4/5)V`. The constant in the lower bound is therefore `1/5`, not
  `3/50`. The change was made because the series bound at `59/100` was harder
  to close by exact rational arithmetic; it is a choice of parameter inside
  the book's argument, not a different argument.
- `z = x^{50/399}` (that is `x^{1/7.98}`) instead of `x^{5/39}`. With
  `D = x^{1/2−1/1000}` the available `s = log D/log z ≈ 3.982`, against
  `799/201 ≈ 3.975` needed; the margin `δ = 499/1000 − (799/201)(50/399) ≈ 0.00086`
  absorbs the `(log 4) w` term of the support once `log x` is large.
- `w` is a fixed constant, `w = exp(10^4 C₀)`, so that `C₀/log w = 10^{−4}`.

**Weaker than the book.** Lower bound only (no `λ^+`); one fixed constant at
one `α`; the regime `J = 0`; dimension `κ = 1` only; no `u^{−u/2}` asymptotic.
None of these is needed for the count.

| hypothesis | status after Brief 72 | note |
|---|---|---|
| `siegelWalfisz_obligation` | **open** | Not proved; ineffective. The only hypothesis of the positive count and of `Ω(2p + 1) ⩽ 7`. |
| `nonConcentration_obligation` | **proved**, frozen | `nonConcentration_obligation_holds`, no premises; the instance is degenerate. |
| `almostPrimeDistribution_obligation` | reduced\* (open in substance), frozen | Not touched. |
| `chenL3MissingSpan` | **open** | Not touched; the P₂ endpoint still needs it. |
| `wellFactorableBV_obligation`, `typeI_obligation`, `typeII_obligation` | reduced, frozen | Unchanged since Brief 71. |

\* Concluded only by the projections out of the bundle `ChenDistributionInputs`.

**Closure check.** The audit reports the positive count and the `Ω ⩽ 7`
corollary with premises exactly `[siegelWalfisz_obligation]`; in their
closures `pntLogPowerError`, `primeInputForThm13_2`, `theorem13_2_obligation`,
`corollary13_4_obligation` and `smallConductorInput_obligation` appear only as
statements that are proved, and nothing is unjustified. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.

The count is the project's first lower bound for primes `p` rather than for
sieve survivors. It is of a known type (GSM 203 Corollary 18.13 states the
analogue for `p + 2`), far weaker than Chen's theorem (`Ω ⩽ 2`), and it is not
about Sophie Germain primes. Nothing here is new. The Brun survivor lower bound
remains the only unconditional lower-bound result.

## §30 Brief 73 — the Chen margin, rigorously: Chen's constant comparison at ε = 1/1000

The aim is a machine-checked positive lower bound for the explicit combination
of linear-sieve function values whose positivity makes Chen's weighted sum
positive, at the fixed `ε = 1/1000`. It is unconditional, a numerical
inequality about explicit real functions. By itself it does not make Chen's
weighted sum positive: that still needs the linear sieve and the switched-sums
distribution. The positivity of Chen's constant is classical ([MS2017] cites
Halberstam–Richert ch. 11); nothing here is new.

### §30.1 Extraction at the page ([MS2017], arXiv:1512.03213v2; pages of that PDF)

Read at the page images (pp. 16, 30–33).

- **Lemma A.1 (p. 30).** The linear sieve with well-factorable remainder, for
  `s = log D/log z`, with `F, f : [1, ∞) → ℝ_{⩾0}` the continuous solutions of
  `sF(s) = 2e^γ` (`1 ⩽ s ⩽ 3`), `sf(s) = 0` (`1 ⩽ s ⩽ 2`),
  `(sF(s))′ = f(s − 1)` (`s > 3`), `(sf(s))′ = F(s − 1)` (`s > 2`).
- **The weighted sum (p. 31).** With `z = x^{1/10}` and `A` the sequence of
  `L₂(n)` weighted by `ω_n 1_{L₁(n) ∈ ℙ}`:
  `S = S(A, x^{1/10}) − ½ Σ_{x^{1/10} ⩽ p < x^{1/3−ε}} S(A_p, x^{1/10}) − ½ Σ_{(T₁)} a_{p₁p₂p₃} − Σ_{(T₂)} a_{p₁p₂p₃} = S₁ − ½S₂ − ½T₁ − T₂`,
  where `T₁` has `x^{1/10} ⩽ p₁ < x^{1/3−ε} ⩽ p₂ ⩽ (L₂(2x)/p₁)^{1/2}`, `p₃ ⩾ x^{1/10}`,
  and `T₂` has `x^{1/3−ε} ⩽ p₁ ⩽ p₂ ⩽ (L₂(2x)/p₁)^{1/2}`, `p₃ ⩾ x^{1/10}`.
  The coefficient of `T₂` is 1.
- **`S₁` and `S₂` (pp. 31–32).** `S₁ ⩾ XV₁(x^{1/10})(f(5 − 10ε) − o(1)) − …`;
  `S₂` is bounded by Lemma A.1 at `s = 5 − 10ε − 10 log p/log x`; together
  `S₁ − ½S₂ ⩾ (V(x^{1/10})/log x)(f(5 − 10ε) − ½∫_{1/10}^{1/3−ε} F(5 − 10ε − 10t) dt/t)(1 − o(1)) Σω_n`.
- **`T₁` and `T₂` (p. 33).** Lemma A.1 with `z = x^{1/6}` and level
  `x^{1/2−ε}`, so `s = 3 − 6ε`:
  `T_j ⩽ (V(x^{1/6})/log x) F(3 − 6ε) δ(B_j)(1 + o(1)) Σω_n`.
- **The ratio (p. 33).** `V(x^{1/6}) = (3/5 + o(1)) V(x^{1/10})`.
- **The final inequality (p. 33).** The paper states it at `ε = 0` only, where
  the `δ(B₂)` integral vanishes:
  `f(5) − ½∫_{1/10}^{1/3} F(5 − 10t) dt/t − ½·(3/5) F(3) ∫_{1/10}^{1/3}∫_{1/3}^{(1−α₁)/2} dα₂dα₁/(α₁α₂(1 − α₁ − α₂)) > 0`,
  and argues that all bounds are continuous in `ε` and `δ(B₂) → 0`.
- **The densities (6.3) (p. 16).**
  `δ(B₁) = ∫_{1/10}^{1/3−ε}∫_{1/3−ε}^{(1−α₁)/2} dα₂dα₁/(α₁α₂(1 − α₁ − α₂))`,
  `δ(B₂) = ∫_{1/3−ε}^{1/3}∫_{α₁}^{(1−α₁)/2} dα₂dα₁/(α₁α₂(1 − α₁ − α₂))`.

**Confirmation.** Combining the printed bounds for `S₁ − ½S₂`, `T₁` and `T₂`
with the weights of p. 31 and the ratio 3/5 gives, at `ε > 0`,
`S ⩾ (V(x^{1/10})/log x)·[f(5 − 10ε) − ½∫ F(5 − 10ε − 10t) dt/t − (3/5)F(3 − 6ε)(½δ(B₁) + δ(B₂))]·(1 − o(1)) Σω_n`.
After division by `2e^γ` this is exactly the brief's `M(ε)`. The coefficient
on the `δ(B₂)` term is **1** (from the coefficient 1 of `T₂`); it does not
appear in print, because the printed final inequality is at `ε = 0`, where
that term is absent. At `ε = 0` the brief's `M(0)` is the printed expression
divided by `2e^γ`. No term, range or normalisation differs.

**The closed forms** (the brief's derivation from the system, not printed):
`F₀(s) = 1/s` on `[1, 3]`, `(1 + I(s))/s` on `[3, 5]` with
`I(s) = ∫_2^{s−1} log(u − 1)/u du`; `f₀(s) = log(s − 1)/s` on `[2, 4]`,
`(log(s − 1) + ∫_3^{s−1} I(t)/t dt)/s` on `[4, 6]`. They are checked against
the system in Lean (WS3).

### §30.2 What is proved, and the register (the §29.2 successor)

All declarations are in `lean/PsiQ2/SophieGermain/LowerBound/ChenMargin.lean`,
namespace `PsiQ2.ChenMargin`, and all are unconditional.

**Definitions** (WS1). `sieveI`, `sieveF0`, `sieveSmallF0`, `chenDelta1`,
`chenDelta2`, `chenMargin`, exactly as in the brief. `max s 3` (and `max s 2`,
`max s 4`) let one formula cover every range; the piecewise forms are lemmas
(`sieveF0_of_le`, `sieveF0_of_ge`, `sieveSmallF0_of_le_two`,
`sieveSmallF0_of_mem`, `sieveSmallF0_of_ge`).

**Single-integral reductions** (WS1). `chenDelta1_eq`:
`δ₁(ε) = ∫_{1/10}^{1/3−ε} log((2/3 + ε − α)/(1/3 − ε))/(α(1 − α)) dα` for
`0 ⩽ ε ⩽ 7/30`; `chenDelta2_eq`:
`δ₂(ε) = ∫_{1/3−ε}^{1/3} log((1 − 2α)/α)/(α(1 − α)) dα` for `0 ⩽ ε < 1/3`; both
from `inner_integral_eq` (FTC for `log(x/(c − x))`). The `S₂` integral is split
at `t = 1/5`; on `[1/5, 1/3 − ε]` it is `log(2.98103)/4.99` in closed form
(`chenG_integral_upper`).

**Enclosures** (WS2). Monotonicity is used factor by factor (each factor of
each integrand is monotone on its piece), so no derivative bounds are needed.
Log values are bounded by rationals `r` with `y ⩽ expPoly r` (degree-13 Taylor
polynomial), and one lower bound by `Real.exp_bound`.

| quantity | bound | subintervals |
|---|---|---|
| `f₀(4.99)` | `⩾ log(3.99)/4.99 ⩾ 0.277312` (the term `∫_3^{3.99} I(t)/t dt ⩾ 0` is dropped) | — |
| `I(2 + j/100)`, `j ⩽ 99` | the table `U_j` (right endpoints) | 99 |
| `∫_{1/10}^{1/5} F₀(4.99 − 10t) dt/t` | `⩽ 0.209762984` | 100 |
| `∫_{1/5}^{997/3000} F₀(4.99 − 10t) dt/t` | `= log(2.98103)/4.99 ⩽ 0.218891` | closed form |
| `F₀(2.994)` | `= 1/2.994` exactly | — |
| `δ₁(1/1000)` | `⩽ 0.510283157` | 60 |
| `δ₂(1/1000)` | `⩽ 4.0806·10⁻⁵` (pointwise bound) | — |

**The margin** (WS4). `chenMargin_ge : 1/100 ⩽ chenMargin (1/1000)`; the
bound reached is `M(1/1000) ⩾ 0.011846`, against the floating-point value
`0.016613`. Also `chenMargin_pos` and `chenMargin_unnormalised_pos`
(`0 < 2e^γ·M(1/1000)`; `γ` plays no role in the sign).

**Consistency** (WS3), all closed: `mul_sieveF0_of_mem` (`sF₀ = 1` on `[1, 3]`),
`mul_sieveSmallF0_of_mem` (`sf₀ = 0` on `[1, 2]`), `hasDerivAt_mul_sieveF0`
(`(sF₀)′ = f₀(s − 1)` on `(3, 5)`), `hasDerivAt_mul_sieveSmallF0`
(`(sf₀)′ = F₀(s − 1)` on `(2, 6)`, the join `s = 4` included), and continuity of
`F₀` and `f₀` on `(0, ∞)`.

**A definition error caught during the brief.** As first committed (WS1,
`10ace42`), `chenMargin` left the `S₂` integral unparenthesised, so the
integral binder absorbed the `T` term. `chenMargin_eq` exposed it, and the
definition was corrected in the WS2 commit before anything else used it.

**Register.** No obligation changes status. The audit lists the nine new
headlines, each with no premises. The Chen chain still assumes
`siegelWalfisz_obligation`, `almostPrimeDistribution_obligation` and
`chenL3MissingSpan`; this brief supplies the numerical margin that a faithful
linear-sieve registration and the assembly will need, with `0.01` available
to absorb their `O(ε)` and `o(1)` losses. By itself it does not make Chen's
weighted sum positive. The positivity of Chen's constant is classical
([MS2017] cites Halberstam–Richert ch. 11); nothing here is new.

## §31 Brief 74 — the linear sieve as one named textbook theorem, and the main and small terms of Chen's sum

Brief 74 registers the linear sieve as one obligation faithful to GSM 203
p. 202, applies it to the two terms of Chen's sum that need only level-1/2
prime input (the main term `S₁` and the small-prime correction `S₂`), and
settles by extraction the questions that decide Brief 75: the window, and the
prime 2 in the switched sums. Everything proved is **conditional on
`linearSieve_obligation` and `siegelWalfisz_obligation`**. No positive
Chen-weighted count is proved, the linear sieve is not proved, and nothing is
new.

### §31.1 Extraction at the page (WS0)

Sources opened for this brief: GSM 203 (book page = zero-based PDF index −
10), pp. 185–188 and 199–202; [MS2017] (arXiv:1512.03213v2, pages of that
PDF), pp. 13–16 and 29–33. **Not available, not opened, not cited as read:**
Friedlander–Iwaniec, *Opera de Cribro*, ch. 11 (Theorems 11.12–11.13) and
12; Halberstam–Richert, *Sieve Methods*, ch. 8 and 11. The linear sieve is
therefore recorded only in the GSM 203 form below. Mathematical statements are
recorded exactly; the surrounding prose is paraphrased.

**(a) The linear sieve as printed.**

- *Axioms 1–3* (pp. 185–188) were re-read for this brief and are as recorded
  verbatim in §29.1 item 1:
  - Axiom 1: `A_d = (ν(d)/d)·X + r_d` for `d | P`, `ν` multiplicative,
    `ν(p) < p` on `P`;
  - Axiom 2: `Π_{p∈P∩(y₁,y₂]} (1 − ν(p)/p)^{−1} ⩽ (1 + C/log y₁)(log y₂/log y₁)^κ`
    uniformly for `3/2 ⩽ y₁ ⩽ y₂ ⩽ max P`;
  - Axiom 3: `Σ_{d⩽D, d|P} τ_m(d)|r_d| ⩽ X/(log X)^A`, with "there are
    `A > 0`, `m ∈ ℕ` and `D ⩾ 1`".
- *The beta sieve* (pp. 200–202).
  - p. 200, (19.21): the beta sieve takes `Π_j` to be the decreasing
    `j`-tuples of primes of `P` with `p₁⋯p_j < D/p_j^β`.
  - p. 201: `β_κ` is defined as the infimum of the `β` for which
    `S(A, P) ≫ X Π_{p∈P}(1 − ν(p)/p)` whenever `(A, P)` satisfies Axioms 1–3
    with dimension `κ` and level `D ⩾ (max P)^β` ((19.22)). This is a
    heuristic motivation, not a theorem.
  - p. 202, the statement: Iwaniec proved that the choice (19.21), for an
    appropriate `β`, gives
    `f(u) + o(1) ⩽ S(A, P)/Π_{p∈P}(1 − ν(p)/p) ⩽ F(u) + o(1)` with
    `(D, X → ∞)`, **under Axioms 1–3, where `P ⊆ [1, y]`,
    `u = log D/log y`**, and `f`, `F` solve the system
    `u^κF(u) = A` (`u ⩽ β + 1`), `u^κf(u) = B` (`u ⩽ β`),
    `(u^κF(u))′ = κu^{κ−1}f(u − 1)` (`u > β + 1`),
    `(u^κf(u))′ = κu^{κ−1}F(u − 1)` (`u > β`). At `κ = 1`: `A = 2e^γ`,
    `B = 0`, `β = 2`. The book points to Friedlander–Iwaniec ch. 11 for
    the proof and gives none.
- *What the print says and does not say*, item by item:
  - **Hypotheses:** Axioms 1–3 (all three), `P ⊆ [1, y]`, `u = log D/log y`.
    Nothing else is stated.
  - **The normalisation:** the displayed quotient divides `S(A, P)` by
    `Π(1 − ν(p)/p)` with no factor `X`. This can only be a misprint for
    `X·Π(1 − ν(p)/p)`: the quotient must be homogeneous of degree 0 in the
    sequence, Theorem 18.11 (p. 190) and (19.22) (p. 201) both carry the
    `X`, and without it the inequality fails for `A` replaced by `2A`. The
    registration carries the `X`; the misprint is recorded in
    `docs/corrections.md` (the book is not a project document; the entry
    records the reading).
  - **Range of `u`:** none is stated, for either bound. At `κ = 1` the
    system gives `f(u) = 0` for `u ⩽ 2`, so the lower bound has content
    only for `u > 2`. [MS2017] Lemma A.1 (p. 30), from
    Friedlander–Iwaniec Theorems 12.19–12.20, assumes `2 ⩽ z ⩽ D^{1/2}`,
    that is `s ⩾ 2`, for both bounds.
  - **What tends to infinity:** `D` and `X`. With `P ⊆ [1, y]` and `u` fixed,
    `D → ∞` is `y → ∞`.
  - **Uniformity:** not stated. The `o(1)` is not said to be uniform in the
    sequence given the axiom constants, nor uniform in `u`.
  - **How `A` of Axiom 3 enters:** not stated. Read literally with an
    arbitrary `A > 0`, the statement is false: with `A` small and `D` a
    power of `X`, the remainder allowance `X/(log X)^A` is not `o(XV)`,
    since `V ≫ 1/log y`. So `A` must be large enough for the remainders to
    be `o(X·V)`; the print leaves this implicit.
  - **`P`:** any set of primes contained in `[1, y]` (primes up to `y`
    allowed); `V = Π_{p∈P}(1 − ν(p)/p)`.

**(b) The main and small terms at the instance** ([MS2017] §A.1–A.3,
pp. 29–32). The instance is `L₁(n) = n + 1`, `L₂(n) = 2n + 3`, `n ∈ [x, 2x)`,
`ω ≡ 1`, so `(u₁, v₁, u₂, v₂) = (1, 1, 2, 3)` and `u₂v₁ − u₁v₂ = −1`.
- *The sieve sequence* (p. 30): `a_m = 1` when `m = L₂(n)` with `L₁(n)`
  prime, so `m = 2p + 1` with `p = n + 1 ∈ [x + 1, 2x + 1)`, that is
  `p ∈ (x, 2x]`. `S(A, z)` sifts by the primes `p < z` (`P(z) = Π_{p<z} p`,
  p. 29).
- *`X` and `g`* (p. 31): `X = (u₁/φ(u₁)) Σ_{x⩽n<2x} ω_n/log L₁(n)
  = Σ_{x⩽n<2x} 1/log(n + 1)`, which is `msLogWeightSum x`.
  `g₁(d) = 0` if `(d, u₂(u₂v₁ − u₁v₂)) = (d, 2) > 1`, else
  `dφ(u₁)/φ(u₁d) = d/φ(d)`. So `g₁(p)/p = 1/(p − 1)` on odd primes and
  `g₁(2) = 0` (2 never divides `2p + 1`).
- *`V`* (p. 31): `V₁(z) = Π_{p<z, p|u₁, p∤u₂}(1 − 1/p) ·
  Π_{p<z, p∤u₁u₂(u₁v₂−u₂v₁)}(1 − 1/(p − 1)) = Π_{2<p<z}(1 − 1/(p − 1))`.
- *`S₁`* (p. 31): Lemma A.1 at `z = x^{1/10}`, `D = x^{1/2−ε}`,
  `s = 5 − 10ε`: `S₁ ⩾ XV₁(x^{1/10})(f(5 − 10ε) − o(1)) − O((log x)^{−9}Σω)`.
- *`S₂`* (p. 32): for dyadic blocks `P ⩽ p < P′ ⩽ 2P` in
  `[x^{1/10}, x^{1/3−ε}]`, the sequences `A_{pd}` have main term
  `(g₁(d)/d)(g₁(p)/p)X` (exact, since `(p, d) = 1` for `d | P(x^{1/10})`),
  sieved at level `x^{1/2−ε}/P`, so
  `s = 5 − 10ε − 10 log P/log x`, giving
  `S₂ ⩽ Σ_{x^{1/10}⩽p<x^{1/3−ε}} (g₁(p)/p) XV₁(x^{1/10})(F(5 − 10ε − 10 log p/log x) + o(1))`.
  The passage from `Σ_p (g₁(p)/p)F(s_p)` to `∫_{1/10}^{1/3−ε} F(5 − 10ε − 10t) dt/t`
  is not written out; it is the prime number theorem in the form
  `Σ_{x^a⩽p<x^b} 1/p → log(b/a)` with continuity of `F`.
- *Note on the range.* At `p` near `x^{1/3−ε}`, `s` falls to
  `5 − 10/3 = 1.67 < 2`, outside Lemma A.1's stated `s ⩾ 2`. The paper does
  not comment. With the GSM 203 print, which states no range, the upper
  bound at `u ∈ [1, 2)` is within the statement.
- *Confirmation.* With the common normalisation `XV₁(x^{1/10})`, `S₁`
  contributes `f(5 − 10ε)` and `S₂` contributes
  `∫_{1/10}^{1/3−ε} F(5 − 10ε − 10t) dt/t`, which enters `S` with the
  factor `½` (p. 31). Dividing by `2e^γ` these are `sieveSmallF0 (5 − 10ε)`
  and the `S₂` integral of `chenMargin`, with the same normalisation. The
  paper then converts `X` to `(1 + o(1))Σω/log x` (p. 32); the project keeps
  every bound relative to `X·V₁`, which is conservative (no asymptotic for
  `X` is used). **No stop condition.**

**(c) The window.**
- The frozen chain (`ChenDecomposition.lean`) works on `chenSiftedSupport x z
  = {2p + 1 : p ⩽ x prime}` sifted by `sieveProduct z` (all primes `< z`,
  2 included, harmlessly), with the triple constraints at `N = 2x + 1`.
- The registered distribution obligations (`msPrimeAPCount`, `msRemainder`,
  `msInB1`, `msInB2` at `L₂(2x) = 4x + 3`) and Theorem 33 use
  `p ∈ (x, 2x]`, the [MS2017] window.
- The reviewer's recommendation, which this brief adopts: Brief 75 builds a
  **dyadic Chen chain** on `{2p + 1 : p ∈ (x, 2x]}` and leaves the `p ⩽ x`
  chain and `chenL3MissingSpan` as they are. Checked:
  - `chenWeight2_pos_isAlmostPrime` (`ChenWeight.lean`) is stated for one
    `m` with `m ⩽ N`, `m ≠ 0`, all prime factors `⩾ z` and squarefree in
    `[z, y)`. It does not mention any support, so it applies verbatim.
  - `two_mul_chenWeightedSum_eq` is per-element algebra over the support
    (`chenWeight2_cast`, then three fiberwise switches,
    `sum_smallCount_eq_smallPrimeCorrection`,
    `sum_triplesSmall_eq_correction`, `sum_triplesLarge_eq_correction`),
    none of which uses the shape of `sgChenValues`. It carries over to any
    finite support; Brief 75 restates it with the dyadic support. The
    exception bound `chenExceptions_card_le_sum_div` counts values `⩽ 2x + 1`
    with `q² | m`; on the dyadic support the values are `⩽ 4x + 1`, and the
    same proof gives `(4x + 1)/q²` per `q`.
  - Numerology: `m = 2p + 1 ⩽ 4x + 1 ⩽ N := 4x + 3`. With `z = x^{1/10}`
    and `y = x^{1/3−ε}`, `zy³ = x^{1/10 + 1 − 3ε} = x^{1.097}` at
    `ε = 1/1000`, so `N < zy³` for large `x`. The triple bound
    `p₁p₂² ⩽ N = 4x + 3` matches `msInB1`, `msInB2` (`p₂²p₁ ⩽ 4x + 3`).
  - This brief's `S₁` and `S₂` are defined on the dyadic window, consistent
    with Brief 72's `primesIn` and `count_eq`.

**(d) The prime 2 in the switched sums** ([MS2017] §A.4, pp. 32–33;
Hypothesis 6.3, p. 15; `φ_L`, p. 13). A finding for Brief 75.
- `φ_L(q) = φ(|l₁|q)/φ(|l₁|)` (p. 13), so `φ_{L₂}(r) = φ(2r)`; at `r = 2`
  it is `φ(4) = 2`.
- `g₂(d) = 0` if `(d, u₁(u₂v₁ − u₁v₂)) > 1`, else `dφ(u₂)/φ(u₂d)` (p. 32).
  Here `u₁(u₂v₁ − u₁v₂) = −1`, so no `d` is excluded, and
  `g₂(d) = d/φ(2d)·φ(2)`: `g₂(d)/d = 1/φ(d)` for odd `d` and
  `g₂(2)/2 = 1/2`. **The prime 2 is sifted in the switched sequence**, at
  density `1/2`.
- `V₂(z) = Π_{p⩽z, p|u₂, p∤u₁}(1 − 1/p) · Π_{p⩽z, p∤u₁u₂(u₁v₂−u₂v₁)}(1 − 1/(p − 1))
  = (1 − 1/2)·Π_{2<p⩽z}(1 − 1/(p − 1))` (p. 33), and the paper uses
  `V(z) = V₂(z)·u₂/φ(u₂) = 2V₂(z)`.
- `X_j ⩽ (u₂/φ(u₂))·(δ(B_j) + o(1))/log x · Σω = 2δ(B_j)x/log x` (p. 33,
  from Hypothesis 6.3(3) and (6.3)), consistent with
  `msBTotal ≈ δ(B_j)·2x/log x ≈ 2δ(B_j)X₁`. The factor 2 is cancelled
  exactly by the factor `1/2` of `V₂` at the prime 2:
  `X_jV₂(x^{1/6}) ≈ δ(B_j)·X₁·V(x^{1/6})`, which is the `δ(B_j)` term of
  the margin. The paper uses no W-trick, and `ω ≡ 1`.
- So the switched sieve, as [MS2017] runs it, needs Axiom 1 remainders at
  **even** squarefree `d | P(x^{1/6})`: Hypothesis 6.3(2) at this instance
  sums over squarefree `r` with `(r, u₁(u₁v₂ − u₂v₁)) = (r, 1) = 1`, that
  is **all** squarefree `r`, even ones included.
- **The registered `almostPrimeDistribution_obligation` sums over odd `r`
  only** (`msSwitchedWeightedRemSum`, filter `Odd r ∧ Squarefree r`). Its
  docstring carries over part (1)'s coprimality `(r, 2) = 1`; part (2)'s
  condition at this instance is vacuous. The print implies the registered
  form (apply the print to `λ·1_{odd}`, which is well-factorable when `λ`
  is), so the registration is faithful. **But it does not supply what the
  switched sieve needs.** Sifting by odd primes only, with the registered
  obligation, gives `T_j ⩽ X_j·2V₂(x^{1/6})(F + o(1))`, twice the margin's
  term, and the margin (`0.0166` normalised) does not survive a doubled
  `T`-term.
- What statement would supply it (recorded, not registered):
  - either Hypothesis 6.3(2) at this instance **without the oddness
    filter**: the same weighted remainder sum over all squarefree `r`, with
    main term `1/φ(2r)`;
  - or the switched remainder for **even `n` only** (`n + 1` odd; `L₁(n)`
    prime forces this for `n + 1 > 2`), over odd squarefree `r`: the count
    of `n ∈ [x, 2x)`, `n` even, `r | n + 1`, `2n + 3 ∈ B_j`, against
    `(1/φ(r))·#{n even : 2n + 3 ∈ B_j}`. Since `n` even is `2n + 3 ≡ 3
    (mod 4)`, this is the distribution of `B_j` in classes mod `4r`.
  - Either is of the same depth as the registered obligation (a bilinear
    Bombieri–Vinogradov theorem for `B_j`). Brief 75 must choose one, and
    Brief 76 (the switched sums from Siegel–Walfisz) must prove that one.

### §31.2 The registration and its fidelity reading (WS1)

`linearSieve_obligation` (`lean/PsiQ2/SophieGermain/LowerBound/LinearSieve.lean`)
says: for every family `x ↦ (a x, N x, P x, δ, X x, y x)` with `u` and `C`
fixed that satisfies `LinearSieveHyp`, the conclusion `LinearSieveConcl` holds.
- `LinearSieveHyp`:
  - nonnegative weights on `[1, N]`;
  - `P x` a set of primes in `[1, y x]`;
  - `0 ⩽ δ(p) < 1`;
  - Axiom 2 at `κ = 1` with one constant `C` for the whole family, for all
    `3/2 ⩽ y₁ ⩽ y₂`;
  - `y → ∞`, `X → ∞`, `y^u ⩽ X` eventually;
  - Axiom 3 at `m = 1` and level `D = y^u` for **every** `A > 0`:
    `Σ_{d | P, d ⩽ D} |r_d| ⩽ X/(log X)^A` eventually.
- Axiom 1 is the definition of `r_d` (`sieveRemainder`: `A_d − X·Π_{p|d} δ(p)`
  at squarefree `d = ∏S`).
- `LinearSieveConcl`: for every `η > 0`, eventually
  `X·V·(2e^γ f₀(u) − η) ⩽ S(A, P)` when `2 ⩽ u ⩽ 6`, and
  `S(A, P) ⩽ X·V·(2e^γ F₀(u) + η)` when `1 ⩽ u ⩽ 5`, with `f₀`, `F₀` Brief 73's
  `sieveSmallF0`, `sieveF0` and `V = Π_{p∈P}(1 − δ(p))`.

The printed theorem (§31.1(a), GSM 203 p. 202) implies this, read as follows.
Every deviation is in the direction the fidelity rule allows.
1. **The factor `X` is restored** in the printed quotient `S(A, P)/Π(1 − ν(p)/p)`;
   without it the statement is dimensionally wrong (a misprint, recorded in
   `docs/corrections.md`).
2. **Hypotheses added.**
   - Axiom 3 is required for every `A > 0`. The print leaves `A` unspecified,
     and read literally with a small `A` the statement is false, so the
     strongest form of the hypothesis is the weakest reading of the theorem.
   - `D ⩽ X`, harmless in every application.
3. **Ranges restricted.** Only the bounded ranges used are registered, `u ∈ [2, 6]`
   for the lower bound and `u ∈ [1, 5]` for the upper; the print has `u ⩾ 1`
   without bound.
4. **The `o(1)` read in its weakest form.** One family at a time, with `u` and
   `C` fixed, as `∀ η > 0, eventually`. No uniformity across families or in
   `u` is registered.
5. **`ν` (here `δ`) does not depend on `x`**, as in every application here.
6. **`F` and `f`** are Brief 73's closed forms, checked there against the
   delay-differential system (existence). **Uniqueness of the solution is not
   formalised**; this is a recorded gap, not a hypothesis. The registration
   names the closed forms, so nothing downstream depends on uniqueness.

[MS2017] Lemma A.1 is stated for `s ⩾ 2`; the `S₂` pieces use
`u_i ∈ [1.66, 3.99]`, which the GSM print covers (`u ⩾ 1`) but MS Lemma A.1
does not.

**Non-vacuity** (`linearSieveHyp_nonvacuous`, no premises). The integers of `[1, x]`
(`a = 1`, `N = x`, `X = x`), sifted by the odd primes up to `log x` with
`δ(p) = 1/p`, `y = log x`, `u = 2` and `C = 22e^{32}`, satisfy every hypothesis:
- Axiom 2 from `prod_inv_one_sub_le`, since `(1 − 1/p)⁻¹ ⩽ (1 − 1/(p − 1))⁻¹`;
- each `|r_d| ⩽ 1`, and there are at most `(log x)²` moduli.

This shows only that the hypotheses are consistent; it proves no case of the
obligation.

**The reviewer's fidelity audit (added in Brief 77).**
`review/independent_scoring/hypothesis-fidelity-audit.md` compared
`linearSieve_obligation` with Iwaniec's linear sieve as stated by Kumchev and
Tolev (*An invitation to additive prime number theory*, Serdica Math. J. 31
(2005), §4.2; arXiv math/0412220) and with Lemma 14 of arXiv 1811.03008, and
found the registration implied. Reductions 3–5 of that audit's §1 (removing
primes with `δ(p) = 0`, sifting to `z = y + ½`, and bounding the remainder over
`d < y^u` by Axiom 3) are paper arguments, not formalised. The same audit
compared `siegelWalfisz_obligation` with Montgomery–Vaughan, Corollary 11.21,
and found it implied. The audit's sources are secondary statements of those
theorems, as it records.

### §31.3 What is proved, and the register (the §30.2 successor)

**WS2, `MertensPowerRange.lean`, unconditional:**
- `sum_prime_reciprocal_Ioc_ge`: `Σ_{Y<p⩽N} 1/p ⩾ log log N − log log Y − 8/log Y`
  for `2 ⩽ Y ⩽ N`. This is Brief 72's Abel summation, run against the lower
  half of Mertens' first theorem.
- `sum_primesRange_inv_pred_bounds`: `Σ_{x^a⩽q<x^b} 1/(q − 1) = log(b/a) + o(1)`.
- `V1_ratio_bounds`, `V1_ratio_tendsto`: `V₁(x^b)/V₁(x^a) → a/b`, with
  `V₁(z) = Π_{2<q<z}(1 − 1/(q − 1))`.
- `V1_ratio_tendsto_chen`: in particular `V₁(x^{1/6})/V₁(x^{1/10}) → 3/5`.

**WS3, `ChenMainTerms.lean`, conditional on `linearSieve_obligation` and
`siegelWalfisz_obligation`.** The instance:
- `a_m = #{x < p ⩽ 2x : 2p + 1 = m}` on `[1, 4x + 1]`;
- `P = {odd q < x^{1/10}}`, `δ = 1/(q − 1)`;
- `X₁ = msLogWeightSum`, with Axiom 1 remainders exactly `msRemainder`.

What is proved:
- `linearSieveHyp_S1`: the family satisfies the hypotheses at `u = 4.99`
  (level `x^{0.499}`).
  - Axiom 3 uses `chenRemainder_sum_le_of_siegelWalfisz` at exponent `A + 2`.
  - `size_transfer` turns `x/(2 log x) ⩽ X₁ ⩽ x` into `D ⩽ X` and
    `x/(log x)^{A+2} ⩽ X/(log X)^A`.
- `chenMain_lower`: for every `η > 0`, eventually
  `X₁·V₁(x^{1/10})·(2e^γ f₀(4.99) − η) ⩽ S₁(x)`.

**WS4, `ChenSmallTerm.lean`, conditional on the same two.** `S₂(x)` sums, over
primes `x^{1/10} ⩽ q < x^{997/3000}`, the `S₁`-survivors `p` with `q | 2p + 1`.
- The `q`-range is cut into `J` power ranges `[x^{t_i}, x^{t_{i+1}})`.
- Each piece is one weighted sequence:
  - weights `Σ_q 1_{q|m} a_m`, main term `X₁ Σ_q 1/(q − 1)`;
  - remainders `Σ_q r_{qd}`, at `u_i = 4.99 − 10 t_{i+1} ∈ [1.66, 3.99]`.
- Axiom 3 for a piece (`remainder_piece_le`): the pairs `(d, q)` give distinct
  odd squarefree moduli `qd < x^{0.499}`, since `q` is the largest prime factor.
  So Brief 71's remainder sum applies, with no divisor weights.
- `riemann_upper` (no premises): `Σ_i log(t_{i+1}/t_i)·F₀(u_i) ⩽ ∫ F₀(4.99 − 10t)/t dt + ε`
  for a suitable `J`, by uniform continuity of `F₀` on a compact interval.
- `chenSmall_upper`: for every `η > 0`, eventually
  `S₂(x) ⩽ X₁·V₁(x^{1/10})·(2e^γ ∫_{1/10}^{997/3000} F₀(4.99 − 10t)/t dt + η)`.

**WS5.**
- `two_chenMargin_eq` (definitional):
  `2M(1/1000) = 2f₀(4.99) − ∫ … − (6/5)F₀(2.994)(δ₁/2 + δ₂)`.
- `chenMainSmall_combined`: for every `η > 0`, eventually
  `X₁V₁(x^{1/10})·2e^γ·(2f₀(4.99) − ∫ … − η) ⩽ 2S₁ − S₂`.
  This is the part of `2M(1/1000)` without the switched terms. **It is not a
  positive Chen-weighted count**: the switched terms `S₃`, `S₄` and the
  assembly remain.

**Register.**
- `linearSieve_obligation` is registered, with audit status **open**.
- The three conditional headlines have premises exactly
  `[linearSieve_obligation, siegelWalfisz_obligation]`. In their closures,
  `pntLogPowerError`, `primeInputForThm13_2`, `theorem13_2_obligation`,
  `corollary13_4_obligation` and `smallConductorInput_obligation` appear only
  as proved statements.
- The witness and the unconditional lemmas have no premises.
- No existing obligation changes status.
- `chenL3MissingSpan` and `almostPrimeDistribution_obligation` are unchanged.
  WS0(d) records that the registered switched-sums obligation (odd moduli
  only) is faithful but does not suffice; Brief 75 must register the
  even-moduli form or the mod-`4r` form.

## §32 Brief 75 — the switched sums, and the dyadic Chen chain

Brief 75 registers the switched distribution in the form the switched sieve
consumes, `switchedDistribution_obligation`, and builds the rest of Chen's
argument for `2p + 1` on top of it:
- the density of the switched sequence (6.3), as an upper bound;
- the switched sieve;
- the normalisation against `X₁V₁`;
- the dyadic chain to a `P₂` endpoint.

Everything is **conditional** on `linearSieve_obligation`,
`siegelWalfisz_obligation` and `switchedDistribution_obligation`, none of
which is proved here. The analogue of Chen's theorem for `2p + 1` is known;
this is the textbook argument formalised, it is not new, and it is not evidence
about Sophie Germain primes.

### §32.1 Extraction at the page (WS0; [MS2017], arXiv:1512.03213v2, pages of that PDF)

The instance is `L₁(n) = n + 1`, `L₂(n) = 2n + 3`, `n ∈ [x, 2x)`, `ωₙ = 1`, so
`(u₁, v₁, u₂, v₂) = (1, 1, 2, 3)` and `u₁(u₂v₁ − u₁v₂) = −1`. With `p = n + 1`,
the window is `x < p ⩽ 2x`, the library's `primesIn x`, and the values are
`m = 2p + 1 ∈ [2x + 3, 4x + 1]`.

**1. Multiplicity.**
- **Triples in the definition.** Chen's weighted sum (p. 30, A.2) subtracts
  `½Σ_{m=p₁p₂p₃} 1` and `Σ_{m=p₁p₂p₃} 1` over the prime triples in the two
  ranges. On p. 31 these become
  `T₁ = Σ_{p₁,p₂,p₃} a_{p₁p₂p₃}` and `T₂ = Σ_{p₁,p₂,p₃} a_{p₁p₂p₃}`, sums over
  triples. So `T_j` is **weighted by representations**:
  `a_j(m) = #{(p₁, p₂, p₃) in the range : p₁p₂p₃ = m}`. The library's
  `chenTriplesSmall` and `chenTriplesLarge` count triples in the same way.
- **The indicator in the switched sieve.** In A.4 (p. 32) the switched
  sequence is written with the indicator, `b_m^{(j)} = ωₙ·1_{L₂(n)∈B_j}` for
  `m = L₁(n)`, and the print states `T_j = Σ_{m∈ℙ} b_m^{(j)}`.
- **Where the two weightings differ.** They differ only at values `m` with more
  than one representation in the range of `T_j`. In `B₁` this needs
  `p₃ < x^{1/3−ε}`. Together with `p₁p₂² ⩽ 4x + 3` and
  `m ⩾ 2x + 3`, which give `p₃ ⩾ p₂·(2x + 3)/(4x + 3)`, it forces
  `p₂ < 2x^{1/3−ε}`. That is a strip of logarithmic width `log 2/log x` in
  `α₂`, so its contribution is `o(x/log x)`. The printed identity
  `T_j = Σ b_m^{(j)}` therefore holds up to `o(x/log x)`, which is harmless at
  the print's level of precision.
- **The formalisation's choice.** It uses the triple weighting `a_j`
  throughout. Then `T_j = Σ_p a_j(2p + 1)` exactly, and no multiplicity
  argument is needed.
- **The density (6.3).** (6.3) (p. 16) is stated for `|B_j ∩ [L₂(x), L₂(2x))|`,
  the indicator count. Since the two weightings differ by `o(x/log x)`,
  `δ(B_j)` is also the density for the triple weighting. Concretely,
  `Σ_{p₁,p₂} #{p₃ : 2x + 3 ⩽ p₁p₂p₃ < 4x + 3} ~ (2x/log x)·∫∫ dα₁dα₂/(α₁α₂(1 − α₁ − α₂))`
  over the same region, with `2x/log x = u₂x/log x`.

**2. The switched sieve** (p. 32, A.4, and p. 33).
- **The sequence.** `B^{(j)}` lives on `k = L₁(n) = n + 1 ∈ [x + 1, 2x]`, with
  weight `a_j(L₂(n)) = a_j(2k + 1)` (triple weighting, item 1).
- **The sifting range.** `T_j ⩽ S(B^{(j)}, x^{1/6})` (p. 32), with `P(z)` the
  product of **all** primes below `z = x^{1/6}`, **2 included**.
- **The density.**
  - The print has `g₂(d) = dφ(u₂)/φ(u₂d)` when `(d, u₁(u₂v₁ − u₁v₂)) = 1`,
    which always holds here, so `g₂(d)/d = φ(2)/φ(2d) = 1/φ(2d)`.
  - At the primes this is `δ(2) = g₂(2)/2 = 1/φ(4) = 1/2` and
    `δ(p) = 1/φ(2p) = 1/(p − 1)` for odd `p`.
  - For squarefree `d`, `Π_{p|d} δ(p) = 1/φ(2d)`.
- **The level and `s`.** Hypothesis 6.3(2) is applied at level
  `D = x^{1/2−ε}` (p. 33), and Lemma A.1 at `z = x^{1/6}`, so
  `s = log D/log z = 3 − 6ε`. At `ε = 1/1000`, `s = 2.994`.
- **The output** (p. 33): `T_j ⩽ X_jV₂(x^{1/6})(F(3 − 6ε) + o(1)) + O(…)`.
  - Here `X_j = Σ_{x⩽n<2x, L₂(n)∈B_j} ωₙ` and
    `V₂(z) = Π_{p⩽z, p|u₂, p∤u₁}(1 − 1/p)·Π_{p⩽z, p∤u₁u₂(u₁v₂−u₂v₁)}(1 − 1/(p − 1))
    = ½·Π_{2<p⩽z}(1 − 1/(p − 1))`.
  - The paper then uses `V(z) = V₂(z)·u₂/φ(u₂) = 2V₂(z)`.

**3. The normalisation closes.** On paper:
- **The main term.** `X₁ = msLogWeightSum x ~ x/log x`, since `u₁/φ(u₁) = 1`
  and `log L₁(n) ~ log x`.
- **The switched mass.** `X_j = W_j ~ δ_j·2x/log x` (item 1, with
  `u₂/φ(u₂) = 2`).
- **The product `V₂`.** With `V₁(z) = Π_{2<q<z}(1 − 1/(q − 1))` (Brief 74),
  `V₂(x^{1/6}) = ½V₁(x^{1/6})`. Brief 74 gives
  `V₁(x^{1/6})/V₁(x^{1/10}) → 3/5` (`V1_ratio_tendsto_chen`), so
  `V₂(x^{1/6}) ~ ½·(3/5)·V₁(x^{1/10})`.
- **The product.** `X_jV₂(x^{1/6}) ~ δ_j·(2x/log x)·½·(3/5)·V₁(x^{1/10})
  ~ δ_j·(3/5)·X₁V₁(x^{1/10})`. The factor 2 of `X_j` cancels the factor ½ of
  `V₂` at the prime 2.
- **Against the margin.** The weighted sum is `S₁ − ½S₂ − ½T₁ − T₂` (p. 31).
  Normalised by `X₁V₁(x^{1/10})·2e^γ`, the `T`-terms contribute
  `(3/5)F₀(3 − 6ε)(½δ₁ + δ₂)`, which is the `T`-part of `chenMargin`
  (Brief 73), with `F = 2e^γF₀`.

**The normalisation closes; the stop rule does not trigger.**

### §32.2 The registered switched distribution (WS1)

`switchedDistribution_obligation`
(`lean/PsiQ2/SophieGermain/LowerBound/SwitchedDistribution.lean`):
- **Statement.** For `j = 0, 1` (the paper's `T₁`, `T₂`) and every `A > 0`, eventually
  in `x`,
  `Σ_{r ⩽ x^{499/1000}, r squarefree} |Σ_{m∈[2x+3,4x+3), m≡1 (2r)} a_j(x, m) − W_j^{(r)}(x)/φ(2r)| ⩽ x/(log x)^A`.
- **The weights.** `a_j(x, m) = #switchedTriples j x m`, which is
  `chenTriplesSmall`/`chenTriplesLarge` at `z = ⌈x^{1/10}⌉`,
  `y = ⌈x^{997/3000}⌉`, `N = 4x + 3`. `W_j^{(r)}` is the sum over `m`
  coprime to `r`.
- **The class condition.** With `m = 2n + 3`, `m ≡ 1 (mod 2r)` is `r ∣ n + 1`
  (`modEq_one_iff_dvd`).

**Changes from the reviewer's proposed form.** None in substance. The index `j`
runs over `Fin 2 = {0, 1}`, with `0 ↔ T₁` and `1 ↔ T₂`.

**Relation to Hypothesis 6.3(2)** ([MS2017] p. 15), as printed at this
instance. For odd `r` the two agree in substance, with four differences:
1. **Absolute values summed over `r`.** The print uses a well-factorable
   weight `λ_r`. The absolute-value form is what the linear sieve's Axiom 3
   consumes, and it is a strengthening.
2. **The triple weighting `a_j`.** The print uses the indicator of `B_j`; the
   two differ by `o(x/log x)` (§32.1 item 1).
3. **The main term over the `m` coprime to `r`.** This is what orthogonality
   mod `2r` produces. The print's main term is the total `X_j/φ_{L₂}(r)`. The
   difference comes from the `m` sharing a prime `q ∈ [x^{1/10}, x^{1/6})`
   with `r`, which is negligible.
4. **The saving and the moduli.** The saving is `(log x)^{−A}` for every `A`
   rather than `(log x)^{−10}`, and the moduli are all squarefree `r`, even
   included, rather than odd `r` only.

`almostPrimeDistribution_obligation` is neither edited nor re-registered.

**Numerical sanity check** (`scripts/brief75_switched_sanity.py`; evidence only,
no proof depends on it). For each squarefree `r ⩽ 200` it compares the class sum
against the registered main term `W_j^{(r)}/φ(2r)`, and against the wrong main term
`W_j^{(r)}/φ(r)` for contrast.

| `x` | `j` | `W_j` | `W_j/(2x/log x)` | max relative discrepancy, `1/φ(2r)` | `Σ_r` discrepancy / `W_j`, `1/φ(2r)` | max relative discrepancy, `1/φ(r)` | `Σ_r` discrepancy / `W_j`, `1/φ(r)` |
|---|---|---|---|---|---|---|---|
| `10⁶` | `T₁` | 80700 | 0.5575 | 0.0745 (`r = 187`) | 0.0256 | 0.5201 | 1.4706 |
| `10⁶` | `T₂` | 2713 | 0.0187 | 0.5926 (`r = 167`) | 0.2123 | 0.7162 | 1.7480 |
| `10⁷` | `T₁` | 622782 | 0.5019 | 0.0128 (`r = 191`) | 0.0053 | 0.5049 | 1.5106 |
| `10⁷` | `T₂` | 15819 | 0.0127 | 0.2468 (`r = 199`) | 0.0573 | 0.5949 | 1.6057 |

The registered main term fits the data, and its discrepancies shrink from `10⁶`
to `10⁷`. The wrong term `1/φ(r)` is off by about 150% in total. `W₁/(2x/log x)`
at `10⁷` (0.502) is close to `δ₁(1/1000) ≈ 0.499` (quadrature).

`W₂` is far above its limiting density `δ₂(1/1000) ≈ 4·10⁻⁵` at these sizes. The
region `p₁ ⩾ x^{1/3−ε}`, `p₁p₂² ⩽ 4x + 3` has logarithmic width about
`log 4/(3 log x) ≈ 0.029` at `x = 10⁷`, far more than `ε = 0.001`. This is a
finite-`x` boundary effect; the density bound of WS2 is asymptotic.

### §32.3 What is proved (WS2–WS5)

**WS2, `SwitchedMass.lean`, conditional on `siegelWalfisz_obligation`.**
- `switchedMass_le`: for `j = 0, 1` and every `η > 0`, eventually
  `W_j(x) ⩽ (D_j + η)·2x/log x`, with `D₀ = 23/40` and `D₁ = 7/5000`
  (`switchedDensityBound`).
  - The triples are grouped by `(p₁, p₂)` in boxes `[x^{a_i}, x^{a_{i+1}}) ×
    [x^{b_k}, x^{b_{k+1}})` of side `1/200` in the exponent.
  - In each fibre the count of `p₃` with `2x + 3 ⩽ p₁p₂p₃ < 4x + 3` is at most
    `(1 + η)(2x/(p₁p₂))/log(x/(p₁p₂))` (`fiberCount_le`, from the θ-form of
    Siegel–Walfisz at `q = 1`).
  - The `p₁`, `p₂` sums are Brief 74's power-range sums. The box sums are then
    explicit rationals (`gridSum0_le`, `gridSum1_le`).
- `switchedW_ge`: eventually `c·x/log x ⩽ W_j(x)` for some `c > 0`, from one box
  in each region.

**WS3, `SwitchedSieve.lean`, conditional on all three named hypotheses.**
- The switched sequence `seqB j x k = a_j(2k + 1)` on `k ∈ [x + 1, 2x]`, sifted
  by all primes below `x^{1/6}`, 2 included, with `δ(2) = 1/2` and
  `δ(p) = 1/(p − 1)` (`deltaSw`, `prod_deltaSw : Π_{p|d} δ(p) = 1/φ(2d)`).
- `switchedT_le_siftedSum`: `T_j(x) = Σ_{p∈primesIn x} a_j(2p + 1)` is at most
  the sifted sum.
- `linearSieveHyp_switched`: the family satisfies the linear sieve's hypotheses
  at `s = 2.994`, level `x^{499/1000}`, with `X = W_j`.
  - Axiom 3 comes from `switchedDistribution_obligation`.
  - The main terms over the `m` coprime to `r` are replaced by `W_j/φ(2r)` at a
    cost `≪ x^{29/30} log x` (`correction_eventually`), since every prime factor
    of a counted `m` is at least `x^{1/10}` and `a_j ⩽ 9`.
- `switched_upper`: for every `η > 0`, eventually
  `T_j(x) ⩽ W_j(x)·V(P₂)·(2e^γF₀(2.994) + η)`.

**WS4.** `switched_upper_normalised`: for every `η > 0`, eventually
`T_j(x) ⩽ X₁V₁(x^{1/10})·(2e^γ·(3/5)F₀(2.994)·D_j + η)`. This uses
`sieveV_P2 : V(P₂) = ½V₁(x^{1/6})`, Brief 74's `V1_ratio_tendsto_chen`, WS2's
`switchedMass_le` and `X₁ ⩾ x/((1 + ε) log x)`.

**WS5, `ChenDyadic.lean`.**
- `chenMarginD_ge` (no premises):
  `2f₀(4.99) − ∫_{1/10}^{997/3000} F₀(4.99 − 10t)/t dt − (6/5)F₀(2.994)(D₀/2 + D₁) ⩾ 1/100`.
  It uses Brief 73's rational enclosures; the value reached is about `0.0101`.
- `dyadicWeighted_ge` (no premises): `2S₁ − S₂ − T₁ − 2T₂ ⩽ Σ_{p} w(2p + 1)`.
  - The sum is over `S₁`'s support (`dyadicSupport`).
  - `w` is Brief 50's `chenWeight2` at `z = ⌈x^{1/10}⌉`, `y = ⌈x^{997/3000}⌉`,
    `N = 4x + 3`.
  - The small-prime counts sum exactly to Brief 74's `S2` (`sum_smallCount_eq_S2`).
  - The triple counts over the support are at most the switched sums over all of
    `primesIn x`.
- `card_dyadicExc_le` (no premises): the exceptions `q² | 2p + 1`,
  `q ∈ [z, y)` prime, number at most `(4x + 1)/(z − 1)`, by the injection
  `p ↦ 2p + 1` into Brief 48's `chenExceptions (2x)`.
- `V1_zChen_ge` (no premises): `V₁(x^{1/10}) ⩾ c₀/log x`, from Brief 72's `V_ge`.
- `dyadic_positive` (all three named hypotheses): eventually
  `2·#exceptions < Σ_p w(2p + 1)`.
- `exists_prime_almostPrime_two_mul_add_one_of_linearSieve` (all three named
  hypotheses): `∀ P₀, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2p + 1)`.
  - Some non-exceptional `p` in the support has positive weight.
  - `chenWeight2_pos_isAlmostPrime` applies with `N < z·y³`
    (`NS_lt_zN_mul_yN_cube`, since `1/10 + 3·997/3000 > 201/200`).

The frozen `p ⩽ x` chain of Briefs 48–50 (`ConditionalChen`,
`chenL3MissingSpan`) is not touched. The dyadic chain is separate.

### §32.4 Differences from the spec, and the margin budget

1. **The densities `D_j` instead of `δ_j`.** WS2 proves the upper bounds
   `D₀ = 23/40` (box sum `0.5747…`, against `δ₁(1/1000) ≈ 0.499`) and
   `D₁ = 7/5000` (box sum `0.00139…`, against `δ₂(1/1000) ⩽ 4.1·10⁻⁵`), not the
   limits `δ_j`. The positivity is therefore proved against the margin with `D_j`
   (`chenMarginD_ge ⩾ 1/100`), not against `2M(1/1000) ⩾ 1/50`.
   - The cost of the replacement is `(6/5)F₀(2.994)((D₀ − δ₁)/2 + (D₁ − δ₂))`,
     about `0.016` in floating point.
   - `ε = 1/1000` and every threshold of Briefs 73–74 are unchanged.
2. **The lower bound for `W_j`.** WS3 says `W_j ⩾ x^{1/2}` would suffice. It
   does not: Brief 74's `size_transfer` needs `W_j ⩾ c·x/log x`, to compare
   `x/(log x)^{A+2}` with `W_j/(log W_j)^A`. `switchedW_ge` proves that bound.
3. **The η budget.** With the common factor `X₁V₁(x^{1/10})·2e^γ` taken out:
   - the main and small terms (`chenMainSmall_combined`) lose `1/400`;
   - the three switched bounds (`T₁` once, `T₂` twice) lose `3·(1/1200) = 1/400`;
   - the total is `1/200`, below the spec's budget of `1/50`, and below the
     proved `1/100` of the `D_j` margin.

   What remains, `1/200`, gives `Σ w ⩾ X₁V₁·2e^γ/200 ⩾ c₀·2e^γ·x/(400(log x)²)`,
   which beats `2(4x + 1)/(x^{1/10} − 1)` eventually (`exc_small`).

### §32.5 The register (the §31.3 successor)

- `switchedDistribution_obligation` is registered, with audit status **open**.
  It is to be derived from `siegelWalfisz_obligation` in Brief 76.
- `switchedMass_le` and `switchedW_ge` have premises exactly
  `[siegelWalfisz_obligation]`.
- `switched_upper`, `switched_upper_normalised`, `dyadic_positive` and the
  endpoint have premises exactly
  `[linearSieve_obligation, siegelWalfisz_obligation, switchedDistribution_obligation]`.
  In the closures of the last two, `pntLogPowerError`, `primeInputForThm13_2`,
  `theorem13_2_obligation`, `corollary13_4_obligation` and
  `smallConductorInput_obligation` appear only as proved statements, and nothing
  is unjustified.
- `chenMarginD_ge`, `dyadicWeighted_ge` and `card_dyadicExc_le` have no premises.
- No existing obligation changes status. `almostPrimeDistribution_obligation`
  and `chenL3MissingSpan` are unchanged.

**What this is and is not.** The endpoint is the analogue of Chen's theorem for
`2p + 1` (infinitely many primes `p` with `2p + 1` a `P₂`), a known result. Here
it is conditional on three named hypotheses, none proved in this project. It is
not a statement about Sophie Germain primes, for which `2p + 1` must be prime,
and not evidence for their infinitude. The Brun survivor bound remains the
project's only unconditional lower-bound result.

## §33 Brief 76 — the switched distribution from Siegel–Walfisz

Brief 76 derives `switchedDistribution_obligation` (Brief 75) from
`siegelWalfisz_obligation`, through the chapter-26 machinery already in the
library: the character expansion and the primitive reduction of Brief 65, the
regrouping `φ(dl) ⩾ φ(d)φ(l)`, and the corrected type-II estimate
`typeIICharacterSumCorrected_holds` (Theorem 24 of the paper, Koukoulopoulos
ch. 26 for the method). Composed with Brief 75's endpoint, Chen's argument for
`2p + 1` then rests on two named hypotheses, `linearSieve_obligation` and
`siegelWalfisz_obligation`.

Everything stays **conditional**. Neither the linear sieve nor Siegel–Walfisz
is proved here, and Siegel–Walfisz is ineffective (Siegel's theorem), so no
constant downstream of it is effective. The analogue of Chen's theorem for
`2p + 1` is known; this is the textbook argument formalised, not new, and it
is not evidence about Sophie Germain primes. The Brun survivor bound remains
the project's only unconditional lower bound.

### §33.1 The paper proof (WS0)

Notation: `x` large, `z = ⌈x^{1/10}⌉`, `y = ⌈x^{997/3000}⌉`, `N = 4x + 3`, the
window `W = [2x + 3, 4x + 2]` (the library's `switchedValues x`), `Y = 4x + 2`,
`D = x^{499/1000}`, `R = ⌊D⌋`, `Q = 2R`.

**1. The factorisation.** For `m ∈ W`,
`a_j(m) = Σ_{kn = m} α_j(k) β(n)` exactly, where
- `α₀(k) = #{(p₁, p₂) primes : p₁p₂ = k, z ⩽ p₁ < y ⩽ p₂, p₁p₂² ⩽ N}`,
- `α₁(k) = #{(p₁, p₂) primes : p₁p₂ = k, y ⩽ p₁ ⩽ p₂, p₁p₂² ⩽ N}`,
- `β(n) = 1` if `n` is prime and `n ⩾ z`, else `0`.

The map `(p₁, p₂, p₃) ↦ (k = p₁p₂, (p₁, p₂), p₃ = m/k)` is a bijection from the
triples of `T_j` with product `m` onto the pairs `(k ∣ m, (p₁, p₂))` with
`β(m/k) = 1`. The constraints `p_i ⩽ m` in `chenTriples*` are automatic, since
every `p_i ⩾ 1`. There is no constraint linking `p₃` to `p₂`.

`α_j(k) ⩽ 1`: both ranges force `p₁ ⩽ p₂`, so `p₁` is the least prime factor
of `k` and `p₂ = k/p₁`. (So the bound `|α_j| ⩽ 2` asked for holds with room.)

**Supports.** From `p₁ ⩽ p₂`, `k³ = p₁³p₂³ ⩽ p₁²p₂⁴ = (p₁p₂²)² ⩽ N²`, so
`k ⩽ N^{2/3} = (4x + 3)^{2/3} ⩽ 4x^{2/3}` for both `j`. Below:
- `j = 0`: `k ⩾ zy ⩾ x^{1/10 + 997/3000} = x^{1297/3000} ≈ x^{0.4323}`, so
  `n = m/k ∈ [(2x + 3)/(4x + 3)^{2/3}, (4x + 2)/x^{0.4323}] ⊂ [0.54·x^{1/3}, 6x^{0.5677}]`.
- `j = 1`: `k ⩾ y² ⩾ x^{1994/3000} ≈ x^{0.6647}`, so
  `n ∈ [0.54·x^{1/3}, 6x^{0.3353}]`.

So for both `j` the support of `α_j` lies in `[x^{2/5}, 4x^{2/3}]`, the uniform
range used in the Lean proof, and on the window `n ⩾ 0.54·x^{1/3} > z`, so the
condition `n ⩾ z` inside `β` is automatic there.

**2. The expansion.** Every `m` with `a_j(m) ≠ 0` is a product of primes
`⩾ z ⩾ 3`, hence odd, so `(m, r) = 1 ⟺ (m, 2r) = 1` on the support. With
`q = 2r` and `F_j = a_j·1_W`,
`switchedClass − switchedWCoprime/φ(2r) = Δ(F_j; Y, q, 1)`, the library's
`apDiscrepancy` at the class `1`. The character expansion (Brief 65,
`apDiscrepancy_eq_sum_nontrivial_characters`) gives exactly
`Δ(q) = (1/φ(q)) Σ_{χ ≠ χ₀} χ̄(1) Σ_{m ⩽ Y} F_j(m)χ(m)`, with `χ̄(1) = 1`. The
principal character drops out exactly; it is not bounded.

**3. Primitive reduction and regrouping.** Each `χ (mod q)` is induced by a
unique primitive `ξ (mod d)`, `d ∣ q` (Brief 54,
`sum_characters_eq_primitive_sources`). With `l = q/d`,
`χ(m) = ξ(m)·1_{(m, l) = 1}` (Brief 65, `restrictedTwistedSum_changeLevel`), and
`χ = χ₀` exactly when `d = 1`. So, writing
`P(d, l) = Σ*_{ξ (mod d)} |Σ_{m ⩽ Y, (m, l) = 1} F_j(m)ξ(m)|` for `d ⩾ 2` and
`P(1, l) = 0`:
- `|Δ(q)| ⩽ (1/φ(q)) Σ_{d ∣ q} P(d, q/d)`;
- `Σ_{q ⩽ Q} |Δ(q)| ⩽ Σ_{l ⩽ Q} (1/φ(l)) Σ_{d ⩽ Q/l} P(d, l)/φ(d)`
  (`φ(dl) ⩾ φ(d)φ(l)`, Brief 65 `sum_inv_totient_sum_divisors_le`);
- `Σ_{l ⩽ Q} 1/φ(l) ⩽ e(1 + log Q)` (Brief 54).

Since `r ↦ q = 2r` maps the squarefree `r ⩽ R` injectively into `q ⩽ Q` and the
terms are nonnegative, `switchedRemSum j x ⩽ Σ_{q ⩽ Q} |Δ(q)|`.

**4. Small conductors, `2 ⩽ d ⩽ L = (log x)^B`.** Here `ξ ≠ χ₀`. Since
`(m, l) = 1 ⟺ (k, l) = 1 ∧ (n, l) = 1` for `m = kn` and `ξ(kn) = ξ(k)ξ(n)`,
`Σ_{m ∈ W, (m,l)=1} a_j(m)ξ(m) = Σ_{(k,l)=1} α_j(k)ξ(k) Σ_{kn ∈ W, (n,l)=1} β(n)ξ(n)`.
For `k` in the support the inner sum runs over primes `p ∈ ((2x + 2)/k, (4x + 2)/k]`
with `p ∤ l`. Write `πξ(T) = Σ_{p ⩽ T} ξ(p)`. Since `Σ_{a (mod d)} ξ(a) = 0`,
`πξ(T) = Σ_{a ∈ (ℤ/d)^×} ξ(a)(π(T; d, a) − li(T)/φ(d))`, so by Siegel–Walfisz
`|πξ(T)| ⩽ φ(d)·C·T·exp(−c√(log T))` for `T ⩾ T₀`, `d ⩽ (log T)^{B+1}`.
- Both endpoints satisfy `T ⩾ (2x + 2)/(4x^{2/3}) ⩾ x^{1/4}`, so
  `log T ⩾ (log x)/4`, and `(log x)^B ⩽ ((log x)/4)^{B+1}` once
  `log x ⩾ 4^{B+1}`. The modulus cap holds at both endpoints, which are
  `⩾ T₀` for large `x`.
- The primes dividing `l` number at most `ω(l) ⩽ log₂ l ⩽ log₂ x`
  (`2^{ω(l)} ⩽ l`, Brief 66).

So `|inner| ⩽ 2L·C·(Y/k)·exp(−(c/2)√(log x)) + 2 log₂ x`. Summing over
`k ⩽ 4x^{2/3}` with `|α_j| ⩽ 1` and `Σ_{k ⩽ K} 1/k ⩽ 1 + log K`, then over the
`φ(d)` primitive characters (absorbed by `1/φ(d)`) and the `⩽ L` conductors,
the small-conductor part of `Σ_{d ⩽ Q/l} P(d, l)/φ(d)` is at most
`L(2LC·Y(1 + log 4x^{2/3})·exp(−(c/2)√(log x)) + 8x^{2/3} log₂ x)`, which is
`O_A(x/(log x)^{A+2})`, since `exp(−(c/2)√(log x))` beats every power of `log x`.

**5. Large conductors, `d > L`.** Split `d` into shells `(2^{i−1}, 2^i]` and
`k` into dyadic blocks `(2^b, 2^{b+1}]` (block index `b + 1 = ⌈log₂ k⌉`, at most
`⌈log₂ Y⌉ ⩽ 3 log Y` blocks). On block `b` put `f_b = α_j·1_{block}·1_{(·,l)=1}`,
supported in `[1, M]`, `M = 2^{b+1}`, and `g_b = β·1_{(·,l)=1}·1_{· ⩽ N_b}`,
supported in `[1, N_b]`, `N_b = ⌊Y/2^b⌋`. For `m = kn ⩽ Y` with `k > 2^b`,
`n ⩽ N_b` automatically, so on `[1, Y]`
`F_j(m)1_{(m,l)=1} = 1_W(m)·Σ_b (f_b ∗ g_b)(m)`. The window is a difference of
two truncations, `Σ_{m ∈ W} = Σ_{m ⩽ Y} − Σ_{m ⩽ 2x+2}`, so each block costs at
most twice the maximal truncated sum. Theorem 24 at level `2^i` gives, per block,
`150(√(MN_b) + 2^i√M + 2^i√N_b + 4^i)·log Y·‖f_b‖₂‖g_b‖₂`, with
- `‖f_b‖₂² ⩽ 2^b` (and `0` unless the block meets the support), `‖g_b‖₂² ⩽ N_b`,
  `2^b N_b ⩽ Y`, so `‖f_b‖₂‖g_b‖₂ ⩽ √Y` and `√(MN_b) ⩽ √(2Y)`;
- on a block meeting the support, `2^b < 4x^{2/3}` and `2^{b+1} ⩾ x^{2/5}`, so
  `√M ⩽ √(8x^{2/3})` and `√N_b ⩽ √(2Y/x^{2/5})`.

With `1/φ(d) ⩽ (d/φ(d))/2^{i−1}` on the shell, the shell contributes at most
`600·⌈log₂ Y⌉·log Y·(2Y/L + 2√(4x^{2/3}Y) + 2Y/x^{1/5} + 2^i√Y)`. Against `x`:
- `Y/2^i < Y/L ⩽ 6x/(log x)^B` (as `2^i ⩾ d > L`);
- `√(x^{2/3}·Y) ⩽ 3x^{5/6}` (the spec's `x^{0.84}`);
- `Y/x^{1/5} ⩽ 6x^{4/5}` (the spec's `x^{0.79}` is the `j = 0` value with
  `k ⩾ x^{0.4323}`; the uniform `k ⩾ x^{2/5}` gives `x^{0.8}`, still a power
  saving);
- `2^i√Y ⩽ 2Q√Y ⩽ 4x^{499/1000}·√(6x) ⩽ 10x^{999/1000}`.

There are at most `3 log Y` shells (since `Q ⩽ Y`), and `Σ_i 2^i ⩽ 4Q`. So the
large-conductor part of `Σ_{d ⩽ Q/l} P(d, l)/φ(d)` is
`≪ (log x)^3(x/(log x)^B + x^{999/1000})`, uniformly in `l`.

**6. Assembly.** Multiplying by `e(1 + log Q) ⩽ 2e log x`,
`switchedRemSum j x ≪_B x/(log x)^{B−4} + (log x)^4 x^{999/1000} + (small)`.
Take `B = A + 5`. The first term is `⩽ x/(3(log x)^A)` once `log x` beats the
constant, the second is `⩽ x/(3(log x)^A)` eventually, and the third likewise.
So `switchedRemSum j x ⩽ x/(log x)^A` eventually, for each `j` and every `A > 0`,
which is `switchedDistribution_obligation` as registered, with nothing weakened.
Every step closes; nothing here needs an input beyond `siegelWalfisz_obligation`
and the library.

**Lean shape (WS1).** The large- and small-conductor steps are proved once, for
a general window convolution `c = 1_{[Y₁, Y]}·(α ∗ β)` with `|α|, |β| ⩽ 1`,
`α` supported in `[K₀, K₁]` (with `k ⩾ 2`), and a small-conductor hypothesis on
`β` stated as a hypothesis, not a new obligation:
`|Σ_{Y₁ ⩽ kn ⩽ Y, (n,l)=1} β(n)ξ(n)| ⩽ κY/k + λ` for `2 ⩽ d ⩽ L`, `ξ ≠ χ₀`,
`l ⩽ Q` and `k` in the support of `α`. WS2 supplies that hypothesis for primes
from Siegel–Walfisz; WS3 supplies the factorisation and the supports.

### §33.2 What is proved (WS1–WS3)

**WS1, unconditional** (`ConvolutionBV.lean`).
`sum_norm_apDiscrepancy_windowConv_le`: for `c = windowConv α β Y₁ Y`
(`= 1_{[Y₁, Y]}·(α ∗ β)`), `|α|, |β| ⩽ 1`, `β(0) = 0`, `α` supported in
`[max(2, K₀), K₁]`, `2 ⩽ Y`, `1 ⩽ Y₁ ⩽ Y`, `Q ⩽ Y`, `L ⩾ 1`, and the hypothesis
that every inner window sum `|Σ_{Y₁ ⩽ kn ⩽ Y, (n,l)=1} β(n)ξ(n)|` at
`2 ⩽ d ⩽ L`, `ξ ≠ 1`, `1 ⩽ l ⩽ Q` and `k` in the support of `α` is at most
`κY/k + ν`,

`Σ_{q ⩽ Q} |Δ(c; Y, q, 1)| ⩽ e(1 + log Q)·(L(κY(1 + log K₁) + νK₁)`
`  + 5400(log Y)³(2Y/L + 2√(K₁Y) + 2Y/√K₀) + 7200(log Y)²Q√Y)`.

The pieces:
- the class-1 discrepancy through the characters with the principal character
  removed exactly, then the primitive reduction
  (`norm_apDiscrepancy_one_le`);
- the regrouping `φ(dl) ⩾ φ(d)φ(l)` (Brief 65's
  `sum_inv_totient_sum_divisors_le`);
- small conductors `d ⩽ L` (`small_le`, through
  `norm_restrictedTwistedSum_windowConv_le_of_beta`);
- large conductors in the shells `(2^{j−1}, 2^j]` (`large_le`, `shell_le`),
  each through the dyadic blocks of `α` (`conv_coprimeInd_eq_sum_blocks`,
  `fBlock`, `gBlock`) and Theorem 24 (`typeIICharacterSum_holds_QsqrtM`) on
  each block (`block_typeII_le`).

**WS2, from Siegel–Walfisz** (`SwitchedBV.lean`, first part).
`primeCharSum_small_of_siegelWalfisz`: for every `B > 0` there are `C, c > 0`
and `T₀` such that for `T ⩾ T₀`, `1 ⩽ d ⩽ (log T)^B` and `ξ ≠ 1 (mod d)`,
`|Σ_{p ⩽ T} ξ(p)| ⩽ d·C·T·exp(−c√(log T))`. Orthogonality (`Σ_a ξ(a) = 0`)
removes the main term `li(T)/φ(d)` exactly, Siegel–Walfisz bounds each reduced
class, and the non-reduced classes carry `ξ(a) = 0`. The restriction to
`(p, l) = 1` costs at most `ω(l) ⩽ 2 log l`
(`norm_primeCharSum_coprime_sub_le`, `cardDistinctFactors_le_two_log`).

**WS3, from Siegel–Walfisz** (`SwitchedBV.lean`).
- `switchedA_eq_conv`: `a_j(x, m) = (α_j ∗ β)(m)` for `m ⩾ 1`, where `α_j(k)`
  counts the admissible pairs `(p₁, p₂)` with `p₁p₂ = k` and `β = 1_{p prime,
  p ⩾ z}`. `norm_switchedAlpha_le`: `|α_j| ⩽ 1` (an ordered pair of primes is
  determined by its product). `switchedAlpha_support`: `2 ⩽ k`,
  `x^{2/5} ⩽ k ⩽ 7x^{2/3}` (from `k³ ⩽ (p₁p₂²)² ⩽ (4x + 3)²`).
- `switchedA_eq_zero_of_even` (`z ⩾ 3`), so coprimality to `2r` and to `r`
  agree on the weighted values; `switched_term_eq` and `switchedRemSum_le`: the
  remainder sum is at most `Σ_{q ⩽ 2⌊x^{499/1000}⌋} |Δ(c; 4x + 2, q, 1)|`.
- `switched_small`: the window hypothesis for `β` at the instance, with
  `κ = 2LC·exp(−c√(log(z − 1)))` and `ν = 4 log Q`.
- `switched_rhs_le`, with the arithmetic split into `bracket_le`,
  `expanded_le` and the three pieces `piece_exp_le`, `piece_main_le`,
  `piece_power_le`: the right side is `⩽ x/(log x)^n` at every `x` satisfying
  the eventual conditions.
- **`switchedDistribution_of_siegelWalfisz : siegelWalfisz_obligation →
  switchedDistribution_obligation`**, the frozen Brief 75 statement proved as
  registered.
- **`exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz
  (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) : ∀ P₀, ∃ p,
  P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)`**, Brief 75's endpoint with
  its third hypothesis discharged.

### §33.3 Differences from §33.1 and from the spec

- **The upper support** is `k ⩽ 7x^{2/3}` instead of §33.1's `4x^{2/3}`
  (`(4x + 3)² ⩽ 49x²` and `(7x^{2/3})³ = 343x²` keep the proof in polynomial
  arithmetic). The resulting power saving is `√(K₁Y) ⩽ 7x^{5/6}`.
- **The lower endpoint of the inner prime sums** is bounded below by
  `z − 1 ⩾ x^{1/25}` (`zN_facts`), which `β`'s support provides directly,
  instead of by `Y₁/K₁ ≍ x^{1/3}`. This avoids a cube-root lower bound; the
  cost is `log T_min ⩾ (log x)/25` in place of `(log x)/3`, absorbed by the
  exponential saving.
- **The exponents.** The target uses `n = ⌈A⌉` and `(log x)^n ⩾ (log x)^A`;
  `L = (log x)^{n+5}`; Siegel–Walfisz is applied at exponent `n + 6`, which
  covers `d ⩽ L` once `log x ⩾ 25^{n+6}` (`logL_le`). §33.1 used `B = A + 5`
  with real exponents; the natural exponent keeps the power algebra in `ring`.
- **WS2's factor** is `d` (all classes), not `φ(d)`; it is all the
  application needs.
- **One uniform power** `x^{999/1000}` bounds every power-saving term
  (`x^{2/3}`, `x^{5/6}`, `x^{4/5}`, `Q√Y`), with one eventual inequality
  `(log x)^{2n+7}x^{999/1000} ⩽ εx`.
- **The constants** are explicit (`5400`, `7200`, `108e`, `1555200e`,
  `3888168e`); none is optimised.
- **Line count.** `ConvolutionBV.lean` 1032 lines, `SwitchedBV.lean` 1315
  lines, 2347 together, inside the spec's estimate of 2000–3500.

### §33.4 The register (the §32.5 successor)

- `switchedDistribution_obligation`: audit status **open → reduced**, concluded
  by `switchedDistribution_of_siegelWalfisz` from `[siegelWalfisz_obligation]`.
  It stays registered and frozen; it is reduced, not proved outright.
- `exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz` has
  premises exactly `[linearSieve_obligation, siegelWalfisz_obligation]`. In its
  closure `switchedDistribution_obligation`, `pntLogPowerError`,
  `primeInputForThm13_2`, `theorem13_2_obligation`, `corollary13_4_obligation`
  and `smallConductorInput_obligation` appear only as proved statements, and
  nothing is unjustified.
- `switchedDistribution_of_siegelWalfisz` and
  `primeCharSum_small_of_siegelWalfisz` have premises exactly
  `[siegelWalfisz_obligation]`; `sum_norm_apDiscrepancy_windowConv_le` and
  `switchedA_eq_conv` have none.
- No other status changes. `linearSieve_obligation` and
  `siegelWalfisz_obligation` stay open; `almostPrimeDistribution_obligation`
  (Hypothesis 6.3(2) as printed, odd moduli) and `chenL3MissingSpan` are
  unchanged.

**What this is and is not.** Chen's argument for `2p + 1` is now machine-checked
end to end conditional on two classical theorems, the linear sieve and the
Siegel–Walfisz theorem, neither proved in this project; Siegel–Walfisz is
ineffective, so no threshold is effective. The result (infinitely many primes
`p` with `2p + 1` a `P₂`) is known; this is the textbook argument formalised,
not a new result. It is not a statement about Sophie Germain primes and not
evidence for their infinitude. The Brun survivor bound remains the project's
only unconditional lower-bound result.

## §34 Brief 77 — the linear sieve, part 1: the source, the blueprint, and Rosser's weights

Brief 77 begins the proof of `linearSieve_obligation` (Brief 74). That proof is
elementary: there are no L-functions, only combinatorics, Mertens-type estimates
and real analysis of the sieve functions. This brief fixes the sources (§34.1),
writes the blueprint (§34.2), and formalises the first stage, Rosser's weights and
their sandwich property (§34.3). **No obligation changes status in this brief.**

### §34.1 The sources (WS0)

**The named source could not be opened.** The brief names Motohashi, *Lectures on
Sieve Methods and Prime Number Theory* (TIFR Lectures 72, 1983), at
`https://mathweb.tifr.res.in/sites/default/files/publications/ln/tifr72.pdf`. On
2026-12-23 that address returned HTTP 404 (nginx), for plain requests, a browser
user agent and the in-app browser alike. The same path pattern for Richert's TIFR
notes (`tifr55.pdf`) also returned 404, and the older `www.math.tifr.res.in/~publ/ln/`
addresses did not respond. Under the brief's hard stop rule nothing was taken from
memory. With the user's decision, WS0 uses instead the arXiv sources the brief
lists as permitted supplementary sources, all downloaded and read at the page
(PDF and LaTeX source, kept outside the repository):

- **[KT]** A. V. Kumchev and D. I. Tolev, *An invitation to additive prime number
  theory*, arXiv math/0412220v1 (Serdica Math. J. 31 (2005)), §4.2, PDF pp. 31–33.
- **[BJS]** M. Bordignon, D. R. Johnston and V. Starichkova, *An explicit version of
  Chen's theorem and the linear sieve*, arXiv 2207.09452v6, §2, PDF pp. 4–16.
- **[B20]** M. Bordignon, *Approximated solution of a differential-difference
  equation arising in number theory and applications to the linear sieve*, arXiv
  2007.08774v2, §§2–3, PDF pp. 3–12.
- **[L]** J. D. Lichtman, *A modification of the linear sieve, and the count of twin
  primes*, arXiv 2109.02851v2, §2.2 (PDF pp. 7–8), §3 (p. 9), §4 (pp. 15–18).

[BJS] and [B20] follow Nathanson, *Additive Number Theory: The Classical Bases*,
ch. 9, and cite it for several steps; Nathanson was **not opened**, so each such
step is marked below. Formulas are transcribed exactly; the surrounding prose is
paraphrased.

**1. Rosser's weights at β = 2** ([KT] (4.17)–(4.18), PDF p. 32). Put
`λ±(1) = 1` and `λ±(d) = 0` for `d` not squarefree. For squarefree `d > 1` with
`d = p₁ ⋯ p_r`, `p₁ > p₂ > ⋯ > p_r`:

- `λ⁺(d) = (−1)^r` if `p₁ ⋯ p_{2l} p_{2l+1}³ < y` whenever `0 ⩽ l ⩽ (r − 1)/2`,
  and `0` otherwise;
- `λ⁻(d) = (−1)^r` if `p₁ ⋯ p_{2l−1} p_{2l}³ < y` whenever `1 ⩽ l ⩽ r/2`, and `0`
  otherwise.

Here `y` is the level (the project's `D`). So `λ⁺` tests the primes at the **odd**
positions `m = 2l + 1` and `λ⁻` those at the **even** positions `m = 2l`, each by
`p₁ ⋯ p_{m−1} p_m³ < y`, with the positions counted from the largest prime. The
same support sets appear in [L] (3.1) (PDF p. 9) as `𝒟^±`, with `⩽ D` in place of
`< y` and the extra condition `p₁ ⩽ D^{1/2}`; in [BJS] (28) and [B20] p. 9 the
condition is written `p_m < y_m = (D/(p₁⋯p_m))^{1/2}`, which is the same
inequality. The formalisation follows [KT] (strict `< D`, no condition on `p₁`).

[KT] states (4.11): `|λ±(d)| ⩽ 1` and `λ±(d) = 0` for `d ⩾ y`. Read literally, the
second fails for `λ⁻` at `r = 1`: `λ⁻(p) = −1` for every prime `p`, since no
condition applies. In [KT] the weights are used only on `d ∣ P(z)` with `z ⩽ y`,
where it holds. The formalisation records this exactly: `λ⁺` is supported below
`D` unconditionally, `λ⁻` below `D` on sets of primes `< D`.

**2. The sandwich property and its proof.** [KT] (4.12) states
`Σ_{d∣n} λ⁻(d) ⩽ Σ_{d∣n} μ(d) ⩽ Σ_{d∣n} λ⁺(d)` for all `n ⩾ 1` and refers to
Greaves and to Iwaniec for the proof. The proof is in [L], Lemma 4.3 and the
paragraph before it (PDF p. 15), for the modified support `𝒟^*`; it applies
verbatim to `𝒟^+`. For `p₁ ⩾ ⋯ ⩾ p_n` with `p₁⋯p_n ∉ 𝒟⁺` there is a **minimal
index** `l ⩽ n` with `p₁⋯p_l ∉ 𝒟⁺`, and it is odd (the conditions of `𝒟⁺` are at
odd positions). Then, for multiplicative `h` with `0 ⩽ h(p) ⩽ 1`,

`Σ_{d∣n} λ⁺(d)h(d) − ∏_{p∣n}(1 − h(p)) = −Σ_{d∣n, d∉𝒟⁺} μ(d)h(d)`
`  = Σ_{odd l} Σ_{p_l<⋯<p₁<z, p₁⋯p_{l−1}∈𝒟⁺, p₁⋯p_l∉𝒟⁺} h(p₁⋯p_l) Σ_{p₁⋯p_l b ∣ n, b ∣ P(p_l)} μ(b)h(b) ⩾ 0,`

since the inner sum is `∏_{p∣(P(p_l), n)}(1 − h(p)) ⩾ 0`. At `h = 1` this is the
upper half of the sandwich, `1_{n=1} ⩽ Σ_{d∣n} λ⁺(d)` ([L] (4.2)). For `λ⁻` the
minimal failing index is even, `μ(p₁⋯p_l) = +1`, and the same decomposition gives
the lower half with the opposite sign. With `h = g` the same identity is the
main-term identity ([L] (4.4)–(4.5)):
`V⁺(D, z) = V(z) + Σ_{odd n} V_n(D, z)`, where
`V_n = Σ_{p_n<⋯<p₁<z, p₁⋯p_{n−1}∈𝒟⁺, p₁⋯p_n∉𝒟⁺} g(p₁⋯p_n)V(p_n)`.

**The reduction to `G±`** ([KT] (4.13)–(4.14), PDF p. 31). From the sandwich,
`|λ±| ⩽ 1`, the support, and `|𝒜_d| = Xω(d)/d + r(X, d)`:
`X𝓜⁻ − ℛ ⩽ S(𝒜, 𝔓, z) ⩽ X𝓜⁺ + ℛ`, with `𝓜± = Σ_{d∣P(z)} λ±(d)ω(d)/d` and
`ℛ = Σ_{d∣P(z), d<y} |r(X, d)|`. `X` is arbitrary here, as in the registration.

**3. The linear sieve theorem.**
- [KT] (4.19)–(4.23), PDF pp. 32–33, **stated without proof**, the authors referring
  to Greaves and Iwaniec. Under (4.15) at `κ = 1`,
  `∏_{w₁⩽p<w₂}(1 − ω(p)/p)^{−1} ⩽ (log w₂/log w₁)(1 + K/log w₁)` for
  `2 ⩽ w₁ < w₂`, and (4.16), `0 < ω(p) < p` on `𝔓` and `ω(p) = 0` off it:
  `V(z) ⩽ 𝓜⁺ ⩽ V(z)(F(s) + O(e^{−s}(log y)^{−1/3}))` for `s ⩾ 1`, and
  `V(z) ⩾ 𝓜⁻ ⩾ V(z)(f(s) + O(e^{−s}(log y)^{−1/3}))` for `s ⩾ 2`, with
  `s = log y/log z`. Hence (4.22)–(4.23),
  `S(𝒜, 𝔓, z) ⩽ XV(z)(F(s) + O((log y)^{−1/3})) + ℛ` for `s ⩾ 1` and
  `S(𝒜, 𝔓, z) ⩾ XV(z)(f(s) + O((log y)^{−1/3})) − ℛ` for `s ⩾ 2`. This is the form
  the reviewer's audit compared with the registration (§31.2).
- [BJS] Theorem 6, PDF pp. 4–5, **proved** in [BJS] §2 (with the Nathanson steps
  marked in item 4). Let `a(n) ⩾ 0` with `|A| = Σ a(n) < ∞`, `ℙ` a set of primes,
  `P(z) = ∏_{p∈ℙ, p<z} p`, `S(A, ℙ, z) = Σ_{(n,P(z))=1} a(n)`. For each `n` let
  `g_n` be multiplicative with `0 ⩽ g_n(p) < 1` on `ℙ`, and define `r(d)` by
  `|A_d| = Σ a(n)g_n(d) + r(d)` (3). Let `ℚ ⊆ ℙ` with `Q = ∏ℚ`, and suppose (4):
  for some `0 < ε ⩽ 1/74`, `∏_{p∈ℙ∖ℚ, u⩽p<z}(1 − g_n(p))^{−1} < (1 + ε) log z/log u`
  for all `n` and `1 < u < z`. Then, with `s = log D/log z`, for `D ⩾ z`
  `S(A, ℙ, z) < (F(s) + εC₁(ε)e²h(s))X_A + R` (5), and for `D ⩾ z²`
  `S(A, ℙ, z) > (f(s) − εC₂(ε)e²h(s))X_A − R` (6). Here `h(s) = e^{−2}` on `[1, 2]`,
  `e^{−s}` on `[2, 3]`, `3s^{−1}e^{−s}` for `s ⩾ 3` (7); `F(s) = 2e^γ/s`, `f(s) = 0`
  for `0 < s ⩽ 2`, `(sF(s))′ = f(s − 1)`, `(sf(s))′ = F(s − 1)` for `s ⩾ 2` (8);
  `X_A = |A|∏_{p∣P(z)}(1 − g_n(p))` (9), which is `V(z)|A|` when `g_n = g` (11); and
  `R = Σ_{d∣P(z), d<QD} |r(d)|` (10). `C₁, C₂` are tabulated for `1/ε` from 74 to
  `10⁵` (Table 1, e.g. `C₁(1/74) = 631`, `C₁(1/200) = 153`), and are defined in
  Lemma 14 as `C₁(ε) = Σ_{n⩾1} τ_{2n−1}`, `C₂(ε) = Σ_{n⩾1} τ_{2n}`, for every
  `ε ∈ (0, 1/74]`; [BJS] states that they decrease as `1/ε` grows.

**Does it imply `linearSieve_obligation`?** Yes, through these reductions (the
audit's numbering, §31.2 and the audit file, where it applies):
- **(a) The dimension condition, by excluded primes** (not in the audit, needed for
  [BJS]). Given (Ax2) with constant `C` and `ε > 0`, take `w = w(C, ε)` with
  `(1 + C/log(w − 1/2))·log w/log(w − 1/2) ⩽ 1 + ε`, and `ℚ = P ∩ [1, w)`, so
  `Q ⩽ 4^w` is fixed. For `u ⩾ w`, (Ax2) at `y₁ = u − 1/2`, `y₂ = z` gives (4); for
  `u < w`, the product over `ℙ∖ℚ` runs over `[w, z)` and the bound at `u = w`
  suffices since `log u < log w`.
- **(b) The level.** Take `D = y^u/Q`, so `R` runs over `d < y^u`, inside the (Ax3)
  sum. With `z = y + 1/2` (the audit's reduction 4), `s = (u log y − log Q)/log z → u`
  from below; continuity of `F`, `f` absorbs the change, and the endpoints `u = 1`
  and `u = 2` are handled as in the audit's reduction 4.
- **(c) The error term.** `ε·C₁(ε)·e²·h(s) ⩽ 631·ε` for every `ε ⩽ 1/74`, by the
  stated monotonicity, so choosing `ε` small makes it `⩽ η/2`. [BJS]'s printed
  table stops at `1/ε = 10⁵`, where `εC₁e²h ⩽ 10⁻³`; the reading for all
  `ε ⩽ 1/74` is that of Lemma 14, which defines `C₁(ε)` for every such `ε`.
- **(d) The main term.** [BJS] takes `X = |A|`; the registration allows any `X`.
  The difference `|A| − X = r_1` is the `S = ∅` term of the (Ax3) sum, so
  `|A| = X(1 + O((log X)^{−A}))`, and replacing `r(d)` by `r(d) + (X − |A|)g(d)`
  adds at most `|r_1|·∏_{p∈P}(1 + δ(p)) ⩽ |r_1|/V ≪ X(log X)^{1−A}` to `R`. Both
  are `o(XV)` since `V ≫ 1/log y` (the audit's reduction 5).
- **(e) Primes with `δ(p) = 0`** are allowed by [BJS] (`0 ⩽ g_n(p)`), so the audit's
  reduction 3 is not needed for this source.
- **(f) `F` and `f`** of [BJS] (8) agree with `2e^γ·sieveF0` and
  `2e^γ·sieveSmallF0` on `[1, 5]` and `[2, 6]` by stepping (the audit's reduction 6).

These are paper reductions, not formalised here; the formal proof planned in
§34.2 proves the registration directly and does not pass through [BJS]'s printed
statement.

**4. The structure of the proof** ([BJS] §2, [B20] §3; Nathanson ch. 9 not opened):
- **Main-term identity.** `G(z, λ⁺) = V(z) + Σ_{n odd} T_n(D, z)` and
  `G(z, λ⁻) = V(z) − Σ_{n even} T_n(D, z)` ([BJS] proof of Proposition 13, p. 14,
  citing Nathanson Lemma 9.3; derived in [L] (4.4)–(4.5) from the minimal index),
  where (28) `T_n(D, z) = Σ g(p₁⋯p_n)V(p_n)` over `p_n < ⋯ < p₁ < z` in `ℙ` with
  `y_n ⩽ p_n` and `p_m < y_m` for all `m < n`, `m ≡ n (mod 2)`,
  `y_m = (D/(p₁⋯p_m))^{1/2}`. So `T_n` collects the `d` whose minimal failing index
  is `n`.
- **The first term.** `T₁(D, z) = 0` for `s > 3`, and `T₁(D, z) = V(D^{1/3}) − V(z)`
  for `1 ⩽ s ⩽ 3` ([BJS] p. 11, citing Nathanson (9.13)); a telescoping sum.
- **Primes to integrals.** Nathanson Lemma 9.8, stated in [B20] p. 9 (proof not
  opened): for `1 < w < z`, `0 ⩽ g(p) < 1`, `V(u)/V(z) ⩽ K log z/log u` (`K > 1`,
  `1 < u < z`) and `Φ` continuous and increasing on `[w, z]`,
  `Σ_{w⩽p<z} g(p)V(p)Φ(p) ⩽ (K − 1)V(z)Φ(z) − KV(z)∫_w^z Φ(u) d(log z/log u)`.
- **The inductive bound** ([BJS] Lemma 11, pp. 10–13). Under (29) with `1 < K < 1 + ε`:
  `T_n(D, z) < V(z)(f_n(s) + ετ_n e²h(s))` for `s ⩾ 1` (`n` odd) and `s ⩾ 2`
  (`n` even), with `τ₁ = 3` and `τ_n = τ_{n−1}ξ` (31). The step uses Lemma 9.8 and
  the induction hypothesis "as done in Nathanson Theorem 9.5" (34), with separate
  cases `s ⩾ 3`, `s ∈ [s₀, s₀ + 0.2]` for `n` even, and `n` odd with `1 ⩽ s ⩽ 3`
  (where [BJS] corrects an error of Nathanson's, footnote p. 12).
- **The functions** ([BJS] (13)–(17), p. 6, citing Nathanson Theorem 9.4):
  `F(s) = 1 + Σ_{n odd} f_n(s)` for `s ⩾ 1` and `f(s) = 1 − Σ_{n even} f_n(s)` for
  `s ⩾ 2`, with `sf₁(s) = 3 − s` on `[1, 3]` and `0` for `s > 3`;
  `sf_n(s) = ∫_s^∞ f_{n−1}(t − 1) dt` for `n ⩾ 2` even and `s ⩾ 2`, or `n ⩾ 3` odd and
  `s ⩾ 3`; and `sf_n(s) = 3f_n(3)` for `n` odd and `1 ⩽ s ⩽ 3`. (The LaTeX source
  of (14) reads "n odd" under the sum for `f` as well; from (28) and Proposition 13
  it must be "n even", and §34.2 reads it so.) The equivalence with the system (8),
  including the constant `2e^γ`, is Nathanson Theorem 9.4, not opened.
- **Decay.** `f_n(s) ⩽ 2e²(c_n)^{n−1}h(s)` (18) for `n` odd and `s ⩾ 1`, or `n` even
  and `s ⩾ 2`, with `c_n = 0.9607` for all `n ⩾ 2` (Lemma 8, citing Nathanson
  Lemma 9.7) and computed values `c_n ⩽ 0.73` for `n ⩽ 500` (Lemma 7). The input is
  `H(s) = ∫_s^∞ h(t − 1) dt ⩽ κ_{s₀}·s·h(s)` for `s ⩾ s₀` (Lemma 10, `κ₂ = 0.9607`,
  `κ₃ = 0.8349`), and `h(s − 1) ⩽ γ_{s₀}h(s)` (Lemma 9, `γ₃ = 4e/3`). Also
  `f_n(t) = 0` for `t ⩾ n + 2` ([BJS] p. 7).
- **Convergence.** [BJS] Lemma 12 (`τ_n ⩽ τ′_n` for `ε ⩽ 1/74`) and Lemma 14
  (`Σ τ_{2n−1}`, `Σ τ_{2n}` bounded by a finite sum plus a geometric tail with ratio
  `J(k) < 1`, using `κ₂ + (γ₂ + κ₂)ε < 1`).
- **Assembly.** Proposition 13 (`G(z, λ⁺) < V(z)(F(s) + εe²h(s)Σ τ_{2n−1})`,
  `G(z, λ⁻) > V(z)(f(s) − εe²h(s)Σ τ_{2n})`), then Theorem 6 "as in Nathanson
  Theorem 9.7" (p. 16): the passage from `G±` to `S`, including the removal of
  `ℚ` with the level `QD`, is in Nathanson and not reproduced in the opened sources.
- **The fundamental lemma plays no role in this route.** Convergence comes from the
  geometric decay of `f_n` and `τ_n`; the primes where the density condition is
  weak are removed by `ℚ` at the cost of the level `QD`.

### §34.2 The blueprint (WS1)

The full plan from Rosser's weights to `linearSieve_obligation`, in the project's
notation. The brief sequence, with sizes and risks, is also kept in
`docs/linear_sieve_plan.md`.

**Notation.**
- `P` is a finite set of primes; subsets `S ⊆ P` stand for the squarefree
  `d = ∏S`, as in `divSum` and `sieveRemainder`.
- `δ : ℕ → ℝ` with `0 ⩽ δ(p) < 1` on `P` is the density (the sources' `g`, `ω(p)/p`).
- `V(t) = ∏_{p∈P, p<t}(1 − δ(p))`, so `V(∞) = sieveV δ P`.
- `D` is the level; in the registration `D = y^u`, and `P ⊆ [1, y]`.
- `s = log D/log z` for the sifting limit `z` (`z` just above `y`).
- `X` is any real, with `r_S = sieveRemainder a N X δ S`.

**Derivations, not citations.** Where the opened sources cite Nathanson's ch. 9
without reproducing the proof (marked "N" below), the proof idea given is derived
here on paper. The brief that formalises the step re-derives it in its own WS0,
or opens a source that proves it. The adjoint-function argument for the constant
`2e^γ` (node C5) is likewise a derivation; no opened source proves it.

#### Stage A — Rosser's weights and the reduction (Brief 77, this brief)

- **A1** `rosserAdm D k S`: every `q ∈ S` at position `m = pos S q` (counted from
  the top) with `k + m` even satisfies `(∏_{r∈S, r>q} r)·q³ < D`. Then `λ⁻ = λ` at
  offset `k = 0` and `λ⁺` at `k = 1`, with `λ(S) = (−1)^{|S|}` on admissible `S` and
  `0` otherwise. This is [KT] (4.17)–(4.18). *Idea:* positions as in
  `FundamentalLemma.pos`.
- **A2** The insertion rule: for `p` above every element of `S`,
  `rosserAdm D k (insert p S) ↔ (k + 1 odd ∨ p³ < D) ∧ rosserAdm (D/p) (k + 1) S`.
  *Idea:* positions shift by one, and the product of the larger elements gains `p`.
- **A3** The recursion and the sign induction ([L] Lemma 4.3, PDF p. 15).
  `W(t + 1, k, D) = W(t, k, D) − 1_{t∈P, allowed} h(t)·W(t, k + 1, D/t)`, and for
  `0 ⩽ h ⩽ 1` on `P`: `W ⩽ E` at even `k`, `W ⩾ E` at odd `k`. *Idea:* the
  existing `FundamentalLemma.sieve_sign` induction, with the level carried along.
- **A4** The sandwich: `Σ_{S⊆P, ∏S∣n} λ⁻(S) ⩽ 1_{∀p∈P, p∤n} ⩽ Σ λ⁺(S)` for `n ⩾ 1`.
  *Idea:* A3 at `h = 1_{q∣n}`.
- **A5** `|λ±| ⩽ 1`. The support: `λ⁺(S) ≠ 0 ⇒ ∏S < D`, and `λ⁻(S) ≠ 0 ⇒ ∏S < D`
  when every prime of `P` is `< D` ([KT] (4.11)). *Idea:* the last tested position
  bounds the whole product.
- **A6** The reduction ([KT] (4.13)–(4.14)):
  `X·G⁻ − Σ_{S⊆P, ∏S<D}|r_S| ⩽ siftedSum a N P ⩽ X·G⁺ + Σ_{S⊆P, ∏S<D}|r_S|`,
  with `G± = Σ_S λ±(S)∏_{p∈S} δ(p)` and `a ⩾ 0`. *Idea:* sum A4 against `a`, swap
  the sums, use A5.

#### Stage B — the functions `f_n` (Brief 78)

- **B1** `h(s)` as in [BJS] (7), and `H(s) = ∫_s^∞ h(t − 1) dt`. *Lean:* finite
  integrals plus one tail `∫_3^∞ e^{−t}/t dt`, bounded by integration by parts.
- **B2** `f_n` by recursion on `n` ([BJS] (15)–(17), N Theorem 9.4):
  `f_1(s) = (3 − s)/s` on `[1, 3]` and `0` beyond; for `n ⩾ 2`,
  `f_n(s) = s^{−1}∫_{max(s, c_n)}^{n+2} f_{n−1}(t − 1) dt` with `c_n = 3` for odd and
  `c_n = 2` for even `n`. The upper limit `n + 2` is exact by B3, so every integral
  is over a bounded interval. Each `f_n` is continuous, nonnegative and
  nonincreasing on `[c_n − 2 + 1, ∞)`, proved in the same induction.
- **B3** Support: `f_n(t) = 0` for `t ⩾ n + 2` ([BJS] p. 7). *Idea:* induction; the
  integrand vanishes past `n + 1`.
- **B4** `h(s − 1) ⩽ (4e/3)h(s)` for `s ⩾ 2` ([BJS] Lemma 9, the worst `γ`).
- **B5** `H(s) ⩽ κ·s·h(s)` for `s ⩾ 2` with `κ = 0.9607` ([BJS] Lemma 10 at
  `s₀ = 2`, N Lemma 9.6), and the odd-case companion `H(3) ⩽ κ̃·s·h(s)` on `[1, 3]`
  with `κ̃ = 0.9214` ((26)). *Idea:* `α = e²H(2)/2 = 0.96068…` is the value at
  `s = 2`; split `s` into `[2, 3]`, `[3, 4]`, `[4, ∞)`.
- **B6** Decay: `f_n(s) ⩽ 2e²κ^{n−1}h(s)` (`n` odd, `s ⩾ 1`; `n` even, `s ⩾ 2`)
  ([BJS] Lemma 8, N Lemma 9.7). *Idea:* induction with B2 and B5.

#### Stage C — `F`, `f` and the constant (Briefs 79–80)

- **C1** `𝔽(s) = 1 + Σ_{n odd} f_n(s)` on `[1, ∞)` and `𝕗(s) = 1 − Σ_{n even} f_n(s)`
  on `[2, ∞)`, set to `0` on `(0, 2)`. These are absolutely convergent by B6, and
  continuous (uniform limits; mathlib `continuous_tsum`).
- **C2** The system in integral form. `s𝔽(s) = A` on `[1, 3]` with
  `A = 3 + 3Σ_{n odd ⩾3} f_n(3)`; `s𝔽(s) = A + ∫_3^s 𝕗(t − 1) dt` for `s ⩾ 3`;
  `s𝕗(s) = 2𝕗(2) + ∫_2^s 𝔽(t − 1) dt` for `s ⩾ 2`. *Idea:* termwise from B2;
  integration of a dominated series. *Corrected in Brief 79 (§36.1):* the middle
  identity first read `3A/3` for `A`.
- **C3** Limits: `|𝔽(s) − 1|, |𝕗(s) − 1| ⩽ Σ_{n⩾s−2} 2e²κ^{n−1}h(s) → 0`, faster than
  `s^{−2}` (B3, B6).
- **C4** `B := 𝕗(2) = 0`. *Idea (derivation, the adjoint for the difference):* with
  `Q = 𝔽 − 𝕗`, the system gives `(sQ(s))′ = −Q(s − 1)` for `s > 2`. So
  `Λ(s) = s(s − 1)Q(s) − ∫_{s−1}^s tQ(t) dt` has derivative
  `Q(s)(s·1 − (s + 1 − 1)) = 0`, and is constant on `(2, ∞)`. By C3,
  `s²Q(s) → 0`, so the constant is `0`. At `s = 2⁺`, `Q = A/t` on `[1, 2)` and
  `Q(2⁺) = A/2 − B`, so `0 = 2(A/2 − B) − ∫_1^2 t·(A/t) dt = −2B`. Elementary: FTC
  only.
- **C5** `A = 2e^γ`. *Idea (derivation, the adjoint for the sum):* `P = 𝔽 + 𝕗`
  satisfies `(sP(s))′ = P(s − 1)` for `s > 2` and `sP(s) = A` on `[1, 2)` (by C4).
  Put `φ(x) = exp(−Ein(x))` with `Ein(x) = ∫_0^x (1 − e^{−t})/t dt`, and
  `q(s) = ∫_0^∞ e^{−sx}φ(x) dx`. Then `(xφ)′ = e^{−x}φ`, which gives
  `sq′(s) = −q(s + 1)`. So `⟨P, q⟩(s) = sP(s)q(s) + ∫_{s−1}^s P(t)q(t + 1) dt` is
  constant for `s > 2`. As `s → ∞`, `sq(s) → φ(0) = 1` and `P → 2` (C3), so the
  constant is `2`. At `s = 2`, using `q(t + 1) = −tq′(t)`, the constant is
  `A·q(2) + A∫_1^2 q(t + 1)/t dt = A·q(1)`. Finally
  `q(1) = ∫_0^∞ e^{−x}φ = lim_{x→∞} xφ(x) = exp(−lim(Ein(x) − log x))`, and
  integrating by parts, `Ein(x) − log x = −e^{−x}log x − ∫_0^x e^{−t}log t dt → γ`
  by mathlib's `Real.eulerMascheroniConstant_eq_neg_integral_log`. So
  `A·e^{−γ} = 2`.
- **C6** Identification: `𝔽 = 2e^γ·sieveF0` on `[1, 5]` and `𝕗 = 2e^γ·sieveSmallF0`
  on `[2, 6]`. *Idea:* both satisfy the system with the same data (`A = 2e^γ`,
  `B = 0`; for the closed forms, `mul_sieveF0_of_mem`, `mul_sieveSmallF0_of_mem`,
  `hasDerivAt_mul_sieveF0`, `hasDerivAt_mul_sieveSmallF0`, Brief 73). The solution
  is determined by stepping: on `[2, 4]` from `[1, 3]`, then `[3, 5]`, `[4, 6]`. This
  also closes the uniqueness gap recorded in Brief 74 for these ranges.

#### Stage D — the main terms (Brief 81)

- **D1** The main-term identity ([L] (4.4)–(4.5); [BJS] Prop. 13, N Lemma 9.3):
  `G⁺ = V + Σ_{n odd} T_n` and `G⁻ = V − Σ_{n even} T_n`, with `T_n` the sum over
  the sets whose minimal failing index is `n`, as in [BJS] (28). *Idea:* A3's
  decomposition by the minimal failing index, at `h = δ`. These are finite sums.
- **D2** The recursion `T_n(D, z) = Σ_{p∈P, p<z, [n odd ⇒ p³<D]} δ(p)·T_{n−1}(D/p, p)`,
  and `T_1(D, z) = V(D^{1/3}) − V(z)` for `1 ⩽ s ⩽ 3`, `0` for `s > 3`
  (N (9.13); a telescoping sum, `δ(p)V(p) = V(p) − V(p⁺)`).
- **D3** Partial summation (N Lemma 9.8, stated in [B20] p. 9):
  `Σ_{w⩽p<z} δ(p)V(p)Φ(p) ⩽ (K − 1)V(z)Φ(z) − KV(z)∫_w^z Φ(u) d(log z/log u)` for
  `Φ` increasing, under `V(u)/V(z) ⩽ K log z/log u`. *Idea (derivation):* Abel
  summation against the telescoping `δ(p)V(p) = V(p) − V(p⁺)`, then the density
  bound on each partial product.
- **D4** The induction ([BJS] Lemma 11, with N Theorem 9.5): for `1 < K < 1 + ε`,
  `T_n(D, z) ⩽ V(z)(f_n(s) + ετ_n e²h(s))` for `s ⩾ 1` (`n` odd) and `s ⩾ 2`
  (`n` even). *Simplification for the project:* since only `ε → 0` matters, use one
  ratio for all `s`: `τ_n = τ_{n−1}(κ + (4e/3 + κ)ε) + c·κ^{n−2}`. This gives
  `Σ τ_n ⩽ C` uniformly for `ε ⩽ ε₀`, as long as `κ + (4e/3 + κ)ε₀ < 1`, so
  `ε₀ = 1/150` (ratio `0.99127`). *Corrected in Brief 78 (§35.1 item 2):* this
  line first read `ε₀ = 1/100`, where the ratio is `1.00655 > 1`; the ratio is
  below `1` exactly for `ε < 0.0393/4.58507 = 1/116.67`. The six `s₀`-ranges of
  [BJS] are needed only for sharp constants.
  The range checks: for `n` even, `z ⩽ D^{1/2}` makes `log(D/p)/log p ⩾ 1`; for `n`
  odd, `p³ < D` makes it `⩾ 2`.
- **D5** `G⁺ ⩽ V(𝔽(s) + Cε)` for `s ⩾ 1`, and `G⁻ ⩾ V(𝕗(s) − Cε)` for `s ⩾ 2`, with
  `C` absolute ([BJS] Prop. 13). *Idea:* D1, then D4 term by term.

#### Stage E — the assembly (Brief 82)

- **E1** Removing the small primes. For `Q₀ ⊆ P`, sift `a′(n) = a(n)·1_{(n, ∏Q₀) = 1}`
  by `P ∖ Q₀`. Then `siftedSum a N P = siftedSum a′ N (P ∖ Q₀)`,
  `r′_S = Σ_{T⊆Q₀}(−1)^{|T|} r_{S∪T}`, and
  `Σ_{∏S<D/∏Q₀}|r′_S| ⩽ Σ_{∏S′<D}|r_{S′}|` (the map `(S, T) ↦ S ∪ T` is injective).
  Also `X′V′ = X·V` with `X′ = X·∏_{Q₀}(1 − δ)`. *Idea:* inclusion–exclusion over
  `Q₀`; elementary.
- **E2** The dimension condition: with `Q₀ = P ∩ [1, w)`, `w = w(C, ε)`, (Ax2) gives
  `V(u)/V(z) ⩽ (1 + ε)log z/log u` on `P ∖ Q₀` for all `1 < u < z`. And
  `∏Q₀ ⩽ 4^w` (mathlib `primorial_le_4_pow`).
- **E3** The level: `D = y^u/∏Q₀`, `s_x = log D/log z → u`. Continuity of `𝔽`, `𝕗`
  (C1), the endpoint cases `u = 1` (sift only to `D`) and `u = 2` (`f(2) = 0`), and
  the remainder (Ax3) at any `A ⩾ 2` with `V ≫ 1/log y` (the audit's reductions 4–5).
- **E4** **`linearSieve_proved : linearSieve_obligation`**. After this the obligation
  is **proved**, and Chen's argument for `2p + 1` rests on `siegelWalfisz_obligation`
  alone.

#### The dependency graph

`A1 → A2 → A3 → A4 → A6 ← A5`; `A3 → D1`;
`B1 → B4, B5`; `B2 → B3 → B6 ← B5`; `B6 → C1 → C2 → C3`; `C2, C3 → C4 → C5`;
`C2, C4, C5 + ChenMargin → C6`;
`D1, D2, D3, B6 → D4 → D5`; `A6, D5, C6, E1, E2 → E3 → E4`.

**Nodes already in the library:**
- `FundamentalLemma.pos`, `adm_insert`, `W_succ`, `sieve_sign`: the template for
  A2–A3, with a fixed per-position threshold instead of Rosser's running product.
- `ChenMargin.sieveF0`, `sieveSmallF0`, `mul_sieveF0_of_mem`,
  `mul_sieveSmallF0_of_mem`, `hasDerivAt_mul_sieveF0` (`3 < s < 5`),
  `hasDerivAt_mul_sieveSmallF0` (`2 < s < 6`), `sieveF0_continuousOn`,
  `sieveSmallF0_continuousOn`: the target side of C6.
- `LinearSieve.siftedSum`, `divSum`, `sieveRemainder`, `sieveV`,
  `LinearSieveHyp`: A6 and E1–E4.
- `MertensTwoSided.prod_inv_one_sub_le`: used for the non-vacuity witness; not on
  the path.
- mathlib: `Real.eulerMascheroniConstant_eq_neg_integral_log` (C5),
  `primorial_le_4_pow` (E2), `Nat.primeFactors_prod`, `continuous_tsum`,
  `intervalIntegral.integral_hasDerivAt_right`.
- `FundamentalLemma` itself (Brief 72) is **not** on this path; see §34.1 item 4.

#### The analytic heart, resolved

- **The ranges.** The registration needs `F` only on `[1, 5]` and `f` on `[2, 6]`.
  The proof needs more:
  - the induction D4 uses `f_{n−1}` on `[s − 1, n + 1]` for every `n`, which is
    unbounded in `n`;
  - the constants `A` and `B` are fixed only by the behaviour at `s → ∞` (C4, C5).
- **The resolution: the second option, through the series.** The general solution
  on `[1, ∞)` is built as the series C1 of the compactly supported `f_n`. Each
  `f_n` lives on `[1, n + 2]` (B3), so no improper integral occurs before C5.
  Monotonicity and the limits come from the series (C3). On the registered ranges
  the series is matched to Brief 73's closed forms by stepping (C6). Closed forms
  on bounded ranges alone cannot work, because C4 and C5 need the limit at
  infinity. Truncation is not needed either: the tail of the series is bounded
  explicitly by B6.
- **Convergence.** All geometric decay comes from B5:
  - `f_n ⩽ 2e²κ^{n−1}h` with `κ = 0.9607` (B6), so `Σ_n f_n(s) ⩽ 2e²h(s)/(1 − κ) < 377h(s)`;
  - `τ_n` decays like `n(κ + (4e/3 + κ)ε)^n` (D4), so `Σ τ_n` is bounded uniformly
    for `ε ⩽ 1/150`.
  - *Corrected in Brief 78 (§35.1 item 2):* these two lines first read `< 51h(s)`
    (but `2e²/(1 − κ) = 376.0…`) and `ε ⩽ 1/100` (where the ratio exceeds `1`).
  - the only improper integrals are `∫_3^∞ e^{−t}/t dt` (B1) and those defining `q`
    (C5).

#### The dimension condition

The registered form `(1 + C/log y₁)·log y₂/log y₁` enters **through a `(1 + ε)`
form with excluded small primes**, as in [BJS] (4), not directly as in [KT]
(4.15):
- the primes of `P` below `w(C, ε)` are removed by E1, at the cost of the level
  `D/∏Q₀`;
- on the rest, (Ax2) gives the `(1 + ε)` condition (E2), which D3–D4 use with
  `K = 1 + ε`;
- since `∏Q₀ ⩽ 4^w` is fixed while `D → ∞`, the change of level costs only
  `s_x → u` (E3).

The direct form would need D4 with `K` depending on the scale, `1 + C/log p`. That
is possible, but every induction constant would then depend on the scale.

#### Risks (the steps most likely to stall in Lean, and how to split them)

1. **B5's numerics.** `H(s) ⩽ 0.9607·s·h(s)` needs `∫_3^∞ e^{−t}/t dt ⩽ 0.01306`
   and the monotonicity of an explicit function on `[2, 3]`. *Split:* one lemma per
   range `[2, 3]`, `[3, 4]`, `[4, ∞)`. Bound the tail by two integrations by parts,
   and check the monotonicity by the sign of the derivative.
2. **B2's recursive definition.** Integrability of `f_{n−1}` is needed to define
   `f_n`. *Split:* define with `intervalIntegral` (total, junk value if not
   integrable). Then prove continuity on the relevant ray, nonnegativity and
   monotonicity in one induction, and state the recursion as a theorem.
3. **C2's termwise integration of a series.** *Split:* uniform summability from B6
   first (Weierstrass M-test, `tendstoUniformly_tsum`), then
   `intervalIntegral.hasSum_integral_of_dominated_convergence`.
4. **C5's parametric improper integral `q`.** *Split:*
   - `φ` and `Ein`, and `xφ(x) → e^{−γ}`;
   - `q(1) = lim xφ`, with no parameter;
   - `sq(s) → 1`, by dominated convergence;
   - the constancy of `⟨P, q⟩` in integrated form, through Fubini rather than
     `q′`. That gives `⟨P, q⟩(s₂) − ⟨P, q⟩(s₁)` as a double integral that vanishes
     by `(xφ)′ = e^{−x}φ`.

   If this stalls, C5 can be proved by Laplace transforms instead, or deferred.
   The deliverable of Brief 80 would then be `A·e^{−γ} = 2` stated as a frozen
   intermediate, which needs no new hypothesis.
5. **D3 (Lemma 9.8).** The Stieltjes integral `d(log z/log u)`. *Split:* a discrete
   Abel summation over the primes of `P ∩ [w, z)`, then a separate comparison of
   the resulting sum with the integral by monotonicity of `Φ`.
6. **D4's case analysis.** The single-ratio simplification removes most cases. Keep
   `n` odd with `1 ⩽ s ⩽ 3` as its own lemma ([BJS] corrects Nathanson exactly
   there).
7. **E3's endpoints and the `x`-family bookkeeping.** *Split:* first a
   fixed-parameter theorem (finite `P`, explicit `D`, `ε`, `w`), then the `∀ η,
   eventually` family form as a separate lemma.

### §34.3 What is proved (WS2)

`lean/PsiQ2/SophieGermain/LowerBound/RosserWeights.lean` (namespace
`PsiQ2.RosserWeights`) formalises blueprint nodes A1–A6. Everything here is
unconditional, with no named hypothesis.

**The weights.**
- `rosserAdm D k m S` is admissibility at offset `k` with scale `m`: every `q ∈ S`
  whose position (from the top, `FundamentalLemma.pos`) makes `k + pos S q` even
  satisfies `m·(∏_{r∈S, r>q} r)·q³ < D`.
- `rosserLam D k S = (−1)^{|S|}` on admissible `S` (at `m = 1`), and `0` otherwise.
- `rosserLower = rosserLam D 0` is `λ⁻`, and `rosserUpper = rosserLam D 1` is `λ⁺`,
  exactly [KT] (4.17)–(4.18).
- Subsets of `P` stand for `d = ∏S`, as in `divSum` and `sieveRemainder`.
  `rosserWeight D k P d` is the same weight as a function of `d`, and
  `rosserWeight_prod` identifies the two views on sets of primes.
- The scale `m` replaces a division by `p` in the insertion rule
  `rosserAdm_insert`: putting `p` on top multiplies every running product by `p`.

**The recursion and the sign induction.**
- `rosserW_succ` is the recursion
  `W(t + 1, k, m) = W(t, k, m) − 1_{t∈P, allowed} h(t)·W(t, k + 1, m t)`.
- `rosserW_sign` is the sign pattern: for `0 ⩽ h ⩽ 1` on `P`, `W ⩽ E` at even offsets
  and `W ⩾ E` at odd offsets, for every level and scale. This is [L] Lemma 4.3,
  organised as `FundamentalLemma.sieve_sign`, whose position bookkeeping
  (`pos_insert_self`, `pos_insert_of_mem`, `below`, `E`) it reuses.

**Headline statements.** `P` is any finite set of primes, and `D` any real.
- `rosserLower_sandwich`: `Σ_{S∈P.powerset, ∏S ∣ n} λ⁻(S) ⩽ 1_{∀p∈P, p∤n}` for every
  `n`.
- `rosserUpper_sandwich`: `1_{∀p∈P, p∤n} ⩽ Σ_{S∈P.powerset, ∏S ∣ n} λ⁺(S)` for every
  `n`.
- `abs_rosserLam_le`: `|λ±(S)| ⩽ 1`.
- `rosserUpper_support`: if `1 < D` and `λ⁺(S) ≠ 0`, then `∏S < D`.
- `rosserLower_support`: if `1 < D`, every `p ∈ P` is `< D`, `S ⊆ P` and
  `λ⁻(S) ≠ 0`, then `∏S < D`.
  - Both rest on `rosserAdm_prod_lt`: the last tested position bounds the whole
    product.
- `siftedSum_le_rosser`: for `a ⩾ 0` on `[1, N]`, any `X` and `δ`, and `1 < D`,
  `siftedSum a N P ⩽ X·G⁺ + Σ_{S⊆P, ∏S<D} |sieveRemainder a N X δ S|`. Here
  `G± = rosserG D k δ P = Σ_{S⊆P} λ±(S)∏_{p∈S}δ(p)`.
- `siftedSum_ge_rosser`: the same hypotheses, with every `p ∈ P` below `D`, give
  `X·G⁻ − Σ_{S⊆P, ∏S<D} |sieveRemainder a N X δ S| ⩽ siftedSum a N P`.
- `rosserRem_le_axiom3`: the remainder sum at level `D` is at most the registered
  Axiom 3 sum (subsets with `∏S ⩽ E`) whenever `D ⩽ E`.
- `rosserUpper_trivial`, `rosserLower_trivial`, `rosserG_upper_trivial`: the trivial
  case. If `D ⩽ p` for every `p ∈ P`, then `λ⁺` lives on `S = ∅` and `G⁺ = 1`,
  while `λ⁻` lives on `|S| ⩽ 1`, that is on `d = 1` and the single primes.

**Differences from the spec's expected shapes** (the source governs):
- The support of `λ⁻` needs every prime of `P` to be `< D`, because `λ⁻(p) = −1` for
  every prime (§34.1 item 1). The lower reduction carries this hypothesis. In the
  linear sieve `P ⊆ [1, y]` and `D = y^u` with `u ⩾ 2` for the lower bound, so it
  holds.
- The trivial case leaves `d = 1` alone for `λ⁺`. For `λ⁻` it also leaves the single
  primes, for the same reason.
- The sandwich is stated over subsets `S ⊆ P` with `∏S ∣ n`, which is the
  `d ∣ (n, ∏P)` of the spec in the subset view.

**The sanity script** (evidence only, not a proof).
`scripts/rosser_sandwich_check.py` computes `λ±` independently, from the sorted
list of primes, for `P` the primes below 30 and every `n ⩽ 10⁴`:

| `D` | `|supp λ⁺|` | `|supp λ⁻|` | violations | upper exact at | lower exact at |
|---|---|---|---|---|---|
| 50 | 4 | 13 | 0 | 8241 | 6610 |
| 200 | 8 | 23 | 0 | 8908 | 8838 |
| 1000 | 16 | 40 | 0 | 9289 | 9589 |

The support (`λ± ≠ 0 ⇒ ∏S < D`) also holds on every subset.

### §34.4 The register (the §33.4 successor)

No obligation changes status in Brief 77.

- **`linearSieve_obligation`: open.** Its proof has begun. Stage A of the §34.2
  blueprint is machine-checked (the weights, the sandwich, the reduction to
  `G±`); stages B–E (Briefs 78–82, `docs/linear_sieve_plan.md`) remain.
- **`siegelWalfisz_obligation`: open,** unchanged. It is ineffective.
- Every other entry of §33.4 is unchanged. The `P₂` endpoint for `2p + 1` is still
  conditional on `linearSieve_obligation` and `siegelWalfisz_obligation`.

**Honesty frame.** The sandwich property of Rosser's weights and the reduction of
the sifted sum to `G±` are classical and elementary. They say nothing yet about
the size of `G±`, which is where the analytic content of the linear sieve lies.
Nothing here is new, and nothing here is about Sophie Germain primes. The Brun
survivor bound remains the project's only unconditional lower-bound result.

## §35 Brief 78 — the linear sieve, part 2: the functions `f_n`, their support and their geometric decay

Stage B of the §34.2 blueprint: `h`, `H`, the functions `f_n`, and the bounds
B4–B6. Everything is about explicit real functions. It is unconditional, and
no obligation changes status. The linear sieve is not yet proved.

### §35.1 Blueprint check (WS0)

Source: [BJS], arXiv 2207.09452v6, read in the PDF and the LaTeX source.
Pages are PDF pages. Formulas are transcribed exactly; prose is paraphrased.

**1. B1–B6 against [BJS].**
- **`h`, (7), p. 5** (inside Theorem 6). `h(s) = e^{−2}` for `1 ⩽ s ⩽ 2`,
  `e^{−s}` for `2 ⩽ s ⩽ 3`, and `3s^{−1}e^{−s}` for `s ⩾ 3`. A definition. It is
  continuous (the pieces agree at `2` and `3`) and positive. The Lean file
  uses the closed form `h(s) = e^{−max(s,2)}·3/max(s,3)`, which agrees on
  `[1, ∞)` and is `e^{−2}` on `(−∞, 1]`.
- **The `f_n`, (15)–(17), p. 6.** `sf_1(s) = 3 − s` for `1 ⩽ s ⩽ 3` and `0` for
  `s > 3` (15). If `n ⩾ 2` is even and `s ⩾ 2`, or `n ⩾ 3` is odd and `s ⩾ 3`,
  then `sf_n(s) = ∫_s^∞ f_{n−1}(t − 1) dt` (16). If `n` is odd and `1 ⩽ s ⩽ 3`,
  then `sf_n(s) = 3f_n(3) = ∫_3^∞ f_{n−1}(t − 1) dt` (17).
  - So the lower limits are `c_n = 2` for even `n` and `c_n = 3` for odd `n ⩾ 3`,
    with `sf_n(s) = ∫_{max(s, c_n)}^∞ f_{n−1}(t − 1) dt`, exactly B2.
  - The recursion is a definition. The statement that (13)–(14) define the
    same `F`, `f` as the system (8) is cited to Nathanson Theorem 9.4 (not
    opened). That is Briefs 79–80's business, not this brief's.
  - [BJS] does not define `f_n` for even `n` on `[1, 2)`. The Lean file uses the
    same formula there (`2f_n(2)/s`) and makes no claim about it.
- **The support** (B3), p. 8. Stated in passing ("`f_n(t) = 0` for `t ⩾ n + 2`"),
  with no proof. *Proof:* induction. `f_1` vanishes on `[3, ∞)`. If `f_{n−1}`
  vanishes on `[n + 1, ∞)`, then for `t ⩾ n + 2` the integrand `f_{n−1}(u − 1)`
  vanishes on `[t, ∞)`.
- **Monotonicity**, p. 8. Also stated in passing ("`f_n(s)` is decreasing in
  `s`"). *Proof:* `f_n(s) = s^{−1}·I(s)`, where `I(s) = ∫_{max(s,c_n)}^∞` of a
  nonnegative integrand is nonnegative and nonincreasing. So `f_n` is a
  product of two nonnegative nonincreasing functions on `(0, ∞)`.
- **(18), p. 6:** `f_n(s) ⩽ 2e²(c_n)^{n−1}h(s)` for `n` odd and `s ⩾ 1`, or `n` even
  and `s ⩾ 2`, with `c_1 = 1`.
- **Lemma 8, p. 7:** (18) holds with `c_n = 0.9607` for all `n ⩾ 2`. Cited to
  Nathanson Lemma 9.7. The remark after Lemma 10 (p. 9) says Nathanson's proof
  uses `H(s) ⩽ α·s·h(s)`. *Proof* (B6), by induction on `n`, with `κ = 0.9607`:
  - `n = 1`: `f_1(s) = (3 − s)/s ⩽ 2 = 2e²h(s)` on `[1, 2]`. On `[2, 3]`,
    `f_1(s) ⩽ 1/2 ⩽ 2e^{−1} ⩽ 2e^{2−s}` (`e ⩽ 4`). It is `0` beyond `3`.
  - Even `n`, `s ⩾ 2`: `sf_n(s) = ∫_s^∞ f_{n−1}(t − 1) ⩽ 2e²κ^{n−2}∫_s^∞ h(t − 1)`
    `= 2e²κ^{n−2}H(s) ⩽ 2e²κ^{n−1}s·h(s)`. The induction hypothesis applies
    since `t − 1 ⩾ 1` and `n − 1` is odd; the last step is B5.
  - Odd `n ⩾ 3`, `s ⩾ 3`: the same, with `t − 1 ⩾ 2` and `n − 1` even.
  - Odd `n ⩾ 3`, `1 ⩽ s ⩽ 3`: `sf_n(s) = ∫_3^∞ f_{n−1}(t − 1) ⩽ 2e²κ^{n−2}H(3)`
    `⩽ 2e²κ^{n−2}κ̃·s·h(s)`, by (26). Then `κ̃ ⩽ κ`.
- **Lemma 9, p. 8:** `γ₃ = 4e/3` and, for `2 ⩽ s₀ ⩽ 2.8`, `γ_{s₀} = e^{s₀−2}`.
  Then `h(s − 1) ⩽ γ_{s₀}h(s)` if `2 ⩽ s ⩽ s₀ + 0.2`, and `h(s − 1) ⩽ γ₃h(s)` if
  `s ⩾ 3` (24). Also `(3/s)h(2) ⩽ 3h(s)` for `1 ⩽ s ⩽ 3`. [BJS] says it "readily
  follows from the definition".
  - **The `γ₃` part is correct**, and it is B4 with `4e/3`. On `[3, 4]`,
    `h(s − 1)/h(s) = es/3 ⩽ 4e/3`. On `[4, ∞)`, it is `es/(s − 1) ⩽ 4e/3`. On
    `[2, 3]`, it is `e^{s−2} ⩽ e ⩽ 4e/3`, so B4 holds on all of `[2, ∞)`.
  - **The `γ_{s₀}` part fails as printed.** On `[2, 3]`,
    `h(s − 1)/h(s) = e^{s−2}`, which exceeds `e^{s₀−2}` on `(s₀, s₀ + 0.2]`. For
    example, `s₀ = 2` and `s = 2.2` give `e^{0.2} = 1.2214 > 1 = γ₂`. The value
    that works is `e^{s₀−1.8}`. This affects only [BJS]'s sharp constants
    `C₁`, `C₂`, and the project does not use them. The project's B4 uses the
    single constant `4e/3`. Recorded in `docs/corrections.md` (source notes).
- **Lemma 10, pp. 8–9:** `H(s) = ∫_s^∞ h(t − 1) dt` and `α = e²H(2)/2 = 0.96068…`
  (p. 8). With `κ₂ = 0.9607` and `κ₃ = 0.8349`, `H(s) ⩽ κ_{s₀}·s·h(s)` for `s ⩾ s₀`
  (25). With `κ̃ = 0.9214`, `H(3) ⩽ κ̃·s·h(s)` for `1 ⩽ s ⩽ 3` (26). **Proved in
  [BJS]**, with three steps sketched:
  - `s ⩾ 4`: by integration by parts, `H(s) ⩽ 0.81·s·h(s)`.
  - `3 ⩽ s ⩽ 4`: from `∫_3^∞ e^{−t}/t dt ⩽ 0.01305`, the function is maximised
    at `3`.
  - `2 ⩽ s ⩽ 3`: by "standard calculus arguments", `e^s H(s)/s` is decreasing.

  The project's proofs (B5):
  - `s ⩾ 4`: `H(s) = 3E₁(s − 1) ⩽ 3e^{1−s}/(s − 1) ⩽ e·e^{−s} ⩽ 3κe^{−s} = κ·s·h(s)`,
    since `e ⩽ 3κ = 2.8821`. No integration by parts is needed.
  - `3 ⩽ s ⩽ 4`: `H(s) = e^{1−s} − e^{−3} + 3E` with `E = E₁(3)`. This is
    `⩽ 3κe^{−s}` iff `e + e^s(3E − e^{−3}) ⩽ 3κ`. That holds since
    `3E < e^{−3}`, `e^s ⩾ e³`, and `e − 1 + 3Ee³ ⩽ 2.51`.
  - `2 ⩽ s ⩽ 3`: `H(s) = c − s·e^{−2}` with `c = 4e^{−2} − e^{−3} + 3E`, and
    `s·h(s) = se^{−s} ⩾ e^{−2}(4 − s)`, the tangent line at `2` of a convex
    function. Then `c − se^{−2} ⩽ κe^{−2}(4 − s)` reduces, since its right side
    minus its left side is increasing in `s`, to the case `s = 2`:
    `2e^{−2} − e^{−3} + 3E ⩽ 2κe^{−2}`. This is the tight step, with slack
    `4.57·10⁻⁶`.
  - The tangent inequality is `(2 − u)e^u ⩽ 2 + u` on `[0, 1]`, with `u = s − 2`.
    It follows from `e^u ⩽ 1 + u + u²/2 + (2/9)u³` (mathlib `Real.exp_bound`, at
    `n = 3`), since `(2 − u)(1 + u + u²/2 + 2u³/9) = 2 + u − u³/18 − 2u⁴/9`.
  - (26): `H(3) = H(2) − e^{−2} ⩽ (2κ − 1)e^{−2} = 0.9214·e^{−2} = κ̃e^{−2}`. On
    `[1, 2]`, `s·h(s) = se^{−2} ⩾ e^{−2}`. On `[2, 3]`, `s·h(s) = se^{−s} ⩾ 3e^{−3}`
    (`se^{−s}` decreases for `s ⩾ 1`), and `3e^{−3} ⩾ e^{−2}` since `e ⩽ 3`. So
    `κ̃ = 2κ − 1` exactly, and (26) follows from (25) at `s = 2`.

**2. The Stage-D ratio.**
- **[BJS]'s recursion** ((31), Lemma 11, pp. 10–11):
  - `τ_1 = 3`;
  - `τ_n = τ_{n−1}·max{ξ₂, ξ_{2.2}, …, ξ_{2.8}, ξ₃}` for even `n`, and
    `τ_n = τ_{n−1}·max{ξ₃, ξ̃}` for odd `n`;
  - here `ξ_{s₀} = κ_{s₀} + (γ_{s₀} + κ_{s₀})ε + 2γ_{s₀}c_{n−1}^{n−2}/τ_{n−1} + 2c_n^{n−1}/τ_{n−1}`
    and `ξ̃ = κ̃ + (5 + 4ε)ε + 6(1 + ε)c_{n−1}^{n−2}/τ_{n−1} + 2(2 + ε)c_n^{n−1}/τ_{n−1}`.
- So `τ_n = r·τ_{n−1} + b_n`, an affine recursion, with `b_n ≪ c^{n}` geometric.
  `Σ τ_n` converges iff the multiplicative part `r < 1`, and then
  `Σ τ_n ⩽ (τ_1 + Σ b_n)/(1 − r)`.
- **The §34.2 simplification** uses `γ_{s₀} ⩽ γ₃ = 4e/3` and `κ_{s₀} ⩽ κ₂ = κ`
  uniformly, so `r = κ + (4e/3 + κ)ε = 0.9607 + 4.58507ε`.
  - At `ε = 1/100`, `r = 1.00655 > 1`. **The reviewer's arithmetic is
    confirmed.** The blueprint's `ε₀ = 1/100` was wrong.
  - `r < 1` iff `ε < 0.0393/4.58507 = 0.0085713 = 1/116.67`.
  - At `ε = 1/150`, `r = 0.99127`. The odd-case multiplier there is
    `κ̃ + (5 + 4ε)ε = 0.95495`, also below `1`.
  - So the admissible range is **`ε ⩽ 1/150`**. §34.2 and
    `docs/linear_sieve_plan.md` are corrected accordingly. Stage E reaches any
    fixed `ε` by removing more small primes.
- **[BJS]'s own range `ε ⩽ 1/74`** (Lemma 12, p. 13) uses `γ₂ = 1`, giving
  `r = κ₂ + (γ₂ + κ₂)ε = 0.9607 + 1.9607ε`, which is `0.98720` at `1/74`.
  Two points:
  - With the corrected `γ₂ = e^{0.2}` (item 1), `r = 0.9607 + 2.1821ε`, which is
    `0.99019 < 1` at `1/74`. So convergence survives, with somewhat larger
    `C₁`, `C₂`.
  - Lemma 12 also uses `κ̃ + (5 + 4ε)ε ⩽ κ₂ + (γ₂ + κ₂)ε` "provided `ε ⩽ 1/74`".
    As printed, with `γ₂ = 1`, this fails at `1/74` (`0.98970 > 0.98720`). It
    holds for `ε ⩽ 1/78.6`. With `γ₂ = e^{0.2}` it holds at `1/74`
    (`0.98970 ⩽ 0.99019`). Either way both multipliers are below `1`, so [BJS]'s
    qualitative conclusion stands; only the printed constants are affected.
  - Neither point affects the project, whose Stage D uses its own single ratio
    with `4e/3`.
- **A second slip in §34.2**, also corrected: `Σ_n f_n ⩽ 2e²h/(1 − κ)` was
  written `< 51h(s)`. In fact `2e²/(1 − κ) = 376.0…`.

**3. Sanity computation** (`scripts/linear_sieve_fn_check.py`; evidence only).
The `f_n` for `n ⩽ 40` were computed by the trapezoid rule on a grid of step
`1/2000` over `[1, 43]`.

| Check | Result |
|---|---|
| B3 support (`f_n(t) = 0` for `t ⩾ n + 2`) | 0 violations |
| B5 `H(s)/(s·h(s))` at `s = 2, 2.5, 3, 4, 6, 10` | `0.96068311`, `0.93737469`, `0.83484435`, `0.71241747`, `0.46325550`, `0.27417122` |
| `E₁(3)`, `H(2)`, `2κh(2)` | `0.0130483811`, `0.2600286414`, `0.2600332132` |
| B6 `max f_n/(2e²κ^{n−1}h)` | `1.000000` (equality at `n = 1`, `s = 1`); `0.337212` over `2 ⩽ n ⩽ 40` |
| `max |𝔽 − 2e^γ·sieveF0|` on `[1, 5]` | `2.07·10⁻⁶` |
| `max |s𝔽(s) − 2e^γ|` on `[1, 3]` | `2.07·10⁻⁶` |
| `max |𝕗 − 2e^γ·sieveSmallF0|` on `[2, 6]` | `1.31·10⁻⁶` |
| `A = 3 + 3Σ_{n odd ⩾ 3} f_n(3)` | `3.5621428`, against `2e^γ = 3.5621448` |

The discrepancies are at the level of the grid error, so the series route
reaches the registered closed forms. Neither stop rule applies.

**The precision plan for B5 at `s = 2`.** The inequality is
`3E ⩽ e^{−3} − (2 − 2κ)e^{−2} = e^{−3} − 0.0786e^{−2} = 0.03914970…`, against
`3E = 0.03914514…`. It needs `E ⩽ 0.0130499`, which is `1.52·10⁻⁶` above
`E₁(3) = 0.01304838`. (The spec's suggested `E ⩽ 0.013049` would leave only
`6.2·10⁻⁷`.)
- The asymptotic series for `E₁` at `3` cannot reach this precision.
- Instead, `E` is bounded by splitting `[3, ∞)` into `[3, 4]`, `[4, 5]`, the unit
  intervals up to `11`, and `[11, ∞)`.
- On `[a, a + 1]`, `1/t` is bounded above by its alternating Taylor polynomial
  at `a` of even degree `m`. The exact identity is
  `Σ_{k⩽m} (−1)^k(t − a)^k/a^{k+1} = (1 − r^{m+1})/t` with `r = −(t − a)/a`.
- Each `∫_0^1 u^k e^{−u} du` is evaluated exactly as `k!(1 − e^{−1}Σ_{j⩽k} 1/j!)`.
- On `[11, ∞)`, `1/t ⩽ 1/11`.
- `e^{−1}` is enclosed by mathlib's nine-digit bounds for `e`.

### §35.2 The endpoints (WS1–WS2)

`lean/PsiQ2/SophieGermain/LowerBound/LinearSieveFn.lean`, namespace
`PsiQ2.LinearSieveFn`. It is unconditional: no declaration assumes a named
hypothesis. `κ = 9607/10000` and `κ̃ = 9214/10000` are exact rationals.

**WS1: `h`, `H` and B4–B5.**
- `hfn s = e^{−max(s,2)}·3/max(s,3)` is `h` of [BJS] (7). `hfn_of_le_two`,
  `hfn_of_mem` and `hfn_of_ge` give its three pieces. `hfn_continuous`,
  `hfn_pos` and `hfn_le_exp_neg` give continuity, positivity and `h(s) ⩽ e^{−s}`.
- `Hfn s = ∫_{s−1}^∞ h(u) du`, which is `∫_s^∞ h(t − 1) dt` after the
  substitution `u = t − 1`. `Etail = ∫_3^∞ e^{−u}/u du`.
- `Hfn_eq_of_le_three`: `H(s) = (3 − s)e^{−2} + (e^{−2} − e^{−3}) + 3E` for
  `s ⩽ 3`.
- **B4** `hfn_sub_one_le`: `h(s − 1) ⩽ (4e/3)·h(s)` for `s ⩾ 2`.
- **B5** `Hfn_le`: `H(s) ⩽ κ·s·h(s)` for `s ⩾ 2`.
- **(26)** `Hfn_three_le`: `H(3) ⩽ κ̃·s·h(s)` for `1 ⩽ s ⩽ 3`.

**The enclosures.** Everything numerical is closed by `norm_num`, `linarith`
or `nlinarith` against exact rationals. Nothing is evaluated by the compiler.
- `e`: mathlib's `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`
  (`2.7182818283 < e < 2.7182818286`). `exp_neg_one_mem` derives
  `0.36787944 ⩽ e^{−1} ⩽ 0.36787945` from them.
- `E₁(3)`: `three_Etail_le`, `3E ⩽ e^{−3} − 2(1 − κ)e^{−2}`.
  - `Etail_le_sum` splits `[3, ∞)` into eight unit intervals and the tail
    `[11, ∞)` (`tail_le`, `∫_{11}^∞ e^{−u}/u ⩽ e^{−11}/11`).
  - On each unit interval, `1/u ⩽ taylorInv a u`, the alternating Taylor
    polynomial of degree 8 at `a` (`inv_le_taylorInv`, from
    `taylorInv a u·u = 1 + ((u − a)/a)^9`, giving `piece_le`).
  - The moments `mom k = ∫_0^1 x^k e^{−x} dx` are exact: `mom_zero`, and
    `mom_succ` by integration by parts. `momPoly` writes them as polynomials in
    `e^{−1}`, and `mom_eq_momPoly` connects the two.
  - `Etail_poly_le` is the resulting inequality, a polynomial of degree 11 in
    `t = e^{−1}`. It is proved on `[0.36787944, 0.36787945]` by bounding each
    monomial `t^d` between the endpoint powers. The margin is `4.1·10⁻⁶`,
    against a total slack of `4.57·10⁻⁶`.
- The remaining enclosures: `e ⩽ 3κ = 2.8821` (`exp_one_le_kappa_mul_three`,
  used for `s ⩾ 3`) and the tangent bound `(4 − s)e^{−2} ⩽ se^{−s}` on `[2, 3]`
  (`tangent_le`, from `Real.exp_bound'` at `n = 3`).

**WS2: the `f_n`.**
- `fn n` is `f_n`:
  - `fn 0 = 0`;
  - `fn 1 s = max(3 − s, 0)/s`;
  - `fn (n+2) s = s⁻¹∫_{max(s, c_{n+2})}^{n+4} f_{n+1}(t − 1) dt`, with
    `cLow n = 3` for odd `n` and `2` for even `n`.
- `FnGood n` packages four properties, and `fnGood` proves them for all `n ⩾ 1` by
  one induction. The step goes through the clamped integrand
  `gClamp n t = f_{n+1}(max(t, 2) − 1)`, which is continuous on all of `ℝ`, and
  its primitive `Jfn`.
  - **B3** `fn_eq_zero`: `f_n(s) = 0` for `s ⩾ n + 2`.
  - `fn_nonneg`, `fn_continuousOn` and `fn_antitoneOn` give nonnegativity,
    continuity and antitonicity on `(0, ∞)`.
- `fn_recursion`: `s·f_{n+2}(s) = ∫_{max(s, c_{n+2})}^∞ f_{n+1}(t − 1) dt` for
  `s > 0`. This is [BJS] (16)–(17); for odd `n` and `s ⩽ 3` the lower limit is
  `3`.
- **B6** `fn_le_of_odd`: `f_n(s) ⩽ 2e²κ^{n−1}h(s)` for odd `n` and `s ⩾ 1`.
  `fn_le_of_even` gives the same for even `n ⩾ 2` and `s ⩾ 2`. Both come from
  `fn_decay`, an induction through B5 (`Hfn_max_le`, `integral_fn_le`).
- **The corollaries.** `fn_summable_and_tsum_le`: for `s ⩾ 2`, `Σ_{n⩾1} f_n(s)`
  converges, with sum at most `2e²h(s)/(1 − κ)`. `fn_odd_summable_and_tsum_le`:
  the same for `Σ_{n⩾0} f_{2n+1}(s)` at `s ⩾ 1`.

### §35.3 Differences from the expected shapes, and the register

- **`H` is written after the substitution `u = t − 1`**, as `∫_{s−1}^∞ h(u)`.
  The two are equal. The substituted form puts the improper integral directly
  on `h`, and the decay step shifts back with `integral_comp_sub_right`.
- **`h` is defined on all of `ℝ`**, as `e^{−2}` for `s ⩽ 2`. [BJS] defines it for
  `s ⩾ 1`; on `[1, ∞)` the two agree.
- **`f_n` for even `n` on `(0, 2)`** is given by the same formula,
  `2f_n(2)/s`. [BJS] leaves it undefined, and B6 makes no claim there.
- **The upper limit `n + 2`** replaces `∞` in the definition. `fn_recursion`
  recovers the form with `∫^∞`.
- **B5 for `s ⩾ 3`** follows from `h(u) ⩽ e^{−u}` and `e ⩽ 3κ` alone. [BJS] proves
  the sharper `κ₃ = 0.8349`, which the project does not need.
- **(26) follows from (25) at `s = 2`**: `κ̃ = 2κ − 1`, exactly [BJS]'s
  derivation.
- **κ is not loosened.** B5 and B6 hold with [BJS]'s `κ = 0.9607`.
- **The register** is unchanged. `linearSieve_obligation` and
  `siegelWalfisz_obligation` stay open, no obligation changes status, and the
  `P₂` endpoint for `2p + 1` is still conditional on both. This is the second
  stage (B1–B6) of the proof of the linear sieve. Stage C (`𝔽`, `𝕗` as series,
  and the constant `2e^γ`) is Briefs 79–80.

## §36 Brief 79 — the linear sieve, part 3: 𝔽 and 𝕗 as series, the integral system, the limits, and 𝕗(2) = 0

Stage C, nodes C1–C4, of the §34.2 blueprint. Everything is about explicit real
functions. It is unconditional, and no obligation changes status.

### §36.1 Sanity check and the form of the C4 proof (WS0)

**The C2 typo.** In §34.2, the identity for `s ⩾ 3` read `s𝔽(s) = 3A/3 + …`. It
is `s𝔽(s) = A + ∫_3^s 𝕗(t − 1) dt`, and it is corrected there with a note.

**Sanity computation** (`scripts/linear_sieve_fn_check.py`, extended; evidence
only). The `f_n` for `n ⩽ 40` were computed by the trapezoid rule on a grid of
step `1/2000`, with `𝕗 = 0` below `2`.

| Check | Result |
|---|---|
| `A = 3 + 3Σ_{n odd ⩾ 3} f_n(3)` | `3.5621428`, against `2e^γ = 3.5621448` (difference `−2.07·10⁻⁶`) |
| `𝕗(2) = 1 − Σ_{n even} f_n(2)` | `1.31·10⁻⁶` |
| `s𝔽(s) − A` at `s = 2.5` | `4·10⁻¹⁶` |
| `s𝔽(s) − A − ∫_3^s 𝕗(t − 1) dt` at `s = 3.5, 4.5, 6` | `4.9·10⁻⁷`, `9.1·10⁻⁷`, `1.04·10⁻⁶` |
| `s𝕗(s) − 2𝕗(2) − ∫_2^s 𝔽(t − 1) dt` at `s = 2.5, 3.5, 4.5, 6` | `≈ 4·10⁻¹⁵` at each |
| `𝔽(s) − 1` at `s = 4, 6, 8, 10` | `2.164·10⁻²`, `1.057·10⁻⁴`, `1.946·10⁻⁷`, `1.809·10⁻¹⁰` |
| `1 − 𝕗(s)` at `s = 4, 6, 8, 10` | `2.165·10⁻²`, `1.049·10⁻⁴`, `1.948·10⁻⁷`, `1.811·10⁻¹⁰` |
| `s²(𝔽 − 𝕗)(s)` at `s = 4, 6, 8, 10` | `0.693`, `7.6·10⁻³`, `2.5·10⁻⁵`, `3.6·10⁻⁸` |

All residuals are at the level of the grid error (`~2·10⁻⁶`, the same as the
discrepancy of Brief 78). The stop rule does not apply.

**The C4 proof, in the form to be formalised.** Write `Q = 𝔽 − 𝕗` and
`P(s) = sQ(s)`. The proof uses one derivative computation on the open ray
`(3, ∞)`, where every function involved is continuous, and evaluates at `s = 3`
instead of taking `s → 2⁺`.
1. *Clamped versions.* `𝔽` is continuous on `[1, ∞)` and `𝕗` on `[2, ∞)`. So
   `Pc(t) = P(max(t, 2))` is continuous on `ℝ`, and so is
   `Λ(s) = (s − 1)Pc(s) − ∫_{s−1}^s Pc(t) dt`.
   - For `s ⩾ 3` the integral only sees `t ⩾ 2`, so
     `Λ(s) = (s − 1)P(s) − ∫_{s−1}^s P(t) dt`.
2. *The derivative.* For `u ⩾ 3`, C2 gives
   `P(u) = R(u) := A − 2𝕗(2) + ∫_3^u 𝕗(t − 1) dt − ∫_2^u 𝔽(t − 1) dt`.
   - With the integrands clamped to be continuous, `R` is differentiable
     everywhere, with `R′(u) = 𝕗(u − 1) − 𝔽(u − 1) = −Q(u − 1)` for `u > 3`.
   - So `Pc` has derivative `−Q(s − 1)` at each `s > 3`, since `Pc = R` near `s`.
   - The integral term has derivative `Pc(s) − Pc(s − 1)`.
   - Hence `Λ′(s) = Pc(s) − (s − 1)Q(s − 1) − Pc(s) + Pc(s − 1) = 0`, because
     `Pc(s − 1) = (s − 1)Q(s − 1)` for `s − 1 ⩾ 2`.
3. *Constancy.* `Λ` is constant on the open, connected ray `(3, ∞)`, and by
   continuity on `[3, ∞)`.
4. *The constant is `0`.* For `t ⩾ 3`,
   `|Q(t)| ⩽ |𝔽 − 1| + |1 − 𝕗| ⩽ 4e²h(t)/(1 − κ)` and `h(t) = 3e^{−t}/t`. So
   `|P(t)| ⩽ Ke^{−t}` with `K = 12e²/(1 − κ)`. Then for `s ⩾ 4`,
   `|Λ(s)| ⩽ (s − 1)Ke^{−s} + Ke^{−(s−1)} → 0`. So `Λ(3) = 0`.
5. *The value at `3`.* On `[2, 3]`:
   - `t𝔽(t) = A`, and `t𝕗(t) = 2𝕗(2) + ∫_2^t A/(u − 1) du = 2𝕗(2) + A·log(t − 1)`;
   - so `P(t) = A − 2𝕗(2) − A·log(t − 1)`;
   - hence `P(3) = A − 2𝕗(2) − A log 2`, and
     `∫_2^3 P = A − 2𝕗(2) − A(2 log 2 − 1)`.
   - So `Λ(3) = 2P(3) − ∫_2^3 P = −2𝕗(2)`.
   - With step 4, `𝕗(2) = 0`.

This is the reviewer's argument (via the blueprint's `Λ`), with two changes:
the reference point is `3` instead of `2⁺`, and the limit at infinity uses the
explicit `e^{−s}` bound. Neither changes the mathematics. It is the builder's
own derivation (Brief 77), not a citation.

### §36.2 The endpoints (WS1–WS3)

All in `lean/PsiQ2/SophieGermain/LowerBound/LinearSieveFF.lean`, namespace
`PsiQ2.LinearSieveFF`, unconditional. `κ = 0.9607`, `h = hfn`, `f_n = fn` as in
Brief 78.

**C1.**
- `FF s = 1 + ∑' n, fn (2n+1) s`; `ff s = 1 − ∑' n, fn (2n+2) s` for `s ⩾ 2`, and
  `ff s = 0` for `s < 2` (`ff_of_ge`, `ff_of_lt`).
- Domination: `fn_odd_le_geom` (`f_{2n+1}(s) ⩽ 2κⁿ` for `s ⩾ 1`) and
  `fn_even_le_geom` (`f_{2n+2}(s) ⩽ 2κⁿ` for `s ⩾ 2`), from B6 and
  `h ⩽ e^{−2}` (`hfn_le_exp_neg_two`).
- `summable_fn_odd`, `summable_fn_even`; `FF_continuousOn : ContinuousOn FF (Ici 1)`,
  `ff_continuousOn : ContinuousOn ff (Ici 2)` (`continuousOn_tsum`, uniform in `s`).
- Bounds: `one_le_FF`, `ff_le_one`, and `abs_FF_sub_one_le` (`s ⩾ 1`),
  `abs_ff_sub_one_le` (`s ⩾ 2`): `|𝔽 − 1|, |𝕗 − 1| ⩽ 2e²h(s)/(1 − κ)`.

**C2.** `Aconst = 3·FF 3`, and `Aconst_eq : A = 3 + 3Σ_{n} f_{2n+3}(3)`.
- `mul_FF_eq_Aconst : 1 ⩽ s → s ⩽ 3 → s·FF s = A`.
- `mul_FF_eq_integral : 3 ⩽ s → s·FF s = A + ∫ t in 3..s, ff (t − 1)`.
- `mul_ff_eq_integral : 2 ⩽ s → s·ff s = 2·ff 2 + ∫ t in 2..s, FF (t − 1)`.
- The route: `s·f_{n+2}(s) = J_n(max(s, c_{n+2}))` (`mul_fn_odd_succ`,
  `mul_fn_even`), `J(x) = J(y) + ∫_x^y f_{n+1}(t − 1)` (`Jfn_sub`), and termwise
  integration (`hasSum_integral_geom`: dominated convergence with the bound
  `2κⁿ` on a compact interval).

**C3.** With `cDecay = 2e²/(1 − κ)`:
- `abs_FF_sub_one_le_exp`, `abs_ff_sub_one_le_exp`: for `s ⩾ 3`,
  `|𝔽(s) − 1|, |𝕗(s) − 1| ⩽ 3·cDecay·e^{−s}/s` (from `h(s) = 3e^{−s}/s`).
- `tendsto_sq_mul_FF_sub_one`, `tendsto_sq_mul_ff_sub_one`,
  `tendsto_sq_mul_FF_sub_ff`: `s²(𝔽 − 1)`, `s²(𝕗 − 1)`, `s²(𝔽 − 𝕗) → 0`.

**C4.** `ff_two_eq_zero : ff 2 = 0`, by §36.1:
- `Pc`, `FFc`, `ffc` are `P = s(𝔽 − 𝕗)`, `𝔽`, `𝕗` clamped to `[2, ∞)`, `[1, ∞)`,
  `[2, ∞)`, continuous on `ℝ`; `Phi` is a primitive of `Pc`, and
  `Lam s = (s − 1)·Pc s − (Phi s − Phi (s − 1))`.
- `Pc_eq_Rfun`: on `[3, ∞)`, `Pc` is the C2 expression `Rfun`, whose derivative is
  `𝕗(s − 1) − 𝔽(s − 1)`; so `Lam_hasDerivAt` (derivative `0` on `(3, ∞)`),
  `Lam_const` (constant on `[3, ∞)`, by continuity at `3`).
- `abs_Pc_le : |P(t)| ⩽ 6·cDecay·e^{−t}` for `t ⩾ 3`, so `abs_Lam_le` and
  `Lam_three_eq_zero`.
- `Pc_on_two_three : P(t) = A − 2𝕗(2) − A·log(t − 1)` on `[2, 3]`, so
  `Lam_three_eq : Λ(3) = −2𝕗(2)`.
- Corollaries: `mul_ff_eq_integral_of_two : 2 ⩽ s → s·ff s = ∫ t in 2..s, FF (t − 1)`,
  and `ff_continuousOn_Ioi : ContinuousOn ff (Ioi 0)`.

### §36.3 Differences from the expected shapes, and the register

- **The domination is uniform, `2κⁿ`,** not `2e²κ^{n−1}h(s)`: for continuity and
  termwise integration only a summable bound independent of `s` is needed, and
  `h ⩽ e^{−2}` gives one.
- **C3 is proved through `h(s) = 3e^{−s}/s`** for `s ⩾ 3`: `s²·|𝔽 − 1| ⩽ 3c·s·e^{−s}`.
  The sharper `κ^s`-type decay is not needed and is not proved.
- **`A` is defined as `3𝔽(3)`** and shown equal to `3 + 3Σ_{n odd ⩾ 3} f_n(3)`
  (`Aconst_eq`); `A = 2e^γ` is Brief 80 and is not claimed here.
- **`𝕗` is `0` on all of `(−∞, 2)`**, not only on `(0, 2)`; the clamped
  functions of C4 are auxiliary and do not enter the C1–C3 statements.
- **The register** is unchanged. `linearSieve_obligation` and
  `siegelWalfisz_obligation` stay open, no obligation changes status, and the
  `P₂` endpoint for `2p + 1` is still conditional on both. This is the third
  stage (C1–C4) of the proof of the linear sieve; the constant `2e^γ` is next.

## §37 Brief 80 — the linear sieve, part 4: the constant A = 2e^γ, and the match with the registered closed forms

Stage C, nodes C5–C6, of the §34.2 blueprint. Everything is about explicit real
functions. It is unconditional, and no obligation changes status. The derivation
is the builder's (Brief 77, node C5), checked by the reviewer; it is not a
citation.

### §37.1 The paper proof, with every passage justified (WS0)

Notation:
- `Ein(x) = ∫_0^x ε(t) dt`, where `ε(t) = (1 − e^{−t})/t` for `t ≠ 0` and `ε(0) = 1`;
- `φ(x) = exp(−Ein(x))`;
- `q(s) = ∫_{Ioi 0} e^{−sx}φ(x) dx` for `s > 0`;
- `P = 𝔽 + 𝕗` and `⟨P, q⟩(s) = sP(s)q(s) + ∫_{s−1}^s P(t)q(t + 1) dt`.

`𝔽`, `𝕗` and `A = 3𝔽(3)` are those of Brief 79 (§36).

| # | Passage | Justification to be formalised |
|---|---|---|
| J1 | `Ein` is defined and continuous on `ℝ`, with `Ein′(x) = ε(x)` everywhere | `ε` is the difference slope `dslope (t ↦ 1 − e^{−t}) 0`; it is continuous at `0` because `t ↦ 1 − e^{−t}` is differentiable there (derivative `1`), and at `t ≠ 0` as a quotient. FTC for the continuous integrand. |
| J2 | `0 ⩽ Ein(x) ⩽ x` for `x ⩾ 0`, so `e^{−x} ⩽ φ(x) ⩽ 1`; `φ` is continuous with `φ(0) = 1` | `0 ⩽ ε(t) ⩽ 1` for `t ⩾ 0`, from `1 − e^{−t} ∈ [0, t]` (`1 + u ⩽ e^u`); monotonicity of the integral; continuity of `exp`. |
| J3 | `e^{−sx}φ(x)` and `x·e^{−sx}φ(x)` are integrable on `Ioi 0` for `s > 0` | the integrands are continuous, with `0 ⩽ e^{−sx}φ ⩽ e^{−sx}` and `0 ⩽ x·e^{−sx}φ ⩽ x·e^{−sx} ⩽ (2/s)e^{−(s/2)x}` (from `sx/2 ⩽ e^{sx/2}`); `exp_neg_integrableOn_Ioi`. |
| J4 | `q` is differentiable at every `s > 0`, with `q′(s) = −∫ x·e^{−sx}φ` | differentiation under the integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) on the ball of radius `s/2`, with the bound `x·e^{−(s/2)x}`, integrable by J3. |
| J5 | `s·q′(s) = −q(s + 1)` for `s > 0` | integration by parts on `Ioi 0` (`integral_Ioi_mul_deriv_eq_deriv_mul`) with `u = e^{−sx}`, `v = xφ(x)`. `v′ = e^{−x}φ` everywhere, because `x·ε(x) = 1 − e^{−x}` for every `x` (J1). Boundary terms: `u·v` is continuous with value `0` at `0`; at `∞`, `0 ⩽ e^{−sx}xφ(x) ⩽ x·e^{−sx} → 0` (`tendsto_pow_mul_exp_neg_atTop_nhds_zero` at `sx`). Integrability of `u·v′ = e^{−(s+1)x}φ` and `u′·v = −s·x·e^{−sx}φ` from J3. |
| J6 | `1/(s + 1) ⩽ q(s) ⩽ 1/s`, so `0 < q(s)`; `q` is continuous on `Ioi 0` | `e^{−(s+1)x} ⩽ e^{−sx}φ ⩽ e^{−sx}` from J2, monotonicity of the integral, `∫_{Ioi 0} e^{−bx} = 1/b`; continuity from J4. |
| J7 | `⟨P, q⟩` is constant on `[2, ∞)` | FTC with derivatives. By Brief 79, `𝕗` is continuous on `(0, ∞)` and `0` on `(−∞, 2)`, hence continuous on all of `ℝ`, and `s𝔽(s) = A + ∫_3^s 𝕗(t − 1) dt` holds for **every** `s ⩾ 1` (for `s ⩽ 3` both sides are `A`, the integrand vanishing on `[s, 3]`). With `s𝕗(s) = ∫_2^s 𝔽(t − 1) dt` (`s ⩾ 2`, `𝔽` clamped below `1` to be continuous), `sP(s)` is, for `s ⩾ 2`, a function `G` differentiable everywhere with `G′(s) = 𝕗(s − 1) + 𝔽(s − 1) = P(s − 1)`. The integral term is `Ψ(s) − Ψ(s − 1)` for a primitive `Ψ` of a continuous clamped integrand equal to `P(t)q(t + 1)` for `t ⩾ 1`. The derivative of `G·q + Ψ − Ψ(· − 1)` at `s > 2` is `P(s − 1)q(s) + P(s)·s·q′(s) + P(s)q(s + 1) − P(s − 1)q(s) = 0` by J5. Constancy on `(2, ∞)` (`IsOpen.is_const_of_deriv_eq_zero`), then at `2` by continuity from the right. **`s = 3` needs no special treatment**: the kink of `𝔽` at `3` is absorbed by the unified integral form, whose integrand `𝕗(t − 1)` is continuous. |
| J8 | `s·q(s) → 1` as `s → ∞` | `s·q(s) = ∫_{Ioi 0} e^{−y}φ(y/s) dy` (`integral_comp_mul_left_Ioi`); dominated convergence along `atTop` with the bound `e^{−y}` and the pointwise limit `e^{−y}φ(0) = e^{−y}` (continuity of `φ` at `0`, J2); `∫_{Ioi 0} e^{−y} = 1`. |
| J9 | `P(s) → 2` | Brief 79's C3 bounds `|𝔽 − 1|, |𝕗 − 1| ⩽ 3c·e^{−s}/s` (`s ⩾ 3`), squeezed to `0`. |
| J10 | `∫_{s−1}^s P(t)q(t + 1) dt → 0` | `|P(t)| ⩽ 2 + 4/(1 − κ)` for `t ⩾ 2` (Brief 79's C1 bounds with `h ⩽ e^{−2}`) and `0 < q(t + 1) ⩽ 1/(t + 1) ⩽ 1/s` (J6), so the integral is at most `(2 + 4/(1 − κ))/s` (`norm_integral_le_of_norm_le_const`). |
| J11 | `⟨P, q⟩(2) = A·q(1)` | `P(t) = A/t` on `[1, 2]` (`t𝔽(t) = A`, and `𝕗 = 0` on `[1, 2]` by `ff_of_lt` and `ff_two_eq_zero`); by J5, `q` has derivative `−q(t + 1)/t` on `[1, 2]`, continuous there, so FTC gives `∫_1^2 (A/t)q(t + 1) dt = −A(q(2) − q(1))`; and `2P(2)q(2) = A·q(2)`. |
| J12 | `q(1) = lim_{X→∞} X·φ(X)` | `q(1) = ∫_{Ioi 0} e^{−x}φ`; FTC on `[0, X]` for `xφ(x)`, whose derivative is `e^{−x}φ` everywhere (J5) and which vanishes at `0`: `∫_0^X e^{−x}φ = X·φ(X)`; then `X → ∞` by `intervalIntegral_tendsto_integral_Ioi`, using J3. |
| J13 | for `x > 0`: `Ein(x) − log x = −e^{−x}·log x − ∫_0^x e^{−t} log t dt` | integration by parts on `[δ, x]` for `δ ∈ (0, x)` (`integral_mul_deriv_eq_deriv_mul`) with `u = 1 − e^{−t}`, `v = log t`: `∫_δ^x ε = (1 − e^{−x})log x − (1 − e^{−δ})log δ − ∫_δ^x e^{−t} log t`. Then `δ → 0⁺`: `∫_δ^x ε = Ein(x) − Ein(δ) → Ein(x)` (J1); `|(1 − e^{−δ})log δ| ⩽ |δ log δ| → 0` (`0 ⩽ 1 − e^{−δ} ⩽ δ`; `continuous_mul_log`); `∫_δ^x e^{−t} log t → ∫_0^x` because `e^{−t} log t` is interval integrable (`intervalIntegrable_log'` times a continuous function) and the primitive is continuous. |
| J14 | `Ein(x) − log x → γ` | by J13: `0 ⩽ e^{−x} log x ⩽ x·e^{−x} → 0` for `x ⩾ 1`; `∫_0^x log t·e^{−t} → ∫_{Ioi 0} log t·e^{−t}` by `intervalIntegral_tendsto_integral_Ioi`, the integrand being integrable on `Ioc 0 1` (`|log|` integrable, `e^{−t} ⩽ 1`) and on `Ioi 1` (`0 ⩽ log t ⩽ t`, J3); and `γ = −∫_{Ioi 0} log t·e^{−t}` (`Real.eulerMascheroniConstant_eq_neg_integral_log`). |
| J15 | `X·φ(X) → e^{−γ}`, so `q(1) = e^{−γ}` | `X·φ(X) = exp(log X − Ein(X))` for `X > 0`; continuity of `exp` and J14; uniqueness of limits with J12. |

**The conclusion.** By J7, J8–J10 and J11, `A·q(1) = lim ⟨P, q⟩ = 2`, so by
J15 `A·e^{−γ} = 2`, that is `A = 2e^γ` (C5). Then C6 follows on the closed
intervals in four steps:
1. `𝔽 = A/s = 2e^γ·F₀` on `[1, 3]`;
2. `𝕗 = 2e^γ·f₀` on `[2, 4]`, from `s𝕗(s) = ∫_2^s 𝔽(t − 1) dt` and step 1;
3. `𝔽 = 2e^γ·F₀` on `[3, 5]`, from `s𝔽(s) = A + ∫_3^s 𝕗(t − 1) dt`, step 2, and
   `sF₀(s) = 1 + ∫_3^s f₀(t − 1) dt`, by FTC (Brief 73's
   `hasDerivAt_mul_sieveF0` on the open interval, continuity on the closed one);
4. `𝕗 = 2e^γ·f₀` on `[2, 6]`, from `s𝕗(s) = ∫_2^s 𝔽(t − 1) dt`, steps 1 and 3,
   and `sf₀(s) = ∫_2^s F₀(t − 1) dt` (Brief 73's `hasDerivAt_mul_sieveSmallF0`).

Every passage closes on paper.

**Sanity computation** (`scripts/linear_sieve_fn_check.py`, extended; evidence
only; `Ein` by the trapezoid rule with step `1/2000` up to `80`, `q` by Simpson's
rule, and `P` from the truncated series of Brief 79):

| Check | Result |
|---|---|
| `q(1)` against `e^{−γ}` | `0.5614594819` against `0.5614594836` (difference `−1.6·10⁻⁹`) |
| `⟨P, q⟩(s)` at `s = 2, 2.5, 3, 5, 8` | `1.9999998`, `1.9999998`, `1.9999998`, `2.0000000`, `2.0000000` |
| `A·q(1)` | `1.9999988` (with the truncated `A`) |
| `s·q(s)` at `s = 10, 100, 1000` | `0.9126734`, `0.9901473`, `0.9990015` (in the substituted form of J8) |

### §37.2 The endpoints, by deliverable (WS1–WS5)

All in `lean/PsiQ2/SophieGermain/LowerBound/LinearSieveConst.lean`, namespace
`PsiQ2.LinearSieveConst`, unconditional, with no premises (the audit lists them in
`Audit/ObligationAuditBrief80.lean`, one list per deliverable). Definitions:
`einInt = dslope (t ↦ 1 − e^{−t}) 0`, `Ein x = ∫ t in 0..x, einInt t`,
`phiE x = exp (−Ein x)`, `qfun s = ∫ x in Ioi 0, exp (−s·x)·phiE x`, `Pfn = FF + ff`.

**Deliverable 1 (J1–J4, J6).** `Ein_hasDerivAt`, `Ein_continuous`; `Ein_nonneg`,
`Ein_le` (`0 ⩽ Ein x ⩽ x` for `x ⩾ 0`); `phiE_le_one`, `exp_neg_le_phiE`, `phiE_zero`,
`phiE_continuous`; `integrableOn_qInt`, `integrableOn_qDerivInt` (`s > 0`);
`qfun_hasDerivAt : 0 < s → HasDerivAt qfun (∫ x in Ioi 0, −(x·e^{−sx}·φ x)) s`;
`qfun_le : q(s) ⩽ 1/s`, `le_qfun : 1/(s + 1) ⩽ q(s)`, `qfun_pos`, `qfun_continuousOn`.

**Deliverable 2 (J5, J12, J13).**
- J5: `boundary_zero` (`e^{−sx}·xφ(x) → 0` as `x → 0⁺`), `boundary_atTop`
  (`→ 0` as `x → ∞`, `s > 0`), `qfun_succ_eq : q(s + 1) = s·∫ x·e^{−sx}φ`,
  `qfun_hasDerivAt_succ : HasDerivAt qfun (−q(s + 1)/s) s`, and
  `mul_deriv_qfun : 0 < s → s * deriv qfun s = −qfun (s + 1)`.
- J12: `integral_exp_neg_mul_phiE : ∫ x in 0..X, e^{−x}φ(x) = X·φ(X)` and
  `tendsto_mul_phiE_qfun_one : Tendsto (X ↦ X·φ X) atTop (𝓝 (q 1))`.
- J13: `integral_einInt_by_parts` (on `[δ, x]`), `boundary_log_zero`
  (`(1 − e^{−δ}) log δ → 0` as `δ → 0⁺`), and `Ein_sub_log_eq : 0 < x →
  Ein x − log x = −(e^{−x} log x) − ∫ t in 0..x, log t·e^{−t}`.

**Deliverable 3 (J14, J15).** `integrableOn_log_mul_exp_neg` (on `Ioi 0`);
`tendsto_Ein_sub_log : Tendsto (x ↦ Ein x − log x) atTop (𝓝 γ)`;
`tendsto_mul_phiE_exp : Tendsto (X ↦ X·φ X) atTop (𝓝 (e^{−γ}))`;
`qfun_one_eq : qfun 1 = exp (−γ)`.

**Deliverable 4 (the system for `P`, J7–J11).**
- `Pfn_eq_div : 1 ⩽ s → s ⩽ 2 → P(s) = A/s`;
  `mul_Pfn_eq_integral : 2 ⩽ s → s·P(s) = A + ∫ t in 2..s, P(t − 1)`.
- `Adj_eq : 2 ⩽ s → Adj s = s·P(s)·q(s) + ∫ t in (s − 1)..s, P(t)·q(t + 1)`;
  `Adj_const : 2 ⩽ s → Adj s = Adj 2` (J7).
- `tendsto_mul_qfun` (J8), `tendsto_Pfn` (J9), `tendsto_adj_integral` (J10),
  `tendsto_Adj : Tendsto Adj atTop (𝓝 2)`; `Adj_two_eq : Adj 2 = A·q(1)` (J11).
- `Aconst_eq_two_exp_eulerMascheroni : Aconst = 2 * Real.exp Real.eulerMascheroniConstant`.

**Deliverable 5.** `FF_eq_on_one_three`, `ff_eq_on_two_four`, `FF_eq_on_three_five`,
`ff_eq_on_four_six` (each `= Aconst·(closed form)`), from the FTC identities
`mul_sieveSmallF0_eq_integral` (`sf₀(s) = ∫_2^s F₀(t − 1)` on `[2, 6]`) and
`mul_sieveF0_eq_integral` (`sF₀(s) = 1 + ∫_3^s f₀(t − 1)` on `[3, 5]`); then
- `FF_eq_sieveF0 : 1 ⩽ s → s ⩽ 5 → FF s = 2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 s`;
- `ff_eq_sieveSmallF0 : 2 ⩽ s → s ⩽ 6 → ff s = 2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 s`.

### §37.3 Differences from the expected shapes, the treatment of `s = 3`, and the register

- **`s = 3` in J7.** No case split. Because `𝕗` is continuous on all of `ℝ`
  (`ff_continuous`: Brief 79's continuity on `(0, ∞)` plus `𝕗 = 0` below `2`),
  `s𝔽(s) = A + ∫_3^s 𝕗(t − 1) dt` holds for every `s ⩾ 1`
  (`mul_FF_eq_integral_of_one`), and `sP(s) = G(s) = A + ∫_2^s P(t − 1) dt` with a
  continuous integrand, differentiable everywhere. The kink of `𝔽` at `3` never
  appears.
- **Clamped auxiliaries.** As in Brief 79, `G`, `Ψ` and the adjoint integrand use
  integrands clamped to be continuous on `ℝ` (`PPc`, `adjInt`); `Adj_eq` recovers the
  stated form for `s ⩾ 2`.
- **The integrand of `Ein`** is the difference slope of `1 − e^{−t}` at `0`, which is
  `(1 − e^{−t})/t` off `0` and `1` at `0` (`einInt_of_ne`, `einInt_zero`).
- **J13** is proved by parts on `[δ, x]` and the limit `δ → 0⁺`, not by an improper
  integration by parts; mathlib's integrand order `log t·e^{−t}` is used throughout.
- **J6** is proved in the two-sided form `1/(s + 1) ⩽ q(s) ⩽ 1/s`.
- **Step 4 of C6** is proved on `[4, 6]` by the same argument as step 2, using `𝔽` on
  `[1, 5]`; `ff_eq_sieveSmallF0` combines steps 2 and 4.
- **The identification gap of Brief 74 is closed for the registered ranges.** §31.1
  item 6 recorded that the uniqueness of the solution of the delay-differential system
  was not formalised. `FF_eq_sieveF0` and `ff_eq_sieveSmallF0` now prove that the
  registered closed forms, times `2e^γ`, are equal to the series sieve functions on
  `[1, 5]` and `[2, 6]`. This is recorded only; it is not an obligation status change.
- **The register** is unchanged. `linearSieve_obligation` and
  `siegelWalfisz_obligation` stay open, no obligation changes status, and the `P₂`
  endpoint for `2p + 1` is still conditional on both. This is the fourth stage
  (C5–C6) of the proof of the linear sieve; the main terms are Brief 81.

## §38 Brief 81 — the linear sieve, part 5: the main terms `G±` against `V(z)·(𝔽 + Cε)` and `V(z)·(𝕗 − Cε)`

### §38.1 Paper derivations (WS0)

Sources, opened in Brief 77 (§34.1) and re-read for this brief:
- [L] Lichtman, arXiv 2109.02851, (4.3)–(4.5), PDF p. 16;
- [BJS] Bordignon–Johnston–Starichkova, arXiv 2207.09452v6, (28) p. 10, Lemma 11 and
  its proof pp. 10–13;
- [B20] arXiv 2007.08774, Lemma 7, PDF pp. 9–10 (Nathanson's Lemma 9.8, stated
  without proof).

Nathanson's ch. 9 is cited by these sources and was not opened. Every step below is
marked **from source** (with the page) or **derived here**; the derivations are
complete, and Lean checks them in WS1–WS4.

**Notation.**
- `P` is a finite set of primes and `δ : ℕ → ℝ` has `0 ⩽ δ(p) < 1` on `P`. For a
  finite set `B`, `δ(B) = ∏_{p∈B} δ(p)` and `∏B` is the product of its elements.
- `V(u) = ∏_{p∈P, p<u}(1 − δ(p))` for real `u`, with the **strict** inequality
  `p < u`. Then `V(p⁺) := V(p)(1 − δ(p))` is `V` just above the prime `p`, and for
  `a ⩽ u`, `V(u) = V(a)·∏_{p∈P, a⩽p<u}(1 − δ(p))` (the half-open interval `[a, u)`).
- `s = log D/log z` for real `D, z > 1`; `z₃ = D^{1/3}`, so `p³ < D ⟺ p < z₃`.
- `G_k^D(Q) = Σ_{S⊆Q} λ_k^D(S)δ(S)` is Brief 77's `rosserG D k δ Q`, where
  `λ_k^D(S) = (−1)^{|S|}` if `rosserAdm D k 1 S` and `0` otherwise. `G⁺ = G_1`,
  `G⁻ = G_0`. The positions are counted from the largest element (`pos`), and the
  position `m` is tested iff `k + m` is even.
- `κ = 0.9607`, `κ̃ = 0.9214`, `h`, `H`, `f_n` are those of Brief 78
  (`LinearSieveFn`); `thr(n) = 1` for odd and `2` for even `n`.

**1. D1, the main-term identity.** *Derived here*, following the decomposition of [L]
(4.3)–(4.4), p. 16 (stated there for a modified set of weights, without the proof of
the grouping).

*Definition of `T_n`.* A set `A = {p₁ > ⋯ > p_n}` of primes of `P` below `z` is
written `A = B ∪ {q}` with `q = p_n = min A` and `B = {p₁, …, p_{n−1}}`, all of whose
elements exceed `q`. The positions of the elements of `B` in `A` are their positions
in `B` (`q` lies below all of them), and the running product of an element of `B` is
the same in `A` and in `B`. The position of `q` is `n`, with running product `∏B`. So
`A` "fails first at position `n`" exactly when
- `rosserAdm D (n mod 2) 1 B` (every tested position `m < n`, `m ≡ n`, passes), and
- `(∏B)·q³ ⩾ D` (the tested position `n` fails).

Define, for `n ⩾ 1`,

`T_n(D, z) = Σ_{q∈P, q<z} Σ_{B ⊆ {p∈P : q<p<z}, |B|=n−1, rosserAdm D (n mod 2) 1 B, (∏B)q³ ⩾ D} δ(q)δ(B)V(q).`

This is [BJS] (28) (p. 10): `y_m = (D/(p₁⋯p_m))^{1/2}`, and `p_m < y_m ⟺
p₁⋯p_{m−1}p_m³ < D`.

*The general weighted sum.* For finite sets `R, Q` of positive integers, a level
`D`, an offset `k` and weights `w : ℕ → ℝ`, put

`Ψ_R(Q, D, k, w) = Σ_{q∈Q} Σ_{B ⊆ {p∈Q : p>q}, rosserAdm D k 1 B, (∏B)q³ ⩾ D} w(|B|)·δ(q)δ(B)·V_R(q),`

where `V_R` is `V` for the set `R`. Then `T_n(D, z) = Ψ_P(P_{<z}, D, n mod 2, 1_{·+1=n})`.

*Two facts about admissibility* (Brief 77's insertion rule `rosserAdm_insert`, plus
scaling). For `a` above every element of `S`, and `a > 0`:
- `rosserAdm D k 1 (S ∪ {a}) ⟺ allowed_k^D(a) ∧ rosserAdm (D/a) (k+1) 1 S`, where
  `allowed_k^D(a)` means "`k + 1` even ⟹ `a³ < D`";
- `rosserAdm D k m S ⟺ rosserAdm (D/m) k 1 S` for `m > 0` (divide each tested
  inequality by `m`), and `rosserAdm D k m S ⟺ rosserAdm D (k mod 2) m S`.

*Insertion lemmas.* Let `a` exceed every element of `Q`.
- (G) `G_k^D(Q ∪ {a}) = G_k^D(Q) − 1[allowed_k^D(a)]·δ(a)·G_{k+1}^{D/a}(Q)`. The
  subsets of `Q ∪ {a}` not containing `a` give `G_k^D(Q)`. Those containing `a` are
  `S ∪ {a}` with `S ⊆ Q`, and `λ_k^D(S ∪ {a}) = −1[allowed]·λ_{k+1}^{D/a}(S)` by the
  two facts.
- (Ψ) `Ψ_R(Q ∪ {a}, D, k, w) = Ψ_R(Q, D, k, w) + 1[a³ ⩾ D]·w(0)·δ(a)V_R(a)
  + 1[allowed_k^D(a)]·δ(a)·Ψ_R(Q, D/a, k+1, w(· + 1))`.
  - The outer index `q = a` admits only `B = ∅` (nothing in `Q ∪ {a}` exceeds `a`):
    the second term.
  - For `q ∈ Q`, the sets `B ⊆ {p ∈ Q∪{a} : p > q}` either avoid `a` (the first term)
    or are `B′ ∪ {a}`. For those, admissibility splits by the first fact, the failing
    condition `a(∏B′)q³ ⩾ D ⟺ (∏B′)q³ ⩾ D/a`, `δ(B′ ∪ {a}) = δ(a)δ(B′)` and
    `|B′ ∪ {a}| = |B′| + 1`: the third term.

*The identity.* With `w_k(c) = (−1)^{c+1}·1[k + c + 1 even]`, for every finite set
`Q` of positive integers, every `D` and every `k`:

`G_k^D(Q) = ∏_{p∈Q}(1 − δ(p)) − Ψ_Q(Q, D, k, w_k).`

*Proof:* induction on `Q`, adding its largest element `a` (`Finset.induction_on_max`),
for all `D, k` at once.
- `Q = ∅`: `1 = 1 − 0`.
- Step. `V_{Q∪{a}}(a) = ∏_Q(1 − δ)` and `V_{Q∪{a}}(q) = V_Q(q)` for `q ∈ Q`. Also
  `w_k(0) = −1[k odd]` and `w_k(c + 1) = −w_{k+1}(c)`. By (Ψ),
  `Ψ_{Q∪{a}}(Q∪{a}, D, k, w_k) = Ψ_Q(Q, D, k, w_k) − 1[a³⩾D ∧ k odd]δ(a)∏_Q(1−δ)
  − 1[allowed]δ(a)Ψ_Q(Q, D/a, k+1, w_{k+1})`.
  By (G) and the induction hypothesis (at `(D, k)` and at `(D/a, k+1)`), both sides
  of the identity for `Q ∪ {a}` agree, because
  `1[allowed_k^D(a)] = 1 − 1[k odd ∧ a³ ⩾ D]`.

*Grading.* `Ψ` is linear in `w`, and `|B| < |Q|`, so
`Ψ_Q(Q, D, k, w) = Σ_{c<|Q|} w(c)·Ψ_Q(Q, D, k, 1_{·=c})`, and
`Ψ_Q(Q, D, k, 1_{·=c}) = T_{c+1}` when `k ≡ c + 1 (mod 2)`. Since `w_1(c) = −1[c even]`
and `w_0(c) = 1[c odd]`, for `P` below `z`:

**`G⁺ = V(z) + Σ_{n odd} T_n(D, z)` and `G⁻ = V(z) − Σ_{n even ⩾ 2} T_n(D, z)`,**

finite sums (`n ⩽ |P|`). In Lean: the sums over `m < |P|` of `T_{2m+1}` and `T_{2m+2}`.

**2. D2, the recursion and `T₁`.** *Derived here* (cited by [BJS] to Nathanson (9.13),
not opened).

*The recursion.* For `n ⩾ 1`,

`T_{n+1}(D, z) = Σ_{p∈P, p<z, [n+1 odd ⟹ p³ < D]} δ(p)·T_n(D/p, p).`

The recursion removes the **largest** prime `p = p₁` of `A`. What remains lies below
`p` at level `D/p`, and the parities of the positions shift by one. The brief's phrase
"by removing the smallest prime of `S`" is read as the largest: the smallest prime of
`A` carries the failing condition and cannot be removed this way. *Proof:* induction
on `Q = P_{<z}`, adding its largest element `a`, with (Ψ) at `w = 1_{·+1=n+1}`.
- `w(0) = 0` since `n ⩾ 1`, and `w(· + 1) = 1_{·+1=n}`.
- `allowed_{(n+1) mod 2}^D(a)` is "`n + 1` odd ⟹ `a³ < D`", and
  `(n+1) mod 2 + 1 ≡ n`.
- So `T_{n+1}` over `Q ∪ {a}` gains exactly the term `p = a` of the right side. The
  other terms are unchanged, since `{p ∈ Q ∪ {a} : p < p′} = {p ∈ Q : p < p′}` for
  `p′ ∈ Q`.

*`T₁`.* `n = 1` forces `B = ∅`, so `T₁(D, z) = Σ_{p∈P, p<z, p³⩾D} δ(p)V(p)
= Σ_{p∈P, z₃⩽p<z} δ(p)V(p)`.

*The telescoping.* For `a ⩽ b`, `Σ_{p∈P, a⩽p<b} δ(p)V(p) = V(a) − V(b)`. Proof:
`V(p) = V(a)∏_{q∈P, a⩽q<p}(1 − δ(q))` and mathlib's
`∏_{i∈S}(1 − x_i) = 1 − Σ_{i∈S} x_i ∏_{j∈S, j<i}(1 − x_j)` (`Finset.prod_one_sub_ordered`),
with `S = P ∩ [a, b)`. Hence

**`T₁(D, z) = V(D^{1/3}) − V(z)` for `1 ⩽ s ⩽ 3`, and `T₁(D, z) = 0` for `s > 3`**

(`s ⩽ 3 ⟺ z₃ ⩽ z`; for `s > 3` the range `[z₃, z)` is empty). The convention
`V(u) = ∏_{p<u}` makes the interval half-open, `[a, b)`, and is the one fixed
throughout.

**3. D3, partial summation.** *Derived here*; the statement is [B20] Lemma 7,
pp. 9–10 (Nathanson Lemma 9.8), stated there without proof.

*Statement.* Let `1 < w ⩽ z` and `K ⩾ 1`, and let the dimension condition hold:
`V(u) ⩽ K·(log z/log u)·V(z)` for `1 < u < z` (at `u = z` it is `V(z) ⩽ KV(z)`,
automatic). Let `Φ` be nondecreasing on `[w, z]` with `Φ(w) ⩾ 0`. Then

`Σ_{p∈P, w⩽p<z} δ(p)V(p)Φ(p) ⩽ (K − 1)V(z)Φ(z) + K·V(z)·∫_w^z Φ(u)·log z/(u (log u)²) du.`

*The Stieltjes integral.* With `L(u) = log z/log u`, `dL = −log z/(u(log u)²) du`, so
the printed `−∫_w^z Φ(u) d(log z/log u)` is exactly the Lebesgue integral above with
the explicit positive density `log z/(u(log u)²)` on `(1, ∞)`. The proof uses the
integral only through:
- (J) for `w ⩽ a ⩽ b ⩽ z`, `∫_a^b Φ·(−L′) ⩾ Φ(a)·(L(a) − L(b))`, by monotonicity of
  `Φ` and the FTC `∫_a^b (−L′) = L(a) − L(b)`;
- additivity over adjacent intervals.

So the core lemma is stated for any function `J` with `J(a) − J(b) ⩾ Φ(a)(L(a) − L(b))`,
with `J(w) − J(z)` in place of the integral, and is used again in D4 with `J` written
in the variable `t = log D/log u`.

*Hypotheses, compared with [B20].*
- `Φ` monotone suffices; continuity is not used (a monotone function is integrable on
  a compact interval).
- **`Φ(w) ⩾ 0` is needed**, and [B20] does not state it. With `Φ ≡ −1` the inequality
  reduces to `V(w) ⩾ KL(w)V(z)`, which contradicts the dimension condition unless it
  is an equality. In every application `Φ ⩾ 0`.

*Proof.* Write `S(t) = Σ_{p∈P, t⩽p<z} δ(p)V(p)Φ(p)`. Claim, for `w ⩽ t ⩽ z`:

`S(t) ⩽ V(t)Φ(t) − KV(z)L(t)Φ(t) + (K − 1)V(z)Φ(z) + KV(z)(J(t) − J(z)).`

The proof is by induction on the number of primes of `P` in `[t, z)`.
- *None.* `S(t) = 0` and `V(t) = V(z)`. By (J), `J(t) − J(z) ⩾ Φ(t)(L(t) − 1)`. The
  right side is then `⩾ (K − 1)V(z)(Φ(z) − Φ(t)) ⩾ 0`.
- *Step.* Let `q` be the least prime of `P` in `[t, z)`, and `t′ = min(q + 1, z)`.
  - The primes of `P` in `[t′, z)` are those in `[t, z)` other than `q` (they are
    integers).
  - `S(t) = δ(q)V(q)Φ(q) + S(t′)`, `V(t) = V(q)` and `V(t′) = (1 − δ(q))V(q)`.
  - With the induction hypothesis at `t′`, (J) on `[t, q]` and on `[q, t′]`, the
    right side minus the left side is at least
    `(KV(z)L(q) − V(q))(Φ(q) − Φ(t)) + (KV(z)L(t′) − V(t′))(Φ(t′) − Φ(q))`.
  - Both products are `⩾ 0`, by the dimension condition at `q` and at `t′` (`t′ ⩽ z`)
    and by monotonicity.
- *The endpoint.* At `t = w`, `V(w)Φ(w) − KV(z)L(w)Φ(w) ⩽ 0` by the dimension
  condition at `w` and `Φ(w) ⩾ 0`. That leaves the statement.

The endpoint terms are thus `(K − 1)V(z)Φ(z)` at `z`, and at `w` a term that is
dropped (it is `⩽ 0`).

**4. D4, the induction, with the single ratio.** *Derived here*, following the
structure of [BJS] Lemma 11 (pp. 10–13) with the project's simplification (§34.2,
§35.1 item 2).

*Constants.* `K = 1 + ε` with `0 ⩽ ε ⩽ 1/150`; `ρ = 0.9913`; `c = 10`; `τ₁ = 3` and
`τ_n = ρτ_{n−1} + 10κ^{n−2}` for `n ⩾ 2`. These are independent of `ε`. The ratio
`r(ε) = κ + (4e/3 + κ)ε ⩽ 0.9607 + 4.58508/150 = 0.99126717 ⩽ ρ`, using `e ⩽ 2.7182819`.

*Claim.* Assume the dimension condition `V(u) ⩽ (1 + ε)(log v/log u)V(v)` for all
`1 < u ⩽ v`. Then for `n ⩾ 1` and all `D, z > 1` with `s = log D/log z ⩾ thr(n)`:

`T_n(D, z) ⩽ V(z)·(f_n(s) + ε·τ_n·e²·h(s)).`

The condition is for all pairs `u ⩽ v`, since the induction uses it with `v = p < z`.

*`n = 1`* ([BJS] p. 11 gives this case).
- If `s > 3`, then `T₁ = 0 ⩽` the right side.
- If `1 ⩽ s ⩽ 3`, then `T₁ = V(z₃) − V(z)`, and the dimension condition at
  `u = z₃ ⩽ z` gives `V(z₃) ⩽ (1 + ε)(3/s)V(z)`, since `log z/log z₃ = 3/s`. So
  `T₁/V(z) ⩽ (3 − s)/s + 3ε/s = f₁(s) + 3ε/s`.
- And `3/s ⩽ 3e²h(s)` because `e^{−2} ⩽ s·h(s)` on `[1, 3]` (Brief 78,
  `exp_neg_two_le_mul_hfn`). This gives `τ₁ = 3`.

*The step, `n ⩾ 2`.* Assume the claim for `n − 1`. Put
`φ(t) = f_{n−1}(t − 1) + ετ_{n−1}e²h(t − 1)`, `λ(u) = log D/log u` and
`Φ(u) = φ(λ(u))`, so `Φ(p) = f_{n−1}(s_p) + ετ_{n−1}e²h(s_p)` with
`s_p = log(D/p)/log p = λ(p) − 1`.

*Range checks.*
- `n` even (`n − 1` odd, `thr = 1`), at any `z′` with `s′ = λ(z′) ⩾ 2`: `p < z′`
  gives `log D ⩾ 2log z′ > 2log p`, so `s_p > 1`.
- `n` odd (`n − 1` even, `thr = 2`): the recursion keeps only `p³ < D`, so
  `log D > 3 log p` and `s_p > 2`.

So D2 and the induction hypothesis give
`T_n(D, z′) ⩽ Σ_{p∈P, p<z′, [n odd ⟹ p³<D]} δ(p)V(p)Φ(p)`.

*Monotonicity of `Φ`.* `λ` is decreasing on `(1, ∞)` (`log D > 0`), and `f_{n−1}`
(Brief 78, antitone on `(0, ∞)`; here `t − 1 ⩾ s′ − 1 ⩾ 1`) and `h` (antitone on
`ℝ`) are nonincreasing. So `Φ` is nondecreasing on `[2, z′]`, and `Φ ⩾ 0`.

*(★), the bound at a scale `z′` where every prime below `z′` qualifies* (`s′ ⩾ 2`
for even `n`, `s′ ⩾ 3` for odd `n`; then `p < z′ ⩽ D^{1/3}` gives `p³ < D`):
- Apply the core of D3 with `w = 2` (primes are `⩾ 2`; if `z′ ⩽ 2` the sum is empty)
  and `J(u) = (1/s′)∫_{s′}^{λ(u)} φ(t) dt`.
  - `L(u) = log z′/log u = λ(u)/s′`, so (J) holds: `φ` is nonincreasing on
    `[λ(b), λ(a)] ⊆ [s′, ∞)`, hence `∫_{λ(b)}^{λ(a)} φ ⩾ φ(λ(a))(λ(a) − λ(b))`.
  - `J(z′) = 0`.
  - This **is the substitution `t = log D/log u`**: `∫_w^{z′} Φ(u)(−L′(u)) du =
    (1/s′)∫_{s′}^{λ(w)} φ(t) dt`. Using it as the definition of `J` avoids a change
    of variables in Lean.
- `∫_{s′}^{λ(2)} φ ⩽ ∫_{s′}^∞ φ = s′f_n(s′) + ετ_{n−1}e²H(s′)`, by the recursion of
  Brief 78 (`fn_recursion`, lower limit `max(s′, c_n) = s′`) and the definition of
  `H`.
- Hence

  `T_n(D, z′)/V(z′) ⩽ ε(f_{n−1}(s′ − 1) + ετ_{n−1}e²h(s′ − 1)) + (1 + ε)(f_n(s′) + ετ_{n−1}e²H(s′)/s′).   (★)`

*Case (a): `n` even with `s ⩾ 2`, or `n` odd with `s ⩾ 3`.* Apply (★) at `z′ = z` and
bound:
- `f_{n−1}(s − 1) ⩽ 2e²κ^{n−2}h(s − 1)` (B6 at `s − 1 ⩾ thr(n − 1)`);
- `h(s − 1) ⩽ (4e/3)h(s)` (B4, `s ⩾ 2`);
- `H(s) ⩽ κ·s·h(s)` (B5, `s ⩾ 2`);
- `εf_n(s) ⩽ ε·2e²κ^{n−1}h(s)` (B6).

The coefficient of `εe²h(s)` is then
`τ_{n−1}(κ + (4e/3 + κ)ε) + κ^{n−2}(8e/3 + 2κ) ⩽ ρτ_{n−1} + 10κ^{n−2} = τ_n`, since
`8e/3 + 2κ ⩽ 9.1702`.

*Case (b): `n ⩾ 3` odd, `1 ⩽ s ⩽ 3`* ([BJS] p. 12 notes that Nathanson errs here).
- Every `p` in the recursion has `p < z₃ ⩽ z`, so `T_n(D, z) = T_n(D, z₃)` (D2 at both
  scales).
- Apply (★) at `z′ = z₃`, where `s′ = 3`, and `V(z₃) ⩽ (1 + ε)(3/s)V(z)`.
- `(3/s)f_n(3) = f_n(s)` (`fn_recursion` at `s` and at `3`: both lower limits are
  `3`).
- `(3/s)h(2) ⩽ 3h(s)` (`e^{−2} ⩽ s·h(s)`), `f_{n−1}(2) ⩽ 2e²κ^{n−2}h(2)` (B6), and
  `H(3) ⩽ κ̃·s·h(s)` on `[1, 3]` (Brief 78, `Hfn_three_le`).
- The coefficient of `εe²h(s)` is
  `τ_{n−1}(3ε(1 + ε) + (1 + ε)²κ̃) + κ^{n−2}(6(1 + ε) + 2(2 + ε)κ)`.
- At `ε = 1/150` the multiplier is `0.95386 ⩽ ρ`, and it is increasing in `ε`. The
  constant is `9.8956 ⩽ 10`. So the claim holds with the same `τ_n`.

*The bound on `Σ τ_n`.* `Σ_{n=1}^{N+1} τ_n = 3 + ρΣ_{n=1}^{N} τ_n + 10Σ_{j<N}κ^j`,
and `τ_n ⩾ 0`, so `(1 − ρ)Σ_{n⩽N+1} τ_n ⩽ 3 + 10/(1 − κ)`. Hence

**`Σ_n τ_n ⩽ C_τ := (3 + 10/(1 − κ))/(1 − ρ) = 1011790000/34191 = 29592.3… ⩽ 29600`.**

**5. D5, the conclusion.** *Derived here*, from D1 and D4; the statement is [BJS]
Prop. 13 with the project's constants. Brief 78 gives `h ⩽ e^{−2}` everywhere, so
`e²h ⩽ 1`. For `P` below `z`, `s ⩾ 1`:

`G⁺ = V(z) + Σ_{n odd} T_n ⩽ V(z)(1 + Σ_{n odd} f_n(s) + εΣ τ_n) ⩽ V(z)(𝔽(s) + 29600ε),`

using that the partial sums of the nonnegative summable series `Σ_{m} f_{2m+1}(s)`
are at most its sum `𝔽(s) − 1`. For `s ⩾ 2`:

`G⁻ = V(z) − Σ_{n even} T_n ⩾ V(z)(1 − Σ_{m} f_{2m+2}(s) − εΣ τ_n) = V(z)(𝕗(s) − 29600ε).`

**So `C = 29600`**, an explicit numeral, `⩾ e²·sup h·Σ τ_n`.

*Hypotheses of D5:*
- `P` a finite set of primes below `z`, with `0 ⩽ δ < 1` on `P`;
- the `(1 + ε)` dimension condition for all `1 < u ⩽ v`;
- `0 ⩽ ε ⩽ 1/150`;
- `1 < D` and `1 < z`;
- `s ⩾ 1` (upper) or `s ⩾ 2` (lower).

No obligation appears.

**Sanity checks** (`scripts/linear_sieve_main_check.py`; evidence only).

*D1 and D2, exactly, in rational arithmetic.* The cases are `P` = the primes below
`z ∈ {30, 50}`, `δ(p) ∈ {1/p, 1/(p − 1)}` and `D ∈ {100, 1000, 10⁴}`, 12 in all. In
every one, these hold exactly:
- `G⁺ = V + Σ_{odd} T_n` and `G⁻ = V − Σ_{even} T_n`, with `T_n` computed from its
  definition;
- the recursion D2, for every `n ⩽ |P|`;
- the `T₁` formula.

`δ = 1/(p − 1)` has `δ(2) = 1`; the identities are algebraic and still hold. Sample
values:

| `z` | `δ` | `D` | `G⁺` | `G⁻` |
|---|---|---|---|---|
| 30 | `1/p` | 100 | 0.3333333333 | −0.1498889883 |
| 30 | `1/p` | 1000 | 0.2285714286 | 0.1094886633 |
| 30 | `1/p` | 10⁴ | 0.1761266597 | 0.1452134929 |
| 50 | `1/p` | 10⁴ | 0.1761266597 | 0.1110247609 |

*D3, numerically.* `Φ(u) = log u`, `δ(p) = 1/p`, `P` = the primes in `[w, z)`, and
`K` the least constant for which the dimension condition holds. The integral is
`log z·(log log z − log log w)`.

| `w` | `z` | `K` | left side | right side |
|---|---|---|---|---|
| 2 | 10⁴ | 1.236066 | 1.43187180 | 1.92543910 |
| 10 | 10⁴ | 1.000751 | 3.15337046 | 3.40547825 |
| 100 | 10⁵ | 1.000193 | 4.19149448 | 4.27628292 |
| 2 | 10⁵ | 1.234921 | 1.55656690 | 2.07959046 |

Neither stop rule applies: D1 and D2 hold exactly, and D4 closes for both parities
with the stated ranges.

### §38.2 The endpoints, by deliverable (WS1–WS4)

All in `lean/PsiQ2/SophieGermain/LowerBound/LinearSieveMain.lean`, namespace
`PsiQ2.LinearSieveMain`, unconditional, with no premises (the audit lists them in
`Audit/ObligationAuditBrief81.lean`, one list per deliverable). Definitions:
`Vb P δ u = ∏_{p∈P, p<u}(1 − δ(p))` (strict inequality), the weighted sum `Psi` of
§38.1 item 1, `Tn δ P n D z` (the sum over the sets that fail first at position `n`),
`tauSeq` (`τ₁ = 3`, `τ_{n+2} = 0.9913·τ_{n+1} + 10·0.9607^n`) and
`phiFn m c t = f_m(t − 1) + c·h(t − 1)`.

**D1.** `rosserG_insert` (G), `Psi_insert` (Ψ), `sum_delta_Vb` (the telescoping
`Σ_{p∈P, a⩽p<b} δ(p)V(p) = V(a) − V(b)`), `rosserG_eq_sub_Psi`
(`G_k^D(Q) = ∏_Q(1 − δ) − Ψ_Q(Q, D, k, w_k)`, by induction on the largest element), and,
for a finite set `P` of primes below `z`:
- `rosserG_upper_eq : rosserG D 1 δ P = Vb P δ z + Σ_{m < |P|} Tn δ P (2m+1) D z`;
- `rosserG_lower_eq : rosserG D 0 δ P = Vb P δ z − Σ_{m < |P|} Tn δ P (2m+2) D z`.

**D2.** `Tn_succ : 1 ⩽ n → Tn δ P (n+1) D z = Σ_{p∈P, p<z} [(n+1 odd ⟹ p³ < D)]·δ(p)·Tn δ P n (D/p) p`;
`Tn_one` (only `B = ∅`); `Tn_one_eq : 1 < D → 1 < z → log D/log z ⩽ 3 →
Tn δ P 1 D z = Vb P δ (D^{1/3}) − Vb P δ z`; `Tn_one_eq_zero` (`= 0` for
`log D/log z > 3`).

**D3.** `partial_summation_core`, for any `J` with
`Φ(a)(log z/log a − log z/log b) ⩽ J(a) − J(b)` on `w ⩽ a ⩽ b ⩽ z`; and
`partial_summation`: for `0 ⩽ δ < 1` on `P`, `1 < w ⩽ z`, `K ⩾ 1`, the dimension
condition `V(u) ⩽ K(log z/log u)V(z)` for `1 < u < z`, and `Φ` monotone on `[w, z]`
with `Φ(w) ⩾ 0`,
`Σ_{p∈P, w⩽p<z} δ(p)V(p)Φ(p) ⩽ (K − 1)V(z)Φ(z) + K·V(z)·∫_w^z Φ(u)·log z/(u (log u)²) du`.

**The bound on `Σ τ_n`.** `sum_tauSeq_le : ∑ n ∈ range N, tauSeq n ⩽ 29600` for every `N`.

**D4.** `Tn_one_le` (the case `n = 1`, `τ₁ = 3`); `Tn_succ_le` (the recursion with the
induction hypothesis); `star_bound` ((★), from D3 with `w = 2` and
`J(u) = (1/s')∫_{s'}^{log D/log u} φ`); `caseA_alg`, `caseB_alg` (the two closing
inequalities, as statements about reals); and
- `Tn_le`: for `P` a finite set of primes, `0 ⩽ δ < 1` on `P`, `0 ⩽ ε ⩽ 1/150` and the
  dimension condition `V(u) ⩽ (1 + ε)(log v/log u)V(v)` for all `1 < u ⩽ v`: for every
  `n ⩾ 1` and `D, z > 1` with `s = log D/log z ⩾ thr(n)`,
  `Tn δ P n D z ⩽ V(z)·(f_n(s) + ε·τ_n·e²·h(s))`.

**D5.** With `P` a finite set of primes below `z`, the same `δ`, `ε` and dimension
condition, and `1 < D`, `1 < z`:
- `rosserG_upper_le : 1 ⩽ s → rosserG D 1 δ P ⩽ Vb P δ z * (FF s + 29600 * ε)`;
- `rosserG_lower_ge : 2 ⩽ s → Vb P δ z * (ff s − 29600 * ε) ⩽ rosserG D 0 δ P`.

The constant is the explicit numeral `C = 29600`.

### §38.3 Differences from the expected shapes, and the register

- **The recursion removes the largest prime** of the set, not the smallest (§38.1
  item 2): the smallest carries the failing condition.
- **`Φ(w) ⩾ 0` is a hypothesis of D3.** [B20] Lemma 7 omits it, and it is needed
  (§38.1 item 3). Continuity of `Φ` is not assumed. The dimension condition of the
  integral form is for `1 < u < z`, as in [B20]; the core takes `u ⩽ z`, and the
  case `u = z` is automatic for `K ⩾ 1`.
- **The Stieltjes integral** is the Lebesgue integral with the explicit density
  `log z/(u (log u)²)`, and the change of variables `t = log D/log u` of D4 is avoided
  by defining `J` in the variable `t` (§38.1 item 3).
- **D4 and D5 assume the dimension condition for all pairs `1 < u ⩽ v`**, since the
  induction uses it with `v` a prime below `z` (and, in case (b), with `v = z`,
  `u = D^{1/3}`).
- **Case (b)** is proved by identifying the primes of the recursion at `z`
  (`p < z`, `p³ < D`) with the primes below `D^{1/3}`, then (★) at `D^{1/3}`, where
  `s' = 3`.
- **D4's error term** carries the factor `e²h(s)`; D5 uses only `e²h ⩽ 1`, so the bound
  of D4 is sharper than what D5 needs.
- **Size.** `LinearSieveMain.lean` is 1542 lines, below the estimate of 2000–3000.
- **The register** is unchanged. `linearSieve_obligation` and
  `siegelWalfisz_obligation` stay open, no obligation changes status, and the `P₂`
  endpoint for `2p + 1` is still conditional on both. This is the fifth stage
  (D1–D5) of the proof of the linear sieve; the assembly is Brief 82.

## §39 Brief 82 — the linear sieve, part 6: the assembly, `linearSieve_proved`

### §39.1 The paper proof (WS0)

The chain below combines Brief 77's reduction, Brief 81's main terms and Brief 80's
identification into the registered `linearSieve_obligation` (`LinearSieve.lean`), as
stated. It is the builder's derivation, following the reviewer's outline E0–E5 in the
Brief 82 spec, and it is not a citation. Two choices differ from the outline (items 2
and 4), and both make the Lean simpler; the outline's choices would also work.

**Setting.** Fix `N, a, P, δ, X, y, u, C` with `LinearSieveHyp N a P δ X y u C`, and
fix `η > 0`. If `u < 1`, both halves of `LinearSieveConcl` are vacuous. Otherwise
`u ⩾ 1`. Write `V = sieveV δ (P x)`, `S = siftedSum (a x) (N x) (P x)`, and
`R(x) = Σ_{S ⊆ P x, ∏S ⩽ y^u} |r_S|`, the Axiom 3 sum of the hypothesis.

**1 (E0). Choices independent of `x`.**
- `K₀ = 100000` and `ε = min(1/150, η/K₀)`, so `0 < ε ⩽ 1/150`.
- `θ = 1/(1 + ε/3)`, so `1/2 ⩽ θ ⩽ 1`.
- `w = exp(1 + 6C/ε)`, so `log w = 1 + 6C/ε ⩾ 1` and `C ⩽ (ε/6)·log w`.
- `M = 4^{⌊w⌋₊}` (a natural power) and `m = log M ⩾ 0`.
- `K_C = (1 + C/log(3/2))/log(3/2)`.

**2 (E2, the boundary slack). For `u ⩾ w` and `v ⩾ u`, with `y₁ = u^θ`:**
`3/2 ⩽ y₁ ⩽ v` and `(1 + C/log y₁)·(log v/log y₁) ⩽ (1 + ε)·(log v/log u)`.
- `log y₁ = θ log u ⩾ θ log w ⩾ 1/2`, so `y₁ ⩾ e^{1/2} ⩾ 1 + 1/2`
  (`Real.add_one_le_exp`). And `y₁ ⩽ u ⩽ v` since `u ⩾ 1`, `θ ⩽ 1`.
- `log u/log y₁ = 1/θ = 1 + ε/3` exactly (`Real.log_rpow`).
- `C/log y₁ = (1 + ε/3)·C/log u ⩽ 2·(ε/6)·log w/log u ⩽ ε/3`, using `log w ⩽ log u`.
- So the left side is at most `(1 + ε/3)²·log v/log u`, and `(1 + ε/3)² ⩽ 1 + ε` for
  `ε ⩽ 3`.

The outline takes `y₁ ∈ (u − 1, u)`. Here `y₁ = u^θ < u` serves the same purpose: every
prime `p ⩾ u` satisfies `p > y₁`, and the ratio `log u/log y₁` is exact.

**3 (E2, the dimension condition).** Let `P₁ ⊆ P x` with every `p ∈ P₁` at least `w`.
Then for all `1 < u ⩽ v`: `Vb P₁ δ u ⩽ (1 + ε)·(log v/log u)·Vb P₁ δ v`, the exact
hypothesis `hdim` of `rosserG_upper_le` and `rosserG_lower_ge`.
- Case `u ⩾ w`. By `Vb_split`, `Vb v = Vb u·Π` with `Π = ∏_{p∈P₁, u⩽p<v}(1 − δ(p))`.
  Since `Vb u > 0` (`Vb_pos`), the claim is `Π⁻¹ ⩽ (1 + ε)·log v/log u`. Each factor
  `(1 − δ)⁻¹ ⩾ 1` and the primes of `P₁` in `[u, v)` lie in `P x ∩ (y₁, v]`. So
  `Π⁻¹ ⩽ ∏_{p∈P x, y₁<p⩽v}(1 − δ)⁻¹ ⩽ (1 + C/log y₁)·log v/log y₁` (Axiom 2), and
  item 2 finishes.
- Case `u < w`. `Vb P₁ δ u = 1`, since no element of `P₁` is below `u`. If `v ⩽ w`,
  then `Vb P₁ δ v = 1` and `(1 + ε)·log v/log u ⩾ 1`. If `v > w`, the first case at
  `(w, v)` gives `1 = Vb P₁ δ w ⩽ (1 + ε)(log v/log w)·Vb v`, and
  `log v/log w ⩽ log v/log u`.

**4 (E1, removing the small primes; finite algebra).** Let `Q₀ = (P x) ∩ [1, w)` and
`P' = (P x) ∩ [w, ∞)`. Put `a'(n) = a(n)·[no p ∈ Q₀ divides n]` and
`X' = X·∏_{Q₀}(1 − δ)`. Then:
- (i) for `P₁` disjoint from `Q₀`, `siftedSum a' N P₁ = siftedSum a N (Q₀ ∪ P₁)`; in
  particular `siftedSum a' N P' = S`.
- (ii) if `a ⩾ 0` on `[1, N]` and `P₁ ⊆ P₂`, then `siftedSum a N P₂ ⩽ siftedSum a N P₁`.
- (iii) the Axiom 1 identity: for a set `T₀` of primes disjoint from `Q₀`,
  `r'_{T₀} = Σ_{T⊆Q₀}(−1)^{|T|} r_{T₀∪T}`, where `r'` is `sieveRemainder` for
  `(a', X')` and `r` for `(a, X)`. Proof: `[no p∈Q₀ divides n] = Σ_{T⊆Q₀, ∏T∣n}(−1)^{|T|}`
  (`sum_powerset_neg_one_pow_card` applied to the primes of `Q₀` dividing `n`), and
  `∏T₀ ∣ n ∧ ∏T ∣ n ⟺ ∏(T₀ ∪ T) ∣ n` for disjoint sets of primes. This gives
  `A'_{∏T₀} = Σ_T(−1)^{|T|}A_{∏(T₀∪T)}`. Also
  `∏_{Q₀}(1 − δ) = Σ_{T⊆Q₀}(−1)^{|T|}∏_Tδ` (`prod_add`).
- (iv) `X'·sieveV δ P' = X·V` (`prod_union`).
- (v) the remainder comparison: for `P₁ ⊆ P'`, any level `D'` and any `E` with
  `D'·M ⩽ E`, `rosserRem a' N X' δ P₁ D' ⩽ Σ_{S'⊆P x, ∏S' ⩽ E}|r_{S'}|`. Proof: by (iii)
  and the triangle inequality the left side is at most `Σ_{T₀, T}|r_{T₀∪T}|` over
  `T₀ ⊆ P₁` with `∏T₀ < D'` and `T ⊆ Q₀`. The map `(T₀, T) ↦ T₀ ∪ T` is injective on
  disjoint pairs, and `∏(T₀ ∪ T) = ∏T₀·∏T < D'·∏Q₀ ⩽ D'·M ⩽ E`, because
  `∏Q₀ ⩽ primorial ⌊w⌋₊ ⩽ 4^{⌊w⌋₊}` (`primorial_le_four_pow`).

**5 (E3, the level).** Take `z = 2y` and `D' = y^u/M`. With `L = log y`,
`s' = log D'/log z = (uL − m)/(L + log 2) = u − (m + u log 2)/(L + log 2)`, so `s' → u`
as `L → ∞`. Every `p ∈ P'` satisfies `p ⩽ y < z`. The outline's `z = y + 1/2` also
works; `z = 2y` makes `s'` a rational function of `L`. Eventually, since `L → ∞`:
- `y ⩾ 3/2`, `z > 1` and `D' > 1` (that is, `uL > m`);
- for `u > 1`: `s' ⩾ 1`; for `u > 2`: `s' ⩾ 2`, and `y < D'` (that is, `(u − 1)L > m`),
  so every prime of `P'` is below `D'`;
- for `u = 1`: `log z/log D' = (L + log 2)/(L − m) ⩽ 1 + ε`.

**6 (E4, the remainder).**
- Lower bound on `V`. Every `p ∈ P x` is a prime `⩽ y`, so it lies in `(3/2, y]`.
  Axiom 2 from `3/2` to `y` gives `V⁻¹ ⩽ K_C·log y`, so `V ⩾ 1/(K_C log y)` for `y > 1`.
- `log y ⩽ log X`, since `y^u ⩽ X` with `u ⩾ 1` and `y ⩾ 1`.
- Axiom 3 at `A = 2`: eventually `R(x) ⩽ X/(log X)²`. With `log X ⩾ 3K_C/η` (eventually,
  since `X → ∞`), `R(x) ⩽ (η/3)·X/(K_C log X) ⩽ (η/3)·X·V`.
- Every remainder of item 4(v) is at most `R(x)`, with `E = y^u` and `D' = y^u/M`.
- `X > 0` eventually, so `X' ⩾ 0` and `X·V ⩾ 0`.

**7 (E3–E5, the four cases).** In each case `S = siftedSum a' N P'` (item 4(i)).
- **The upper bound for `1 < u ⩽ 5`.** `siftedSum_le_rosser` for `(a', X', P', D')`,
  then `rosserG_upper_le` at `(D', z)` with `s' ⩾ 1` and item 3 for `P₁ = P'`:
  `S ⩽ X'·Vb P' δ z·(𝔽(s') + 29600ε) + R(x) = X·V·(𝔽(s') + 29600ε) + R(x)`
  (`Vb_eq_prod`, 4(iv)). By `FF_continuousOn` on `[1, ∞)`, eventually
  `𝔽(s') ⩽ 𝔽(u) + η/3`. Since `29600ε ⩽ 0.296η`, `S ⩽ X·V·(𝔽(u) + η)`, and
  `𝔽(u) = 2e^γ·sieveF0(u)` by `FF_eq_sieveF0`.
- **The upper bound at `u = 1`.** Here `s' < 1`. Let `P'' = P' ∩ [1, D')`. By 4(ii),
  `S ⩽ siftedSum a' N P''`. `siftedSum_le_rosser` and `rosserG_upper_le` at `(D', D')`
  (so `s = 1`, item 3 for `P₁ = P''`) give
  `S ⩽ X'·Vb P'' δ D'·(𝔽(1) + 29600ε) + R(x)`. Then `Vb P'' δ D' = Vb P' δ D'`, and item 3
  for `P'` at `(D', z)` gives `Vb P' δ D' ⩽ (1 + ε)(log z/log D')·Vb P' δ z`. With
  `log z/log D' ⩽ 1 + ε` and `𝔽(1) = A = 2e^γ ⩽ 4` (`mul_FF_eq_Aconst`,
  `Aconst_eq_two_exp_eulerMascheroni`, `γ < 2/3 < log 2`):
  `(1 + ε)²(A + 29600ε) ⩽ (1 + 3ε)(A + 29600ε) ⩽ A + ε(29600 + 12 + 88800/150) =
  A + 30204ε ⩽ A + 0.30204η`. Adding `R(x) ⩽ (η/3)·X·V` gives
  `S ⩽ X·V·(𝔽(1) + η)`.
- **The lower bound for `2 < u ⩽ 6`.** `siftedSum_ge_rosser` for `(a', X', P', D')`
  (every prime of `P'` is below `D'`, item 5), then `rosserG_lower_ge` with `s' ⩾ 2`:
  `S ⩾ X·V·(𝕗(s') − 29600ε) − R(x)`. By `ff_continuous`, eventually
  `𝕗(s') ⩾ 𝕗(u) − η/3`, so `S ⩾ X·V·(𝕗(u) − η)`, and `𝕗(u) = 2e^γ·sieveSmallF0(u)` by
  `ff_eq_sieveSmallF0`.
- **The lower bound at `u = 2`.** `2e^γ·sieveSmallF0(2) = 𝕗(2) = 0`
  (`ff_eq_sieveSmallF0`, `ff_two_eq_zero`). So the claim is `X·V·(−η) ⩽ S`, which holds
  since `S ⩾ 0` (`a ⩾ 0`) and `X·V ⩾ 0`.

**8. The collected thresholds.** All of items 5–7 hold for `x` beyond the maximum of
finitely many thresholds, each from `y → ∞`, `X → ∞`, `y^u ⩽ X` eventually, Axiom 3 at
`A = 2`, or the continuity of `𝔽`, `𝕗` at `u` composed with `s' → u`. None depends on
anything but the family, `u`, `C` and `η`. This is `LinearSieveConcl`.

**9. Corollary.** Brief 76's
`exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz`, applied to
`linearSieve_proved`, gives the `P₂` endpoint for `2p + 1` with premises exactly
`[siegelWalfisz_obligation]`.

Every step closes on paper; the stop rule does not apply.

### §39.2 The endpoints, by step (WS1–WS4)

All in `lean/PsiQ2/SophieGermain/LowerBound/LinearSieveProof.lean` (1033 lines). The
steps E1–E5 are in the namespace `PsiQ2.LinearSieveProof` and are unconditional; the
audit lists them in `Audit/ObligationAuditBrief82.lean`, one list per step.

**E1 (removing the small primes).** `smallSeq a Q₀` is `a'`.
- `siftedSum_smallSeq : siftedSum (smallSeq a Q₀) N P₁ = siftedSum a N (Q₀ ∪ P₁)`;
- `siftedSum_anti : (∀ n ∈ Icc 1 N, 0 ≤ a n) → P₁ ⊆ P₂ → siftedSum a N P₂ ≤ siftedSum a N P₁`;
- `sieveRemainder_smallSeq` (the Axiom 1 identity): for `Q₀`, `T₀` sets of primes with
  `T₀` disjoint from `Q₀`,
  `sieveRemainder (smallSeq a Q₀) N (X * sieveV δ Q₀) δ T₀ = Σ_{T ⊆ Q₀} (−1)^{|T|} · sieveRemainder a N X δ (T₀ ∪ T)`;
- `sieveV_filter_mul : sieveV δ (P ∩ [1, w)) * sieveV δ (P ∩ [w, ∞)) = sieveV δ P`;
- `rosserRem_smallSeq_le`: for `P` primes, `Q₀ ⊆ P`, `P₁ ⊆ P` disjoint from `Q₀` and
  `D·∏Q₀ ⩽ E`, `rosserRem (smallSeq a Q₀) N (X * sieveV δ Q₀) δ P₁ D ⩽ Σ_{S ⊆ P, ∏S ⩽ E} |sieveRemainder a N X δ S|`.

**E2 (the dimension condition).**
- `slack_le`: for `0 ⩽ C`, `0 < ε ⩽ 1`, `log w = 1 + 6C/ε`, `0 < w ⩽ u ⩽ v`:
  `3/2 ⩽ u^θ`, `u^θ < u` and `(1 + C/log u^θ)·(log v/log u^θ) ⩽ (1 + ε)·(log v/log u)`,
  with `θ = 1/(1 + ε/3)`;
- `hdim_of_axiom2`: for `0 ⩽ δ < 1` on `P`, Axiom 2 for `P` with constant `C`, and
  `P₁ ⊆ P` with every prime `⩾ w`:
  `∀ u v, 1 < u → u ≤ v → Vb P₁ δ u ≤ (1 + ε) * (log v / log u) * Vb P₁ δ v`
  (with `hdim_big`, the case `u ⩾ w`, and `Vb_eq_one_of_le`).

**E3–E4 (the level and the remainder).**
- `tendsto_levelRatio : 0 < M → Tendsto (t ↦ log (t^u/M) / log (2t)) atTop (𝓝 u)`;
- `sieveV_inv_le : (sieveV δ P)⁻¹ ⩽ (1 + C/log(3/2))/log(3/2) · log y` for `P` primes
  `⩽ y`, Axiom 2, `y ⩾ 3/2`;
- `rem_le_of_bounds : R ⩽ (η/3)·(X·V)` from `R ⩽ X/(log X)²`, `V⁻¹ ⩽ K log y`,
  `log y ⩽ log X`, `log X ⩾ 3K/η`;
- `eventually_rem_le`: for a family with `LinearSieveHyp` and `u ⩾ 1`, eventually
  `1 < X` and the Axiom 3 sum at level `y^u` is at most `(η/3)·X·V`.

**E3–E5 (the cases).** The per-`x` cores, under `CoreHyp` (one `x` of the family after
E0), with `z = 2y`, `D' = y^u/4^{⌊w⌋₊}`, `s' = log D'/log z` and `R` the Axiom 3 sum:
- `upper_core`: `1 < D'`, `1 < z`, `1 ⩽ s'` give `S ⩽ X·V·(𝔽(s') + 29600ε) + R`;
- `lower_core`: `1 < D'`, `y < D'`, `1 < z`, `2 ⩽ s'` give
  `X·V·(𝕗(s') − 29600ε) − R ⩽ S`;
- `upper_core_one`: `1 < D' ⩽ z` gives
  `S ⩽ (1 + ε)(log z/log D')·X·V·(𝔽(1) + 29600ε) + R`.

The four cases, for a family with `LinearSieveHyp N a P δ X y u C` and `η > 0`, each
concluding the corresponding half of `LinearSieveConcl` eventually in `x`:
`eventually_upper` (`1 < u ⩽ 5`), `eventually_upper_one` (`u = 1`, with
`one_case_alg`), `eventually_lower` (`2 < u ⩽ 6`), `eventually_lower_two` (`u = 2`).

**The theorem and the corollary** (namespace `PsiQ2`, beside the obligation):
- `linearSieve_proved : linearSieve_obligation`, with no premises;
- `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz (hSW : siegelWalfisz_obligation) : ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)`,
  which is Brief 76's endpoint applied to `linearSieve_proved`.

### §39.3 Differences from the outline, and the register

- **`z = 2y`** instead of `y + 1/2`, and **`y₁ = u^θ`** instead of `y₁ ∈ (u − 1, u)`
  (§39.1 items 2 and 5). Both make the Lean simpler; neither changes the argument.
- **`M = 4^{⌊w⌋₊}`**, a natural power, so that `primorial_le_four_pow` applies directly.
- **`K₀ = 100000`.** The largest error coefficient is `30204ε`, at `u = 1`.
- **The `u = 1` case** uses `𝔽(1) = A ⩽ 4` (`FF_one_le_four`, from
  `γ < 2/3 < log 2`).
- **`linearSieve_obligation` is proved exactly as registered in Brief 74.** It was not
  edited, weakened or re-registered. Its fidelity reading (§31.2) is unchanged; in
  particular the `o(1)` is in the family form, for one family at a time.
- **Size.** `LinearSieveProof.lean` is 1033 lines, below the estimate of 1500–2500.
- **The register.** `linearSieve_obligation` is **proved** (`linearSieve_proved`, no
  premises). The `P₂` endpoint for `2p + 1` now assumes `siegelWalfisz_obligation`
  alone: Chen's argument for `2p + 1` is machine-checked conditional on the
  Siegel–Walfisz theorem alone, which is not proved here and is ineffective.
  `siegelWalfisz_obligation` stays open. The earlier endpoints that take
  `linearSieve_obligation` as a premise (Briefs 74–76) are frozen and unchanged, and
  the audit still lists it as their premise; composed with `linearSieve_proved` they
  hold without it.
- **The honesty frame.** The result is known: Iwaniec's linear sieve, and Chen's
  theorem for `2p + 1`. This is a formalisation, not a new theorem. It is not about
  Sophie Germain primes, and Brun's survivor bound remains the only unconditional
  lower-bound result. This completes the linear-sieve programme of
  `docs/linear_sieve_plan.md`.

## §40 Brief 83 — tidy-up after the linear sieve

Brief 83 is mostly records work (the records consistency check, the endpoint map, the
classification of the open obligations in §3.1 of `docs/STATUS.md`, the consolidated
source notes in `docs/corrections.md`, and the Siegel–Walfisz survey,
`docs/siegel_walfisz_survey.md`). One Lean declaration was added, under the brief's
narrow rule for an open obligation provable in under about 150 lines:

- `gaussSumNormPrimitive_proved : gaussSumNormPrimitive_obligation`
  (`LowerBound/GaussSumNorm.lean`, no premises), one line from mathlib's
  `DirichletCharacter.norm_gaussSum_stdAddChar`
  (`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`). The obligation (Brief 51, §3.1 of
  the audit) recorded two routes and preferred the elementary one; that preference was
  about dependencies, and mathlib's route needs no hypothesis. The registered statement
  is unchanged. The audit's only change to an existing baseline line is this
  obligation's status, open → proved. No other obligation changes status.

## §41 Brief 84 — Siegel–Walfisz, part 1: the source, the blueprint, Perron for Dirichlet series, residues on rectangles

### §41.1 The source at the page (WS0)

GSM 203 (Koukoulopoulos, author's preliminary version, `tmp/koukoulopoulos.pdf`); book
pages, zero-based PDF index = book page + 10. Every statement below was read at the page
in this brief and is transcribed from the printed text (the PDF's mathematical symbols
are partly lost in text extraction; the transcription restores them from the layout and
the surrounding text, without paraphrasing the content). Nothing here is cited from
memory.

**1. Lemma 7.1, Theorem 7.2, (7.2) (p. 71) and the proof of Theorem 7.2 (pp. 78–80).**

- *Lemma 7.1.* Uniformly for `y > 0`, `α > 0` and `T ⩾ 1`,
  `(1/2πi)∫_{Re s = α, |Im s| ⩽ T} y^{-s}/s ds` equals
  `1_{0<y<1} + O(y^{-α}/max{1, T|log y|})` if `y ≠ 1`, and `1/2 + O(α/T)` if `y = 1`.
  (In the project: `perron_lemma`, constant 2, and `perronMean_one_sub_half`,
  `‖perronMean 1 α T − 1/2‖ ⩽ α/(πT)`, Brief 61.)
- *(7.2).* If `Σ_{n⩾1} |f(n)|/n^α` converges for some `α > 0`, then
  `Σ_{n<x} f(n) + ½·1_{x∈ℕ} f(x) = (1/2πi)∫_{Re s=α, |Im s|⩽T} F(s) x^s/s ds + O(x^α·R)`,
  `R = Σ_{n⩾1} |f(n)|/(n^α max{1, T|log(x/n)|})`.
- *Theorem 7.2.* Let `f` have Dirichlet series `F(s) = Σ f(n)/n^s`. Assume there are
  constants `A, C ⩾ 0` and `θ ⩾ −1` with `|f(n)| ⩽ C n^θ (1 + log n)^A` (`n ∈ ℕ`). For
  `x, T ⩾ 2` and `α ⩾ θ + 1 + 1/log x`,
  `Σ_{n⩽x} f(n) = (1/2πi)∫_{Re s=α, |Im s|⩽T} F(s) x^s/s ds + O(x^α (log x)^{A+1}/T + x^{α−1}(log x)^A)`;
  the implied constant depends at most on `A`, `C` and `θ`.
- *The proof (pp. 79–80).* From the growth bound and (7.2),
  `Σ_{n⩽x} f(n) = (1/2πi)∫ F(s)x^s/s ds + O(x^α E + x^θ (log x)^A)` — the last term is the
  half term `½ f(x)` — with
  `E = Σ_n n^θ(1+log n)^A/(n^α max{1, T|log(x/n)|}) ⩽ Σ_{n⩾1} (1+log n)^A/(n^{1+1/log x} max{1, T|log(x/n)|})`.
  **This is the only place `α ⩾ θ + 1 + 1/log x` is used** (`n^{θ−α} ⩽ n^{−1−1/log x}`);
  `θ ⩾ −1` is used only so that `x^θ ⩽ x^{α−1}` absorbs the half term. The split:
  `E₁`: `|x − n| ⩽ 1`, `E₁ ≪ (log x)^A/x`; `E₂`: `1 < |x − n| ⩽ x/T` (nonempty only
  for `x ⩾ T`), `E₂ ≪ (x/T)·(log x)^A/x`; `E₃`: `max{1, x/T} < |x − n| ⩽ x/2`, with
  `|log(x/n)| ≍ |n − x|/x` (Taylor), and a dyadic count `2^j ⩽ |x − n| < 2^{j+1}` giving
  `E₃ ≪ (log x)^{A+1}/T`; `E₄`: `|x − n| > x/2`, where `|log(x/n)| ≫ 1`, so
  `E₄ ≪ T^{-1} Σ_{n⩾1} (1+log n)^A/n^{1+1/log x} ≪_A (log x)^{A+1}/T` (Euler–Maclaurin,
  or the blocks `n ∈ [x^j, x^{j+1})`). Total: `E ≪ (log x)^{A+1}/T + (log x)^A/x`.
- **Hypotheses.** The statement of Theorem 7.2 lists every hypothesis its proof uses; the
  brief's draft headline (`0 ⩽ A`, `0 ⩽ C`, `−1 ⩽ θ`, the growth bound for `n ⩾ 1`,
  `2 ⩽ x`, `2 ⩽ T`, `θ + 1 + 1/log x ⩽ α`) is the book's statement exactly, with the
  constant chosen before `f`, `x`, `T` and `α`. The book's sum `Σ_{n⩽x}` includes `n = x`
  for integer `x`; the half term is the difference from (7.2). No hypothesis is missing,
  so the WS2 stop rule does not trigger.

**2. The contour shifts.**

- *Chapter 5 (pp. 57–59), (5.12)–(5.14):* the segment `C₁ = [α − iT, α + iT]` is deformed
  to `C₂ + C₃ + C₄` with `C₂ = [α − iT, β − iT]`, `C₃ = [β − iT, β + iT]`,
  `C₄ = [β + iT, α + iT]`, `β < α`, `T` chosen so that `F` has no singularity on
  `Im s = ±T` nor on `Re s = β`; Cauchy's residue theorem gives
  `(1/2πi)∫_{C₁} = Σ_{2⩽j⩽4}(1/2πi)∫_{C_j} + Σ_w res_{s=w} F(s)x^s/s` over the poles
  in the open rectangle. Remark 5.3 (p. 60) records poles of any order `m` of `F(s)/s` and
  the residue `x^w(c_{w,m−1}(log x)^{m−1} + … + c_{w,0})`.
- *Proof of Theorem 5.1 (p. 85), the rigorous version for `ζ`:* (8.1) is Theorem 7.2 at
  `α = 1 + 1/log x`; the rectangle has corners `1 + 1/log x ± iT` and `−2N − 1 ± iT`,
  `N` a large integer. Poles crossed: `s = 1` (residue `x`); each nontrivial zero `ρ` of
  multiplicity `m` (residue `−m x^ρ/ρ`); `s = 0` (residue `−log 2π`, a simple pole since
  `ζ(0) ≠ 0`); the trivial zeros `s = −2n`, `n ⩽ N` (residue `x^{−2n}/(2n)`, simple).
  `T` is first assumed to satisfy `|T − γ| ⩾ 1/log T` for all zeros, then the general `T`
  follows by pigeonhole (`≪ log T` zeros with `T ⩽ γ ⩽ T + 1`, so some
  `T' ∈ [T, T + 1]` is `1/log T`-far from all `γ`) and Lemma 8.2(b). The horizontal
  sides `L_{±1}` are bounded through Lemma 8.2: `(ζ'/ζ)(s) ≪ log² T` for `σ ⩾ −1`, and
  `≪ log T` for `σ ⩽ −1`; the far-left side `L₀` (at `σ = −2N − 1`) is `o_N(1)` as
  `N → ∞`, using `(ζ'/ζ)(s) ≪ log|s|` there.
- *Proof of Theorem 11.3 (pp. 114–115):* reduce to primitive `χ` by (11.6)–(11.7) at a
  cost `O((log q)(log x))`; reduce to `|T − γ| ⩾ 1/log x` "as in the proof of (5.11)";
  apply Theorem 7.2 at `α = 1 + 1/log x`; **then replace `x^s/s` by `(x^s − 1)/s`**, at a
  cost `O(1/(Tn log n))` per `n ⩾ 2` by Lemma 7.1, "due to the potential presence of zeroes
  of `L(s, χ)` at or close to `s = 0`"; move the contour to `Re s = −N − 1/2`, picking up
  the zeros of `L(s, χ)` (and `s = 1` if `χ = 1`), with Lemma 11.4 (`χ ≠ 1`) or Lemma 8.2
  (`χ = 1`) on the new contour; "We leave the details as an exercise."
- **Poles of order two or more.** None occurs in the book's shifts. `−L′/L` has only
  simple poles (residue minus the multiplicity at a zero, plus one at `s = 1` for
  `χ = 1`); after the replacement `(x^s − 1)/s` the second factor is entire, so every pole
  of the integrand is simple. The replacement exists precisely to avoid the double pole
  at `s = 0` that `x^s/s` would create when `L(0, χ) = 0` (the even characters,
  `a = 0`). For `ζ`, `ζ(0) ≠ 0` and the pole at `0` is simple. A higher-order residue
  lemma is therefore not needed by the book's route; WS3 proves it anyway (it is a
  telescoping primitive and costs little), so later briefs are free to keep `x^s/s`.

**3. The statements on the route, with quantifiers.**

- *Theorem 11.1 (p. 111).* `χ` primitive, non-principal: `L(s, χ)` and `ξ(s, χ)`
  continue to entire functions, and `ξ(s, χ) = ε(χ)·ξ(1 − s, \bar χ)` for all `s ∈ ℂ`,
  with the root number `ε(χ) = G(χ)/(i^a √q)`, `|ε(χ)| = 1`.
- *Lemma 11.2 (p. 113).* `χ` non-principal mod `q`, `j ∈ ℤ_{⩾0}`, `s = σ + it` with
  `1/2 ⩽ σ ⩽ 2`: `|L^{(j)}(s, χ)| ≪_j Q^{max{0, 1−σ}}(log Q)^{j+1}`, `Q = q(|t| + 2)`.
  Proof: trivial bound for `n ⩽ N`, partial summation with Pólya–Vinogradov for `n > N`,
  `N = 1 + |s|√q log q`.
- *Lemma 11.4 (p. 114).* `χ` primitive non-principal mod `q ⩾ 3`, `a` as in (11.3); all
  implied constants absolute; zeros with multiplicity. (a) `≪ log q(|t| + 1)` nontrivial
  zeros with `|γ − t| ⩽ 1`. (b) If `|s − z| ⩾ 1/2` for all trivial zeros `z`, then
  `(L′/L)(s, χ) = Σ_{|γ−t|⩽1} 1/(s − ρ) + O(log q(|s| + 1))`.
- *Theorem 11.3 (p. 114).* For `x ⩾ T ⩾ 2` and `χ` mod `q`:
  `ψ(x, χ) = 1_{χ=χ₀} x − Σ_{|γ|⩽T} (x^ρ − 1)/ρ + O(x log²(xq)/T)` (11.5).
- *Lemma 8.2 (p. 84).* `s = σ + it`. (a) `≪ log(|t| + 2)` nontrivial zeros of `ζ` with
  `|γ − t| ⩽ 1`. (b) If `|s + 2n| ⩾ 1/2` for all `n ∈ ℕ`:
  `(ζ′/ζ)(s) = −1/(s − 1) + Σ_{|γ−t|⩽1} 1/(s − ρ) + O(log(|s| + 2))`.
- *Lemma 8.5 (p. 89, Borel–Carathéodory).* `f(z) = Σ c_n z^n` analytic in `|z| ⩽ R`,
  `f(0) = 0`, `Re f(z) ⩽ M` on `|z| = R`: `|c_n| ⩽ 8M/R^n` (`n ⩾ 1`), and
  `|f^{(k)}(z)| ⩽ 8k!M/(δ^{k+1}R^k)` for `|z| ⩽ (1 − δ)R`.
- *Lemma 8.6 (p. 90).* `g` analytic in `|z| ⩽ 4R`, `g(0) ≠ 0`, `z₁, …, z_k` its zeros in
  `|z| ⩽ 2R` with multiplicity. (a) If `|g(z)| ⩽ e^M|g(0)|` on `|z| = 4R`, then
  `|g′/g(z) − Σ_{ℓ⩽k} 1/(z − z_ℓ)| ⩽ 16M/R` for `|z| ⩽ R`. (b) If `|g(z)| ⩽ e^M|g(0)|` on
  `|z| = 2R`, then `#{ℓ : |z_ℓ| ⩽ R} ⩽ 2M` (8.8). (Part (b) via a Blaschke-type product,
  following [146, Lemma 6.1]; Jensen's formula is named as an alternative.)
- *Lemma 12.2 (p. 119).* `χ` mod `q`, `s = σ + it`, `σ ∈ (1, 2]`, `Z` a sublist (with
  repetition) of the nontrivial zeros with `|γ − t| ⩽ 1`:
  `−Re (L′/L)(s, χ) ⩽ Re(1_{χ=χ₀}/(s − 1)) − Σ_{ρ∈Z} Re(1/(s − ρ)) + O(log(q|t| + 2q))`.
  Proof: (12.1) passes to the primitive character at cost `O(log q)`, then Lemma 8.2(b)
  or 11.4(b), dropping zeros since `Re(1/(s − ρ)) ⩾ 0` for `σ > 1`.
- *Theorem 12.3 (p. 119).* `q ⩾ 3`, `Z_q(s) = ∏_{χ mod q} L(s, χ)`. An absolute
  `c₁ > 0` exists such that the region `σ ⩾ 1 − c₁/log(qτ)`, `τ = max{1, |t|}` (12.2),
  contains at most one zero of `Z_q`; if it exists it is a real simple zero
  `β₁ ∈ [1 − c₁/log q, 1]` of `L(s, χ₁)` for a real non-principal `χ₁` mod `q`.
- *Theorem 12.4 (p. 121).* An absolute `c₂ > 0` exists with
  `ψ(x; q, a) = x/φ(q) − χ₁(a)x^{β₁}/φ(q) + O(x e^{−c₂√log x})`, uniformly for
  `x ⩾ q ⩾ 3` and `(a, q) = 1`; the `β₁` term is present only if the exceptional zero
  of Theorem 12.3 exists. Proof (pp. 121–122): orthogonality (10.5), (11.5), and
  Theorem 12.3; `q ⩽ e^{√log x}` may be assumed (else the trivial bound).
- *Theorem 12.5 (Landau, p. 123).* `χ₁` mod `q₁`, `χ₂` mod `q₂` real non-principal, not
  induced by the same primitive character, with real zeros `β₁`, `β₂`: an absolute `c > 0`
  with `min{β₁, β₂} ⩽ 1 − c/log(q₁q₂)`. Proof: "a simple modification of the last part of
  the proof of Theorem 12.3 … left as an exercise".
- *Corollary 12.6 (p. 123).* For primitive `χ_j` mod `q_j` of strictly increasing moduli
  with `L(β_j, χ_j) = 0`, `β_j > 1 − c/log q_j`: if `c` is small enough,
  `q_{j+1} > q_j^{100}`.
- *Corollary 12.7 (Page, p. 124).* An absolute `c > 0`: among all real primitive
  characters of conductor `⩽ Q` at most one has a real zero `β > 1 − c/log Q`.
- *Theorem 12.8 (p. 124).* `χ` non-principal real mod `q`: `L(1, χ) ≫ 1/(√q log² q)`;
  in particular an absolute `c > 0` with `L(σ, χ) ≠ 0` for `σ > 1 − c/(q^{1/2} log⁴ q)`.
  Effective. Proof: `(1 ∗ χ)(n) ⩾ 0`, `(1 ∗ χ)(n²) ⩾ 1`, the smoothed sum
  `Σ (1∗χ)(n)(1 − n/x)`, Pólya–Vinogradov, `x = c q (log q)^4`.
- *Theorem 12.9 (Siegel, p. 125).* For `ε > 0` there is `c(ε) > 0` with `L(σ, χ) ≠ 0`
  for `σ > 1 − c(ε)q^{−ε}`, for all real primitive non-principal `χ` mod `q`, with the
  possible exception of one character `χ₁` mod `q₁`.
- *Theorem 12.10 (Siegel, p. 127).* For `ε > 0` there is `c(ε) > 0`, "that cannot be
  computed effectively", with `L(σ, χ) ≠ 0` for `σ > 1 − c(ε)q^{−ε}`, for all real
  non-principal `χ` mod `q` (imprimitive ones through (11.2)).
- *Theorem 12.1 (p. 118).* For `A > 0` there is an absolute `c > 0` such that for
  `1 ⩽ q ⩽ (log x)^A` and `a ∈ (ℤ/qℤ)^*`, `π(x; q, a) = li(x)/φ(q) + O_A(x e^{−c√log x})`.
  Proof (p. 127): "Combining Siegel's theorem with Theorem 12.4"; "Theorems 12.4 and 12.8
  establish Theorem 12.1 uniformly for all moduli `q ⩽ (log x)(log log x)^{−8}`."

**4. The Gamma factor.** Where it enters:
- Lemma 11.4's proof (p. 114): "By the functional equation of `L(s, χ)` and
  Exercise 1.12(a), this 'polynomial growth' of `L(s, χ)` in `q(|s| + 1)` can be extended
  to the half-plane `Re(s) ⩾ −10`", needed because Lemma 8.6 is applied on disks of radius
  `4R = 12` around `2 + it`; and for `σ ⩽ −10`, `(L′/L)(s, χ) = −(L′/L)(1 − s, \bar χ) + O(log(q(|s| + 1)))`.
- Lemma 8.2's proof (p. 91), (8.9): `(ζ′/ζ)(s) = −(ζ′/ζ)(1 − s) − log|1 − s| + O(1)` for
  `σ ⩽ −1`, by the functional equation and Exercise 1.12(b).
- Exercise 1.12 (p. 24, Stirling): for fixed `δ > 0`, `|s| ⩾ 1`, `|arg s| ⩽ π − δ`:
  (a) `|Γ(s)| ≍_δ |s|^{σ−1/2} e^{−σ−|t arg(s)|}`; (b) `(Γ′/Γ)(s) = log s − 1/(2s) + O_δ(1/|s|²)`.
- Exercise 11.1 (p. 115, the convexity bound for `L` in `σ ⩾ −C`), used by Goldfeld's
  argument (item 5) and itself resting on Theorem 6.2 and Stirling.

What the pinned mathlib has for complex `Γ` (checked by reading the files):
`Mathlib/Analysis/SpecialFunctions/Stirling.lean` is Stirling's formula **for `n!` only**
(`Stirling.stirlingSeq`, `tendsto_stirlingSeq_sqrt_pi`, `le_factorial_stirling`);
`Gamma/Basic.lean` and `Gamma/Beta.lean` give `Complex.Gamma`, the recurrence, the
reflection formula, the Euler limit `GammaSeq`, and
`Complex.norm_Gamma_le_norm_Gamma_add_one`, `Complex.norm_Gamma_le_norm_Gamma_add_of_one_le_re`;
`Gamma/Digamma.lean` defines `Complex.digamma = logDeriv Gamma` with the recurrence
(`Complex.digamma_apply_add_nat`) and reflection (`Complex.digamma_one_sub`) but **no asymptotic**;
`Gamma/Deligne.lean` gives `Complex.Gammaℝ`, `Complex.Gammaℂ`, `Complex.Gammaℝ_div_Gammaℝ_one_sub`
(`Gammaℝ s/Gammaℝ (1 − s) = Gammaℂ s · cos(πs/2)`) and `inv_Gammaℝ_one_sub`. **Complex
Stirling — `|Γ(σ + it)|` in `|t|`, or `Γ′/Γ(s) = log s + O(1/|s|)` — is absent.**

*Resolution on paper.* The Gamma factor is needed only to the left of `Re s = 0`, and
the route can be arranged never to go there (this is a derivation, not a citation):

1. *Zero counting and the partial-fraction formula near `Re s = 1`.* Apply Lemma 8.6 to
   `g(z) = L(w₀ + z, χ)` with centre `w₀ = 1 + η + it`, `η = 1/log(q(|t| + 2))`, and a
   fixed radius `R = 1/5`, so `4R = 4/5` and the disk `|z| ⩽ 4R` lies in
   `σ ⩾ 1/5 + η > 0`. There `|L(s, χ)| ≪ q(|s| + 2)` by partial summation (non-principal
   `χ`; `(s − 1)ζ(s)` similarly), with no functional equation, and
   `|L(w₀, χ)| ⩾ ζ(2(1 + η))/ζ(1 + η) ≫ η`. So `M = O(log q(|t| + 2))`, and Lemma 8.6
   gives `≪ log q(|t| + 2)` zeros within `1/5` of `w₀` and
   `(L′/L)(s, χ) = Σ_{|ρ−w₀|⩽2/5} 1/(s − ρ) + O(log q(|t| + 2))` for `|s − w₀| ⩽ 1/5`.
   This covers Lemma 12.2 (`σ ∈ (1, 2]`), hence Theorem 12.3 and Landau's Theorem 12.5,
   whose proofs use only `σ > 1`.
2. *A partial shift instead of the full explicit formula.* For Theorem 12.4, shift the
   Perron contour only to `σ₁ = 1 − c₁/(2 log(qT))`, inside the zero-free region (12.2):
   the only poles crossed are `s = 1` (for `χ₀`) and the exceptional `β₁`. On
   `Re s = σ₁` and on the horizontal sides, item 1 with the zero-free region gives
   `(L′/L)(s, χ) ≪ log²(qT)` once `T` avoids the ordinates of zeros by `≫ 1/log(qT)`
   (pigeonhole as on p. 86, using the zero count of item 1). With `T = e^{√log x}` and
   `q ⩽ e^{√log x}` this gives Theorem 12.4's error `x e^{−c√log x}`. This is the same
   method as the book's, stopped at `σ₁` instead of `−N − 1/2`.
3. *Goldfeld's argument with a shorter shift.* Shift to `Re s = −1/2` instead of `−1`, so
   `F(s + 1)` is needed only at `Re = 1/2`, where `|F| ≪ (q|t|)^{O(1)}` by partial
   summation; the price is `x^{−1/2}` instead of `x^{−1}`, absorbed by taking
   `x = c₂ q^{2c₁}`.

So the Gamma factor, the survey's named hardest step, is not needed at all on this route,
and no complex Stirling is formalised. The book's full explicit formula (Theorem 11.3)
is then not on the critical path; WS4's first line of it is still built, since
Theorem 12.4 starts from the same Perron step.

**5. Goldfeld's argument for Theorem 12.9 (pp. 125–126).** It uses
`F(s) = ζ(s)L(s, χ₁)L(s, χ)L(s, χχ₁)`, the Dedekind zeta function of the biquadratic
field `ℚ(√(ε q), √(ε₁ q₁))` (footnote 2, p. 126), with coefficients
`f = 1 ∗ χ ∗ χ₁ ∗ χχ₁ ⩾ 0` ("the easiest way to see this is by examining the logarithm of
its Dirichlet series"), a smooth `Φ` with `1_{[0,1]} ⩽ Φ ⩽ 1_{[0,2]}`, the sum
`S = Σ f(n)Φ(n/x)/n^{β₁}` with `S ⩾ 1`, Mellin inversion (Exercise 7.2(d)), the single
pole at `s = 1 − β₁` (since `F(β₁) = 0`), a shift to `Re s = −1` with Exercise 11.1 and
`|Φ̂(−1 + it)| ≪ (1 + |t|)^{−c₁−2}` (Exercise 7.2(c)), Lemma 11.2 for `L(1, χ₁)`,
and (12.11) `L(1, χ₁) ⩽ L′(σ, χ₁)(1 − β₁)`, `L′(σ, χ₁) ≪ log² q₁` for
`σ ⩾ 1 − 1/log q₁`.
What mathlib offers: `NumberField.dedekindZeta` (`NumberTheory/NumberField/DedekindZeta.lean`)
with its residue at `s = 1`, but no identification with a product of Dirichlet
`L`-functions; `quadraticChar`, `jacobiSym`, `ZMod.χ₄`, `ZMod.χ₈`, but no general
Kronecker symbol as a `DirichletCharacter`; `ArithmeticFunction.LSeries_mul` / `LSeries_convolution`
(`LSeries/Convolution.lean`) for products of `L`-series. **The positivity must be proved by
hand from multiplicativity**: at a prime `p` the local factor is
`∏_{ε∈{1, a, b, ab}} (1 − εX)^{−1}` with `a = χ(p)`, `b = χ₁(p) ∈ {0, ±1}`, and the four
cases (`a = b = 1`: `(1 − X)^{−4}`; `{a, b} = {1, −1}` or `a = b = −1`: `(1 − X²)^{−2}`;
`a = 0` or `b = 0`: `(1 − X)^{−1}(1 − cX)^{−1}` with `c ∈ {0, ±1}`) all have nonnegative
coefficients. The routes need only real characters as `DirichletCharacter`s with values
in `{0, ±1}`, not their identification with Kronecker symbols.

**Inputs not listed in the survey.** Two were found: the Pólya–Vinogradov inequality
(Lemma 11.2 and Theorem 12.8; the project does not have it, and the trivial bound
`|Σ_{n⩽y} χ(n)| ⩽ q` suffices for item 4's route at the cost of `q` in place of
`√q log q`, harmless for `q ⩽ (log x)^A`), and the smooth Mellin pair of Exercise 7.2
(Goldfeld). Both are recorded in the blueprint.

### §41.2 Perron's formula for Dirichlet series, as built (WS2)

`perronDirichlet` (`lean/PsiQ2/Analytic/PerronDirichlet.lean`) is the brief's draft statement
unchanged; the fallback (`α = θ + 1 + 1/log x` exactly) was not needed:

```
theorem perronDirichlet (A C θ : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hθ : -1 ≤ θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℕ → ℂ,
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n:ℝ) ^ θ * (1 + Real.log n) ^ A) →
      ∀ x T α : ℝ, 2 ≤ x → 2 ≤ T → θ + 1 + 1 / Real.log x ≤ α →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n)
          - (∫ t in (-T)..T, LSeries f (α + t * I) * (x:ℂ) ^ ((α:ℂ) + t * I) / ((α:ℂ) + t * I))
              / (2 * Real.pi)‖
        ≤ K * (x ^ α * Real.log x ^ (A + 1) / T + x ^ (α - 1) * Real.log x ^ A)
```

The witness is `K = C(172·4^A + 48(4(A+1))^A + 3^A)`, chosen before `f`, `x`, `T` and `α`;
it does not depend on `θ`.

**Mapping to Theorem 7.2 (p. 71).** The book's `(1/2πi)∫_{α−iT}^{α+iT} F(s) x^s/s ds` is
`(1/2π)∫_{−T}^{T} … dt` with `s = α + it`, the normalisation of `perronMean` (Brief 61).
`F` is mathlib's `LSeries f`. The sum `Σ_{n⩽x}` is `Σ_{1⩽n⩽⌊x⌋}`, which includes `n = x`;
the book's statement does the same, and the half-weight discrepancy at `n = x` is inside
the `x^{α−1}(log x)^A` term. The hypotheses are the book's: `x, T ⩾ 2`, `θ ⩾ −1`,
`α ⩾ θ + 1 + 1/log x`, `|f(n)| ⩽ C n^θ (log n + 1)^A` for `n ⩾ 1` (the value `f(0)` plays no
role, since `LSeries` ignores it), and the implied constant depends on `A` and `C` only, as
the book says.

**The proof, against pp. 78–80.** The interchange of the sum and the finite integral is
`integral_tsum_of_summable_integral_norm`, with each term's integral bounded by
`2T x^α ‖f(n)‖ n^{−α}/α` and `Σ ‖f(n)‖ n^{−α}` summable (`pd_mean_eq_tsum`). Pointwise,
`perron_lemma` at `y = n/x` (for `n ≠ x`) and `|1 − perronMean 1 α T| ⩽ 1` (for `n = x`)
give `pd_diff_le`. The book's split `E₁`–`E₄` becomes three regions (`pdErr_le_regions`):
`|n − x| ⩽ 1` (at most three terms, each `⩽ (2/x)(4 log x)^A`); `1 < |n − x| ⩽ x/2`, where
`|log(n/x)| ⩾ |n − x|/(2x)` and the book's dyadic count is replaced by the harmonic-type sum
`Σ_{n<M, n≠k} 1/|n − k| ⩽ 2(1 + log M)` (same order); and `|n − x| > x/2`, where
`|log(n/x)| ⩾ 1/3` and `Σ n^{−1−δ}(1 + log n)^A ⩽ 4(2(A+1))^A δ^{−A−1}` with
`δ = min(α − θ − 1, 1) ⩾ 1/(2 log x)`. These are derivations at the level of the book's
proof, not citations. Nothing is adapted from an external formalisation.

### §41.3 The residue lemma for rectangles, as built (WS3)

`lean/PsiQ2/Analytic/RectangleResidue.lean`. `rectBoundary f z w` is mathlib's boundary
expression (bottom, minus top, plus `I` times right, minus `I` times left), verbatim.

- `rectBoundary_inv_sub`: for `p` strictly inside (`InOpenRect z w p`), the boundary integral
  of `(s − p)⁻¹` is `2πi`. Translation to the origin, then real FTC on each side: the
  logarithmic parts cancel and the `arctan` parts pair to `2π`.
- `rectBoundary_pow_inv_sub`: for `j ⩾ 2` the boundary integral of `(s − p)^{−j}` is `0`, by
  the primitive `−(s − p)^{1−j}/(j − 1)` on the edges (`rectBoundary_eq_zero_of_primitive`).
- `rectBoundary_residue`: with `principalPart P J c s = Σ_{p∈P} Σ_{1⩽j⩽J} c(p, j)(s − p)^{−j}`,
  the poles strictly inside, `1 ⩽ J`, and `h` continuous on the closed rectangle and
  differentiable on the open one off a countable set, the boundary integral of
  `principalPart P J c + h` is `2πi Σ_{p∈P} c(p, 1)`.
- `rectBoundary_shift`: the same in the `(2π)⁻¹∫ dt` normalisation, for the rectangle
  `[β₁, β₂] × [−T, T]`.
- `perron_boundary_inv_of_rectBoundary`: the frozen `perron_boundary_inv` (Brief 61) recovered
  from `rectBoundary_inv_sub` at `p = 0`, as a consistency check.

**Representation of principal parts.** Explicit finite sums with coefficients
`c : ℂ → ℕ → ℂ`, so the residue at `p` is `c(p, 1)` by definition; no meromorphic-function
API, no general residue theorem. §41.1 item 2 found that the book's shifts meet only simple
poles; the higher-order case is proved anyway, as the brief asked.

### §41.4 Perron's formula for `ψ(x, χ)` (WS4, the stretch)

`perronPsiChi` (`lean/PsiQ2/Analytic/PerronPsiChi.lean`): for every Dirichlet character `χ`
of every modulus and `x, T ⩾ 2`, with `α = 1 + 1/log x`,
`‖Σ_{n⩽x} χ(n)Λ(n) − (1/2π)∫_{−T}^{T} (−L′/L)(α + it, χ) x^{α+it}/(α+it) dt‖ ⩽ K(x(log x)²/T + log x)`,
with `K = e·K₀` absolute (`K₀` the constant of `perronDirichlet` at `A = C = 1`). It is
`perronDirichlet` at `f = χΛ`, `θ = 0`, with `x^α = e·x`, `x^{α−1} = e`, and
`F = −L′/L` on `Re s > 1` from mathlib's `DirichletCharacter.LSeries_twist_vonMangoldt_eq`.
No zero of any `L`-function is used.

### §41.5 Audit and what is not claimed

`Audit/ObligationAuditBrief84.lean` lists seven headlines (`perronDirichlet`,
`rectBoundary_inv_sub`, `rectBoundary_pow_inv_sub`, `rectBoundary_residue`,
`rectBoundary_shift`, `perron_boundary_inv_of_rectBoundary`, `perronPsiChi`), each with no
premises; no existing baseline line changes. `siegelWalfisz_obligation` stays **open**.
Everything in this brief is unconditional complex analysis of general Dirichlet series and
explicit functions: nothing about the distribution of primes follows from it by itself, it
is a formalisation of textbook material and not new, and nothing here is about Sophie
Germain primes. `gen_endpoints` gets no new row: it maps endpoints of the Chen and
Bombieri–Vinogradov chains, and these are analytic lemmas on the way to one.

## §42 Brief 85 — Siegel–Walfisz, part 2: `L(s, χ)` on `Re s > 0`, uniform bounds, the half-plane `Re s > 1`

### §42.1 The continuation by partial summation (WS1)

`lean/PsiQ2/Analytic/LFunctionBounds.lean`. With `S_χ(m) = Σ_{1⩽n⩽m} χ(n)` (`charSum`):
- `charSum_norm_le`: for non-principal `χ` mod `q ⩾ 1`, `‖S_χ(m)‖ ⩽ q` for every `m` (and
  `charSum_real_norm_le` at a real length `⌊y⌋₊`). The constant is `q`, not `φ(q)`: the sum
  over any `q` consecutive integers is the sum over `ZMod q`, which vanishes
  (`MulChar.sum_eq_zero_of_ne_one`), and the remainder has at most `q − 1` terms.
- `Lps χ s = Σ_{m⩾0} S_χ(m + 1)((m + 1)^{−s} − (m + 2)^{−s})`, the **discrete Abel form**
  (option (a)). I chose it because it needs only the termwise bound
  `‖n^{−s} − (n + 1)^{−s}‖ ⩽ ‖s‖ n^{−σ−1}` (mean value theorem, `lb_cpow_step_le`) and the
  locally uniform limit theorem (`differentiableOn_tsum_of_summable_norm`), with no
  differentiation under an integral sign. `differentiableOn_Lps`: complex-differentiable on
  `Re s > 0`.
- **The identification**, as built:
  ```
  theorem LFunction_eq_Lps {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
      {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.LFunction χ s = Lps χ s
  ```
  On `Re s > 1` both sides equal `LSeries ↗χ s` (`LFunction_eq_LSeries`, and Abel summation
  of the partial sums with the boundary term `S_χ(N)(N + 1)^{−s} → 0`, `LSeries_eq_Lps`);
  both are differentiable on the connected open half-plane; uniqueness of analytic
  continuation (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, base point `2`)
  finishes it. It did not need splitting.

### §42.2 Upper bounds on `Re s ⩾ σ₀`, uniform in the modulus (WS2)

Each constant is chosen before `q`, `χ` and `s` and depends only on `σ₀`:
- `LFunction_norm_le_nonprincipal` (**B1**): `‖L(s, χ)‖ ⩽ K q (‖s‖ + 2)` for every `q ⩾ 1`,
  non-principal `χ` mod `q`, `Re s ⩾ σ₀`; `K = 1 + 1/σ₀`, from
  `‖Lps‖ ⩽ q‖s‖ Σ n^{−σ₀−1} ⩽ q‖s‖(1 + 1/σ₀)`.
- `sub_one_mul_riemannZeta_norm_le`: `‖(s − 1)ζ(s)‖ ⩽ K (‖s‖ + 2)²` for `s ≠ 1`,
  `Re s ⩾ σ₀`; `K = 2 + 1/σ₀`. The discrete analogue with `⌊y⌋` in place of `S_χ`: the
  series `zetaReg s = Σ_m [(s − 1)(m+1)^{−s} − ((m+1)^{1−s} − (m+2)^{1−s})]` has terms of norm
  at most `‖s − 1‖‖s‖(m+1)^{−σ−1}` (a second-order mean value bound, `zetaRegTerm_norm_le`).
  On `Re s > 1` the bracket telescopes to `1`, so `1 + zetaReg = (s − 1)ζ(s)`; on `Re s > 0`
  the identity holds with mathlib's entire `LFunctionTrivChar₁ 1` by uniqueness of
  continuation on the (unpunctured) half-plane, which avoids the removable singularity at 1.
- `sub_one_mul_LFunction_one_norm_le`: `‖(s − 1)L(s, χ₀)‖ ⩽ K q (‖s‖ + 2)²` with the same
  `K`, from `LFunctionTrivChar_eq_mul_riemannZeta` and
  `‖∏_{p∣q}(1 − p^{−s})‖ ⩽ ∏_{p∣q} p ⩽ q` (`lb_euler_factor_norm_le`).

The exponents are the plan's. No statement here mentions `LSeries` on `Re s ⩽ 1`.

### §42.3 The half-plane `Re s > 1` (WS3)

`lean/PsiQ2/Analytic/LFunctionRightHalf.lean`; every modulus `q ⩾ 1` and every `χ`, principal
included. `zetaSumReal σ = Σ n^{−σ}`, with `zetaSumReal σ ⩽ σ/(σ − 1)` and
`(zetaSumReal σ : ℂ) = ζ(σ)`.
- `LFunction_norm_ge_right` (**B2**): `‖L(s, χ)‖ ⩾ (σ − 1)/σ`. The constant is
  `(σ − 1)/σ`, twice the plan's `(σ − 1)/(2σ)`. The proof is not the Euler product but
  mathlib's `L(s, χ)·Σ μ(n)χ(n)n^{−s} = 1` (`LSeries.mul_mu_eq_one`), with the second factor
  of norm at most `Σ n^{−σ}`.
- `LFunction_norm_le_right`: `‖L(s, χ)‖ ⩽ Σ n^{−σ} ⩽ σ/(σ − 1)`.
- `logDeriv_LFunction_norm_le`: `‖L′(s, χ)/L(s, χ)‖ ⩽ Σ Λ(n)n^{−σ}` (`vmSum`), stated for
  `LFunction` and identified with the `LSeries` forms on a neighbourhood of `s`; and
  `vmSum_eq`: `Σ Λ(n)n^{−σ} = −ζ′(σ)/ζ(σ)`.
- `vmSum_le_pole` (and `neg_logDeriv_riemannZeta_le`, the same in the `ζ` form): there is an
  absolute `K` with `Σ Λ(n)n^{−σ} ⩽ 1/(σ − 1) + K` for `1 < σ ⩽ 2`. With `h(s) = (s − 1)ζ(s)`
  (mathlib's entire `LFunctionTrivChar₁ 1`), `−ζ′/ζ(σ) = 1/(σ − 1) − h′(σ)/h(σ)`, and `h′/h`
  is continuous on `[1, 2]` because `h(1) ≠ 0` (`LFunctionTrivChar₁_apply_one_ne_zero`) and
  `ζ(σ) ≠ 0` for `σ > 1`; a continuous function on a compact interval is bounded. `K` is not
  explicit.

### §42.4 Stage E: the source search and a paper derivation of E3 (WS4)

**The search, option (a).** I looked for an opened source that estimates `ψ(x, χ)` or
`ψ(x; q, a)` with error `x e^{−c√log x}`, uniformly in `q`, by shifting a truncated Perron
integral into a zero-free region (rather than through an explicit formula), with the
exceptional zero treated as a residue. I found none.
- GSM 203, Theorem 8.1 (p. 84): its proof (pp. 84–91) goes through the explicit formula (5.11)
  and bounds the sum over zeros with Theorem 8.3. Theorem 12.4 (p. 121) goes through (11.5)
  in the same way (§41.1).
- GSM 203, Exercise 8.4(d) (p. 93): prove `Σ_{n⩽x} μ(n) ≪ x e^{−c₂√log x}`, with the hint to
  start from Theorem 7.2 at `α = 1 + 1/log x` and move the contour into the zero-free region,
  using the bounds of parts (a)–(c) for `ζ′/ζ` and `log ζ` there. This is the Stage E
  structure, but for `ζ` only: no character, no uniformity in `q`, no exceptional zero.
- Davenport, *Multiplicative Number Theory*, ch. 20 (pp. 121–122): `ψ(x, χ)` is estimated from
  the truncated explicit formula of ch. 19, `ψ(x, χ) = −x^{β₁}/β₁ − Σ_{|γ|<T} x^ρ/ρ + R(x, T)`,
  with the zeros bounded by the zero-free region. A sum over zeros, not a shift.
- A web search for openly available lecture notes returned tables of contents only
  (MIT 18.785 lecture 18; Maga, CEU; UBC Math 539; UCLA 205A; Leiden, ch. 7, which refers to
  Davenport). I did not open them, so they are recorded as unchecked, not as sources.

**So option (b): a paper derivation of E3**, to the level of detail of a textbook proof.
Brief 88 will formalise it. Everything here is a derivation, not a citation.

*Notation.* `q ⩾ 1`, `χ` mod `q`, `x ⩾ 3`, `2 ⩽ T ⩽ x`, `L := log(q(T + 2))`,
`α := 1 + 1/log x`. `δ_χ = 1` if `χ = χ₀` and `0` otherwise, `ε_χ = 1` if `χ = χ₁`
(the exceptional character, if there is one) and `0` otherwise.

*Assumptions, from Stages B and Z (Briefs 86–87).*
- **(Z1)** There is an absolute `c₁ ∈ (0, 1/10]` such that every zero `ρ = β + iγ` of
  `L(s, χ)` with `|γ| ⩽ T + 1` satisfies `β < 1 − c₁/L`, except possibly one real simple zero
  `β₁` of one real non-principal `χ₁`.

  *Built (Brief 87, §44).* (Z1) holds with `c₁ = zfC1` (`≤ 1/200`): `zf_core_shape` and
  `zf_core_unique` give it for every `q ⩾ 1` with `log(q(|γ| + 2))` in place of `L`, and for
  `|γ| ⩽ T + 1`, `log(q(|γ| + 2)) ⩽ log(q(T + 3)) ⩽ 2L`, so `1 − β > 1/(2M²L) = c₁/L`; for
  `q ⩾ 3` it is also `theorem12_3` with `exceptionalZero_option`, as
  `log(q max{1, |γ|}) ⩽ L`.
- **(B4′)** There is an absolute `K` such that for every `s = σ + it` with
  `1 − c₁/(2L) ⩽ σ ⩽ α` and `|t| ⩽ T`:
  `|−(L′/L)(s, χ) − δ_χ/(s − 1) + ε_χ/(s − β₁)| ⩽ K L²`.

  (B4′) is what B3–B4 (in the form Brief 86 proves) and Z1 give. Brief 86's B4 is centred
  at `w₀ = 1 + η + it` with `η = 1/10` and radius `1/5`, at every height `t`: for
  `‖s − w₀‖ ⩽ 1/5`, `−L′/L(s, χ)` differs by at most `K log(q(|t| + 2))` from
  `δ_χ/(s − 1) − Σ_ρ m(ρ)/(s − ρ)`, the sum over the zeros in `closedBall w₀ (2/5)`, of which
  there are at most `K log(q(|t| + 2))` (B3). Those discs cover the rectangle: a point
  `s = σ + it` with `9/10 ⩽ σ ⩽ 13/10` lies within `1/5` of `11/10 + it`, and the rectangle
  `[1 − c₁/(2L), 1 + 1/log x] × [−T, T]` has `1 − c₁/(2L) ⩾ 1 − 1/20` (as `c₁ ⩽ 1/10` and
  `L ⩾ log 4 > 1`) and `1 + 1/log x ⩽ 13/10` once `log x ⩾ 5`. So no lower bound on `L` is
  needed: the error is `K log(q(|t| + 2)) ⩽ K L`, absolute. (Brief 85's draft centred the
  disc at `1 + 1/L`, which does not reach `σ ⩽ 1 + 1/log x` when `L` is small; corrected
  after the Brief 85 scoring, point 1.) Every zero except `β₁` has `β < 1 − c₁/L`, so
  `|s − ρ| ⩾ c₁/(2L)` when `σ ⩾ 1 − c₁/(2L)`, and each of those terms is at most `2L/c₁`. This works at **every**
  height `t`, so the plan's E1 (choosing `T′ ∈ [T, T + 1]` away from the ordinates of zeros)
  is not needed on this route: the whole rectangle lies inside the zero-free region. E1 is
  needed only when the contour crosses zeros, as in the explicit-formula proofs.

*Step 1, Perron (P6, built).* `perronPsiChi` gives
`ψ(x, χ) = (1/2πi) ∫_{α−iT}^{α+iT} F(s) ds + O(x log²x/T + log x)`, with
`F(s) = −(L′/L)(s, χ) x^s/s`.

*Step 2, the left edge, including the case `β₁` close to it.* Put `a = 1 − c₁/(2L)` and
`b = 1 − c₁/(3L)`. If `χ = χ₁` and `|β₁ − a| < c₁/(12L)`, take `σ₁ := b`; otherwise take
`σ₁ := a`. In either case `σ₁ ⩾ 1 − c₁/(2L)`, so (B4′) holds on `[σ₁, α] × [−T, T]`, and if
`χ = χ₁` then `|σ₁ − β₁| ⩾ c₁/(12L)`. (If `|β₁ − a| < c₁/(12L)` then
`β₁ < a + c₁/(12L) = 1 − 5c₁/(12L)`, so `|b − β₁| > c₁/(12L)`.) In particular this covers
`β₁` within `1/log x` of the first choice of edge, however small `1/log x` is: the switch
keeps `β₁` at distance `⩾ c₁/(12L)` from the edge actually used. Also `σ₁ ⩾ 1/2`, since
`c₁/(2L) ⩽ 1/2`.

*Step 3, the rectangle and the residues (P4–P5, built).* On the rectangle
`R = [σ₁, α] × [−T, T]`, `F` is meromorphic. Its only possible poles are:
- `s = 1` when `χ = χ₀`, with principal part `x/(s − 1)` (residue `x`);
- `s = β₁` when `χ = χ₁` and `β₁ > σ₁`, with principal part `−(x^{β₁}/β₁)/(s − β₁)`;
- not `s = 0`, since `σ₁ ⩾ 1/2`.

Any other pole would be a zero of `L(s, χ)` in `R`, which (Z1) excludes. Both poles are
simple, so `h := F − δ_χ x/(s − 1) + ε_χ 1_{β₁>σ₁}(x^{β₁}/β₁)/(s − β₁)` has removable
singularities and is holomorphic on a neighbourhood of `R`. This is exactly the
representation `principalPart P 1 c + h` that `rectBoundary_residue` takes, with
`P ⊆ {1, β₁}` and `c(1, 1) = x`, `c(β₁, 1) = −x^{β₁}/β₁`. `rectBoundary_shift` then gives
`(1/2πi)∫_{α−iT}^{α+iT} F = δ_χ x − ε_χ 1_{β₁>σ₁} x^{β₁}/β₁ + (1/2πi)∫_{σ₁−iT}^{σ₁+iT} F + H`,
where `H` is the pair of horizontal integrals.

*Step 4, the horizontal sides.* For `|t| = T` and `σ₁ ⩽ σ ⩽ α`, (B4′) and `T ⩾ 2` give
`|L′/L(s, χ)| ⩽ K L² + 1/|s − 1| + 1/|s − β₁| ⩽ K L² + 2`. Also `|x^s/s| ⩽ x^α/T = e x/T`.
The length is `α − σ₁ ⩽ 1`. Hence `|H| ⩽ (1/π)(K L² + 2) e x/T ≪ L² x/T`.

*Step 5, the left side.* On `s = σ₁ + it`, `|t| ⩽ T`:
- `|L′/L| ⩽ K L² + δ_χ/|s − 1| + ε_χ/|s − β₁| ⩽ K L² + 3L/c₁ + 12L/c₁ ≪ L²`, since
  `|s − 1| ⩾ 1 − σ₁ ⩾ c₁/(3L)` and `|s − β₁| ⩾ |σ₁ − β₁| ⩾ c₁/(12L)`;
  (corrected from `2L/c₁` after the Brief 85 scoring, point 2: when `σ₁ = b`,
  `1 − σ₁ = c₁/(3L)`.)
- `|x^s| = x^{σ₁}`;
- `∫_{−T}^{T} dt/|σ₁ + it| ⩽ 2 + 2 log T`.

Hence the left integral is `≪ x^{σ₁} L² log T`, where `x^{σ₁} ⩽ x·exp(−c₁ log x/(3L))`.

*Step 6, E3 and the choice of `T`.* If `χ = χ₁` and `β₁ ⩽ σ₁`, the term `x^{β₁}/β₁` is not a
residue, but it is at most `2x^{σ₁}`, inside the Step 5 error. So in every case
`ψ(x, χ) = δ_χ x − ε_χ x^{β₁}/β₁ + O(L² x/T + x log²x/T + x^{σ₁} L² log T + log x)`,
which is the plan's E3. Now take `T = exp(√log x)` and `q ⩽ exp(√log x)`, so that
`L ⩽ 2√log x + 1 ⩽ 3√log x`. Then:
- `x^{σ₁} ⩽ x·exp(−(c₁/9)√log x)`;
- `L² log T ⩽ 9(log x)^{3/2}`;
- `L² x/T` and `x log²x/T` are both `⩽ 9 x (log x)² e^{−√log x}`.

Since `(log x)^{2} e^{−u√log x} ≪_u e^{−(u/2)√log x}`, this gives
`|ψ(x, χ) − δ_χ x + ε_χ x^{β₁}/β₁| ⩽ K′ x exp(−c₃√log x)` with `c₃ = c₁/18`,
uniformly for `q ⩽ exp(√log x)` and every `χ` mod `q`. `K′` depends only on `c₁` and `K`, so it
is absolute.

*What this needs that is not yet built:* (Z1) (Brief 87) and (B4′), that is B3–B4 with Z1
(Briefs 86–87). P1, P4–P6 are built (Brief 84). E4 then follows by orthogonality as in the
plan, with the trivial bound when `q > e^{√log x}`.

### §42.5 Audit and what is not claimed

`Audit/ObligationAuditBrief85.lean` lists twelve headlines: `charSum_norm_le`,
`differentiableOn_Lps`, `LFunction_eq_Lps`, `LFunction_norm_le_nonprincipal`,
`sub_one_mul_riemannZeta_norm_le`, `sub_one_mul_LFunction_one_norm_le`,
`LFunction_norm_ge_right`, `LFunction_norm_le_right`, `logDeriv_LFunction_norm_le`,
`vmSum_eq`, `vmSum_le_pole` and `neg_logDeriv_riemannZeta_le`, each with no premises; no
existing baseline line changes, and `siegelWalfisz_obligation` stays **open**. These are
classical facts about `L`-functions, proved unconditionally; nothing about the distribution
of primes follows from them by themselves, they are a formalisation and not new, and nothing
here is about Sophie Germain primes. `gen_endpoints` gets no new row (analytic lemmas, not
endpoints).

## §43 Brief 86: Landau's lemma, zeros near `Re s = 1`, and Lemma 12.2

**Unconditional, and `siegelWalfisz_obligation` stays open.** Brief 86 builds B3–B5 of Stage B
of `docs/siegel_walfisz_plan.md`. Everything is machine-checked, with no hypotheses; nothing
about the distribution of primes follows from it by itself.

### §43.1 Landau's lemma (`Analytic/LandauLemma.lean`)

Source: Koukoulopoulos, GSM 203, Lemma 8.5 (book p. 89) and Lemma 8.6 (p. 90), read at the
page. Lemma 8.5 bounds `|f^{(k)}(z)| ⩽ 8k!M/(δ^{k+1}R^k)` for `|z| ⩽ (1 − δ)R`, from
`Re f ⩽ M` on `|z| = R` and `f(0) = 0`, by the coefficient argument; at `k = 1`, `δ = 1/2` that
is `32M/R`. Lemma 8.6(a): if `g` is analytic in `|z| ⩽ 4R`, `g(0) ≠ 0` and
`|g| ⩽ e^M|g(0)|` on `|z| = 4R`, then `|g′/g(z) − Σ_{|z_ℓ| ⩽ 2R} 1/(z − z_ℓ)| ⩽ 16M/R` for
`|z| ⩽ R`. Lemma 8.6(b): from the bound on `|z| = 2R`, at most `2M` zeros in `|z| ⩽ R`.

As built:
- `borelCaratheodory_deriv`: `f` holomorphic on `ball c R`, `Re f ⩽ M` there, `f c = 0`,
  `0 < M` ⇒ `‖f′ z‖ ⩽ 24M/R` for `‖z − c‖ ⩽ R/2`. Route: mathlib's
  `Complex.borelCaratheodory_zero` (the value bound `2M r/(R − r)`) at radius `3R/4`, then
  Cauchy's estimate `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on circles of radius
  `R/4`. Not the coefficient argument.
- `landau_divide`: `g = P·G` on `closedBall c (4R)`, `P` the factorized rational function
  `∏ᶠ u, (· − u)^{m(u)}` of the zeros in `closedBall c (2R)` (`m = MeromorphicOn.divisor`),
  `G` analytic near `closedBall c (4R)` and non-vanishing on `closedBall c (2R)`. Route:
  mathlib's `MeromorphicOn.extract_zeros_poles` on `closedBall c (4R)`, with the zeros in the
  annulus put back; the codiscrete equality is upgraded to equality on the open ball by
  continuity at each point, then to the closed ball by closure.
- `landau_lemma` (8.6(a)): the book's hypotheses with `0 < M`; constant `12` in place of `16`.
  Route: `‖G/G(c)‖ ⩽ e^M` on the sphere (each factor has `‖c − u‖ ⩽ 2R ⩽ ‖z − u‖`), the maximum
  principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`), a holomorphic logarithm `H` of
  `G/G(c)` on `ball c (2R)` (`DifferentiableOn.isExactOn_ball`, then `G·e^{−H}` constant), and
  `borelCaratheodory_deriv` at radius `2R`.
- `landau_zero_count` (8.6(b) in the form needed): from the bound on `sphere c (4R)`, the zeros
  in `closedBall c (2R)` number at most `M / log 2` (mathlib's `AnalyticOnNhd.sum_divisor_le`).
  The radii differ from the book's (`2R` and `4R` in place of `R` and `2R`); the ratio is the
  same and `1/log 2 < 2`.

### §43.2 B3 and B4 (`Analytic/LFunctionZeros.lean`)

`lzeroFn χ` is `L(s, χ)` for `χ ≠ 1` and mathlib's `LFunctionTrivChar₁ q`, `(s − 1)L(s, χ₀)`,
for `χ = 1`. It is entire, non-zero at `s = 1` (`lzeroFn_at_one_ne_zero`), and away from `1`
has the same zeros as `L(s, χ)` with the same orders (`lzeroFn_eq_zero_iff`,
`lzeroFn_analyticOrderAt_eq`). So "the zeros of `L(s, χ)` in a disc, with multiplicity" is the
divisor of `lzeroFn χ` on that disc, in the principal case too.

Setup: `w₀ = 1 + η + it`, `0 < η ⩽ 1/10`, Landau with `c = w₀`, `R = 1/5`. On
`sphere w₀ (4/5)`, `Re s ⩾ 1/5 + η` and `‖s‖ + 2 ⩽ |t| + 4`, so Brief 85's bounds at `σ₀ = 1/5`
give `‖lzeroFn χ‖ ⩽ K q (|t| + 4)²` (at `s = 1` itself, `‖∏_{p|q}(1 − 1/p)‖ ⩽ 1`); at the centre
`‖lzeroFn χ (w₀)‖ ⩾ η²/2` from `LFunction_norm_ge_right`. So
`M = K′(log(q(|t| + 2)) + log(1/η))` works (`lzero_landau_bound`).
- `lzero_count` (B3): `Σᶠ ρ, divisor (lzeroFn χ) (closedBall w₀ (2/5)) ρ ⩽
  K(log(q(|t| + 2)) + log(1/η))`.
- `lzero_logDeriv` (B4): for `‖s − w₀‖ ⩽ 1/5`, `s ≠ 1`, `L(s, χ) ≠ 0`:
  `‖L′/L(s, χ) + 1_{χ=1}/(s − 1) − Σᶠ ρ, m_χ(ρ)/(s − ρ)‖ ⩽ K(log(q(|t| + 2)) + log(1/η))`,
  the sum over the zeros in `closedBall w₀ (2/5)`.
- `lzero_logDeriv_tenth`: the case `η = 1/10`, centre `11/10 + it`, error `K log(q(|t| + 2))`;
  `strip_mem_tenth_disc`: every `σ + it` with `9/10 ⩽ σ ⩽ 13/10` lies within `1/5` of
  `11/10 + it`. This is the form §42.4's (B4′) cites.

**Imprimitive characters need no primitive reduction.** Brief 85's bounds hold for every
character of every modulus, and the zeros counted are those of `L(s, χ)` itself. The extra
zeros of an imprimitive `L(s, χ)`, from the Euler factors `1 − χ*(p)p^{−s}` with `p | q`, lie on
`Re s = 0`, outside every disc used here.

### §43.3 B5, Lemma 12.2 (`lemma12_2`)

Source: Koukoulopoulos, Lemma 12.2 (book p. 119), read at the page: for `s = σ + it`, `σ` in
`[1, 2]`, and `Z` a sublist of the non-trivial zeros with `|γ − t| ⩽ 1` (possibly with
repetitions),
`−Re L′/L(s, χ) ⩽ Re 1_{χ=χ₀}/(s − 1) − Σ_{ρ∈Z} Re 1/(s − ρ) + O(log(q|t| + 2q))`; the proof
passes to the primitive character inducing `χ` (12.1), at a cost `O(log q)`, and uses
`Re 1/(s − ρ) ⩾ 0` for `β ⩽ 1`.

As built: for `1 < σ ⩽ 6/5` and any `m′ : ℂ → ℝ` with `0 ≤ m′ ≤ m_χ` on the zeros in
`closedBall (11/10 + it) (2/5)`,
`−Re L′/L(s, χ) ⩽ Re(1_{χ=1}/(s − 1)) − Σᶠ ρ, m′(ρ) Re(1/(s − ρ)) + K log(q(|t| + 2))`. Route:
`lzero_logDeriv_tenth`, and `Re ρ < 1` for every zero (`LFunction_ne_zero_of_one_le_re`), so
`Re 1/(s − ρ) > 0`. The error is the book's, since `log(q|t| + 2q) = log(q(|t| + 2))`.

*Comparison with the book, and why the disc suffices.* The book's `Z` ranges over zeros with
`|γ − t| ⩽ 1` and `σ ∈ [1, 2]`; here the zeros are those with `|ρ − (11/10 + it)| ⩽ 2/5` (so
`|γ − t| ⩽ 2/5` and `β ⩾ 7/10`) and `σ ∈ (1, 6/5]`. Theorem 12.3's proof (pp. 119–121, read at
the page) takes a zero `ρ = β + iγ` with `β ⩾ 1 − c₁/L_γ`, `L_t = log(q max{|t|, 1})`,
`c₁ = 1/M²`, sets `σ = 1 + 1/(M L_γ)`, and applies Lemma 12.2 at height `2γ` with `Z = ∅` (for
`χ²`) and at height `γ` with `Z = {ρ}`, `{ρ, ρ}` (a multiple real zero) or `{ρ, ρ̄}` (a real
character, `0 < |γ| ⩽ 1/(2M log q)`). For large `M`, as the proof takes it, `σ ⩽ 6/5` (as
`M L_γ ⩾ 5`), and `ρ`, and `ρ̄` in the last case, lie within `2/5` of `11/10 + iγ`, since
`11/10 − β ⩽ 1/10 + 1/(M² L_γ)` and `2|γ| ⩽ 1/(M log q)`. Taking `m′` to be the multiplicity
of `Z` (at most `m_χ`) gives each use. No primitive reduction is needed (§43.2).

### §43.4 Audit and what is not claimed

`Audit/ObligationAuditBrief86.lean` lists seven headlines: `borelCaratheodory_deriv`,
`landau_lemma`, `landau_zero_count`, `lzero_count`, `lzero_logDeriv`, `lzero_logDeriv_tenth`
and `lemma12_2`, each with no premises; no existing baseline line changes, and
`siegelWalfisz_obligation` stays **open**. Nothing from PrimeNumberTheoremAnd was adapted.
These are classical facts of complex analysis and about `L`-functions, proved unconditionally;
nothing about the distribution of primes follows from them by themselves, they are a
formalisation and not new, and nothing here is about Sophie Germain primes. `gen_endpoints`
gets no new row (analytic lemmas, not endpoints).

## §44 Brief 87: the zero-free region (Theorem 12.3), Landau's theorem and Page's corollary

Everything in this section is machine-checked and unconditional, in
`Analytic/ZeroFreeRegion.lean`. `siegelWalfisz_obligation` stays **open**. Book pages are
GSM 203 (Koukoulopoulos), read at the page: Theorem 12.3 and its proof (pp. 119–121), Theorem
12.5 (p. 123), Corollary 12.7 (p. 124) and, for `ζ`, Theorem 8.3.

### §44.1 WS1: the positivity inequalities on `Re s > 1`

Write `P(ψ, s) := −Re L′/L(s, ψ)` (`negLogDerivRe`). On `Re s > 1`,
`−L′/L(s, ψ) = Σ ψ(n)Λ(n)n^{−s}` (mathlib's `LSeries_twist_vonMangoldt_eq`). The project uses
the classical form, not the book's `D_σ` form (the distance of (8.4)): term by term,
`Re ψ(n)n^{−it} = |ψ(n)| cos θ_n`, and `3 + 4 cos θ + cos 2θ = 2(1 + cos θ)² ⩾ 0`.
- `three_four_one`: `0 ⩽ 3P(1, σ) + 4P(χ, σ + iγ) + P(χ², σ + 2iγ)` for `σ > 1`.
- `pair_inequality`: for real `χ₁, χ₂` mod `q`, `0 ⩽ P(1) + P(χ₁) + P(χ₂) + P(χ₁χ₂)` at real
  `σ > 1`, from `(1 + χ₁(n))(1 + χ₂(n)) ⩾ 0`; `pair_inequality_lift` is the same for the lifts
  of `χ₁` mod `q₁`, `χ₂` mod `q₂` to a common multiple; `pair_inequality_one` is
  `0 ⩽ P(1) + P(χ)` for real `χ`.
- `principal_bound`: `P(ψ, σ) ⩽ 1/(σ − 1) + K₀` on `(1, 2]`, uniform in `q` and `ψ`.
- `lift_logDeriv_bound`: `‖L′/L(χ↑Q, s) − L′/L(χ, s)‖ ⩽ log Q` on `Re s > 1` for `q | Q`,
  through the Euler factors `1 − χ(p)p^{−s}`, `p | Q`, each contributing at most `log p`.

### §44.2 WS2–WS3: the proof of Theorem 12.3

*Constants.* `K` is Lemma 12.2's (`lemma12_2`, Brief 86), `K₀` is `principal_bound`'s,
`K₁ := 6K₀ + 6K`, `r > 0` is the radius of a punctured disc about `1` on which `ζ` has no zero
(`zeta_punctured_disc`, from mathlib's `riemannZeta_residue_one`), and
`M := 10 + 4K₁ + 10/r` (`zfM`). `c₁ := 1/(2M²)` (`zfC1`, at most `1/200`). **None of these is an
explicit numeral**: `K`, `K₀` come from existence proofs, and `r` from a limit. They are
absolute: none depends on `q`, `χ` or `t`.

*The core region.* With `ℓ := log(q(|γ| + 2))`, a zero `ρ = β + iγ ≠ 1` of `L(s, χ)` (any
`q ⩾ 1`) with `1 − β ⩽ 1/(M²ℓ)` is in the core region. Take `σ := 1 + 1/(Mℓ)` and
`u := σ − β`, so `u ⩾ 1/(Mℓ)` and `u M²ℓ ⩽ M + 1`. The cases follow the book's proof:
- `zf_case_341`: `three_four_one`, with Lemma 12.2 at height `γ` and `Z = {ρ}` for `χ`, at height
  `2γ` and `Z = ∅` for `χ²`, and `principal_bound` for `χ₀`, gives `4/u ⩽ (7M/2 + K₁)ℓ` whenever
  the poles contribute at most `Mℓ/2`, which is impossible (`zf_num_341`).
- `zf_shape_ne_one`: `χ ≠ χ₀`. If `|γ| ⩾ 4/(Mℓ)` the poles are small and `zf_case_341`
  applies; otherwise `‖ρ − 1‖ < 10/M ⩽ r`, and `ρ` is a zero of `ζ` (the extra Euler factors
  vanish only on `Re s = 0`, `zf_principal_zero_zeta`), contradicting the punctured disc. The
  book treats `χ₀` by Theorem 8.3 for `ζ`; this is the same use of the pole at `1`.
- `zf_shape_sq`: `χ² = χ₀` (otherwise both poles vanish).
- `zf_shape_real`: `γ = 0`. If `|γ| ⩾ 1/(2Mℓ)`, `zf_case_341`; otherwise `ρ` and `ρ̄` are both
  zeros (`zf_conj_zero`), and `pair_inequality_one` with Lemma 12.2 at `t = 0` and `Z = {ρ, ρ̄}`
  gives `2u/(u² + γ²) ⩽ (M + K₁)ℓ` with `4γ² ⩽ (1/(Mℓ))²`, which is impossible
  (`zf_num_conj`). The book's threshold is `|γ| ⩽ 1/(2M log q)`; the one used here is
  `1/(2Mℓ)`, the same argument with `log q` replaced by `ℓ`.
- `zf_shape_simple`: the zero is simple. With `Z = {ρ, ρ}`, `2/u ⩽ (M + K₁)ℓ`, impossible
  (`zf_num_pair`).
- `zf_core_unique`: two real zeros `β₁, β₂` of `χ₁, χ₂` mod `q` in the core region (at
  `ℓ = log 2q`) are the same zero of the same character: if `χ₁ ≠ χ₂` then `χ₁χ₂ ≠ χ₀` and
  `pair_inequality` gives `1/u₁ + 1/u₂ ⩽ (M + K₁)ℓ` (`zf_case_pair`); if `χ₁ = χ₂` and
  `β₁ ≠ β₂`, `pair_inequality_one` with `Z = {β₁, β₂}` gives the same (`zf_case_two_real`).

*The book's region.* For `q ⩾ 3`, `log(q(|t| + 2)) ⩽ 2 log(q max{1, |t|})`, so the region
`ℛ_q`: `σ ⩾ 1 − c₁/log(q max{1, |t|})` lies inside the core region (`zf_region_le_core`).
`InZeroRegion c χ ρ` says `ρ ≠ 1`, `Re ρ ⩾ 1 − c/log(q max{1, |Im ρ|})` and `L(ρ, χ) = 0`.

### §44.3 The headlines of WS2–WS3

- `zeta_zeroFreeRegion`: there is `c > 0` (`1/M²`) with `ζ(β + iγ) = 0`, `β + iγ ≠ 1`
  implying `β < 1 − c/log(|γ| + 2)`. The case `q = 1` of the core, through `LFunction_modOne_eq`.
  Its constant is not explicit (above).
- `principal_zeroFreeRegion`: for `q ⩾ 3`, no zero `ρ ≠ 1` of `L(s, χ₀)` lies in `ℛ_q`.
- `theorem12_3` (Z1): `∃ c₁ > 0`, for every `q ⩾ 3`, (i) every `(χ, ρ)` with
  `InZeroRegion c₁ χ ρ` has `χ ≠ 1`, `χ² = 1`, `Im ρ = 0` and
  `analyticOrderAt (LFunction χ) ρ = 1`; (ii) any two such pairs, over all characters mod
  `q`, are equal. Both clauses of the book's statement, with the guard `ρ ≠ 1`. This is not
  weakened: "at most one zero of `∏_χ L(s, χ)` in `ℛ_q`" is clause (ii), counting the zero
  once, and its simplicity is clause (i).
- `exceptionalZero_option`: the same `c₁`, and for each `q ⩾ 3` an
  `E : Option (ExceptionalData c₁ q)` (fields: `χ` real and non-principal, `β ∈ (0, 1)`,
  `L(β, χ) = 0`, `analyticOrderAt = 1`, `β ⩾ 1 − c₁/log q`) such that every zero `ρ ≠ 1` of
  every `L(s, χ)` mod `q` has `Re ρ < 1 − c₁/log(q max{1, |Im ρ|})` or is `E`'s zero of `E`'s
  character. The exceptional zero is not excluded; whether it exists is not decided.

### §44.4 WS4: Landau's Theorem 12.5 and Page's Corollary 12.7

*Landau (p. 123).* The book states: two real non-principal characters not induced by the same
primitive character, with real zeros `β₁, β₂`, have `min{β₁, β₂} ⩽ 1 − c/log(q₁q₂)`, and leaves
the proof as an exercise, starting from (12.7). The details as built (`zf_landau`):
1. Lift `χ₁` mod `q₁` and `χ₂` mod `q₂` to `Q = q₁q₂` (`changeLevel`). The lifts `ψ₁, ψ₂` are
   real and non-principal, and `L(β_i, ψ_i) = 0` since the extra Euler factors are finite
   (`LFunction_changeLevel`).
2. The hypothesis, in Lean: `ψ₁ψ₂ ≠ 1`. For real characters this is "not induced by the same
   primitive character": `ψ₁ψ₂ = 1` iff `ψ₁ = ψ₂⁻¹ = ψ₂` iff the lifts agree, and two
   characters induce the same character at a common level exactly when their primitive
   characters are equal (`changeLevel_injective`, `conductor_changeLevel`).
3. If both `β_i > 1 − c₁/log Q`, then `1 − β_i ⩽ 1/(M² log 2Q)` (as `log 2Q ⩽ 2 log Q`), and
   `pair_inequality` at level `Q` with the zeros of `ψ₁`, `ψ₂` and nothing for `ψ₁ψ₂`
   (`zf_case_pair`) gives the contradiction. This is (12.7) in the classical form.
`landau_theorem12_5` packages it with `c = c₁`, for any real `β₁, β₂`.

*Page (p. 124).* The book: among real primitive characters of conductor `⩽ Q`, at most one has
an `L`-function with a real zero `β > 1 − c/log Q`. As built (`page_corollary12_7`, `c = c₁/2`):
for `Q ⩾ 3`, primitive `χ₁` mod `q₁`, `χ₂` mod `q₂` with `χ_i² = 1`, `q_i ⩽ Q`, and real zeros
`β_i < 1` above `1 − c/log Q`, the conclusion is `q₁ = q₂ ∧ HEq χ₁ χ₂` ("the same character":
equal moduli, and equal after transporting along that equality). The guard `β_i < 1` is the
`ρ ≠ 1` guard: the trivial character mod 1 is primitive and real, and `LFunction 1 1` is
mathlib's junk value. Proof: each `χ_i` is non-principal by `zf_shape_ne_one`; if the lifts'
product were non-principal, Landau with `log(q₁q₂) ⩽ 2 log Q` would bound `min β_i`; so the
lifts are equal, hence the conductors, which are `q₁`, `q₂` by primitivity, and then
`changeLevel_injective`. Corollary 12.6 (optional) is not built.

### §44.5 Audit and what is not claimed

`Audit/ObligationAuditBrief87.lean` lists twelve headlines: `three_four_one`,
`pair_inequality`, `pair_inequality_lift`, `pair_inequality_one`, `principal_bound`,
`lift_logDeriv_bound`, `zeta_zeroFreeRegion`, `principal_zeroFreeRegion`, `theorem12_3`,
`exceptionalZero_option`, `landau_theorem12_5` and `page_corollary12_7`, each with no
premises; no existing baseline line changes, and `siegelWalfisz_obligation` stays **open**.
Nothing from PrimeNumberTheoremAnd was adapted. These are classical theorems (de la Vallée
Poussin, Landau, Page), formalised, not new. They are not about the distribution of primes by
themselves; Siegel's theorem, the ineffective input, is not touched; and nothing here is
about Sophie Germain primes. `gen_endpoints` gets no new row.

## §45 Brief 88: the contour shift, `ψ(x, χ)` and Theorem 12.4 (Stage E)

### §45.0 The form of the exceptional term (WS0)

**The sources, opened at the page in this brief.**
- GSM 203 (`tmp/koukoulopoulos.pdf`, zero-based PDF index = book page + 10), **Theorem 12.4,
  p. 121**: `ψ(x; q, a) = (x − χ₁(a)x^{β₁})/φ(q) + O(x e^{−c₂√log x})`, uniformly for
  `x ⩾ q ⩾ 3` and `(a, q) = 1`, the `χ₁(a)x^{β₁}` term present only if the exceptional zero
  of Theorem 12.3 exists.
- **Its proof, p. 122.** Orthogonality and the explicit formula (11.5) give (12.8); (12.9)
  bounds every zero other than `β₁`; the conclusion is displayed as
  `ψ(x; q, a) = x/φ(q) − χ₁(a)x^{β₁}/β₁ + R` with `R ≪ x e^{−c₂√log x}` (with `T = e^{√log x}`,
  `q ⩽ e^{√log x}`), and then "Since `χ̄₁(a) = χ₁(a)` … the proof is complete". So the proof
  ends at `x^{β₁}/β₁` (orthogonality supplies the factor `1/φ(q)`, which this display also
  omits; a misprint in the proof, not in the statement). No step passes from `x^{β₁}/β₁` to
  the printed `x^{β₁}`.
- **Davenport**, *Multiplicative Number Theory* (2nd ed., `tmp/davenport.pdf`, book page =
  PDF index − 10), ch. 20, (9), **p. 123**:
  `ψ(x; q, a) = x/φ(q) − χ̄₁(a)x^{β₁}/(φ(q)β₁) + O(x exp(−C(log x)^{1/2}))`, uniformly for
  `q ⩽ exp(C(log x)^{1/2})` (his (7), p. 122). This is the `x^{β₁}/β₁` form.

**The derivation.** Write `η = 1 − β₁ ∈ (0, 1)` and `ℓ = log x`. The two main terms differ by
`χ₁(a)·x^{β₁}(1/β₁ − 1)/φ(q) = χ₁(a)·x·(η/β₁)e^{−ηℓ}/φ(q)`, of absolute value
`≍ x·η e^{−ηℓ}/φ(q)` (as `β₁ ⩾ 1/2`). As a function of `η`, `η e^{−ηℓ}` is largest at
`η = 1/ℓ`, where it is `1/(eℓ)`. So for an exceptional zero with `1 − β₁ = 1/log x` the
difference is `≍ x/(e φ(q) log x)`, against the permitted error `x e^{−c₂√log x}`.
- *Is such a zero excluded by what is proved?* Theorem 12.3 admits `β₁` whenever
  `1 − β₁ ⩽ c₁/log q`, so `1 − β₁ = 1/log x` is admitted whenever `log q ⩽ c₁ log x`.
  Theorem 12.8 (p. 124) gives only `1 − β₁ ≫ 1/(q^{1/2} log⁴ q)` (Davenport, §14 (12), quoted
  on p. 123: `1/(q^{1/2} log² q)`), which is below `1/log x` as soon as `q^{1/2} log² q ≫ log x`,
  for instance `q ≍ (log x)³`. In that
  range `φ(q) ⩽ q ≪ (log x)³`, so the difference is `≫ x/(log x)⁴`, which is not
  `O(x e^{−c₂√log x})`. Nothing proved (here or in either source) excludes this case.
- *Conversely*, the printed form together with the derived form (a theorem) would give, at
  `log x = 1/(1 − β₁)` (allowed: `1/(1 − β₁) ⩾ log q/c₁ ⩾ log q`, so `x ⩾ q`),
  `(1 − β₁)/(e φ(q)) ≪ exp(−c₂(1 − β₁)^{−1/2})`, that is a lower bound of the shape
  `1 − β₁ ≫ 1/log²(q/(1 − β₁))`, far stronger than Theorem 12.8 and not known.

**Verdict: the printed form does not follow without an extra input; it is not shown to be
false.** The extra input is a bound on the exceptional zero itself:
`(1 − β₁)·x^{β₁ − 1} ≪ φ(q)·e^{−c√log x}` uniformly in the stated range (it holds, for
instance, for `q ⩽ (log x)^A` by Siegel's theorem, ineffectively; it fails to follow from
Theorem 12.8). Without it, the uniform statement that the derivation, the book's own proof
and Davenport's (9) support is the `x^{β₁}/β₁` form. Source note S7 is added to the
consolidated section of `docs/corrections.md`.

**What this brief uses.** The `x^{β₁}/β₁` form throughout (E3 and E4), as the residue at
`s = β₁` gives (§42.4 Step 3). For Siegel–Walfisz the difference is immaterial: Stage A
bounds `x^{β₁}` by `x e^{−c(A)√log x}` for `q ⩽ (log x)^A` (Siegel), and then both forms
agree up to the error.

### §45.1 WS1: Perron with `LFunction`, the exceptional data for every `q`, orthogonality

All in `lean/PsiQ2/Analytic/PerronShift.lean`; unconditional.

- `perronPsiChi_LFunction`: Brief 84's `perronPsiChi` with `LSeries` replaced by `LFunction`
  on `Re s > 1` (`ps_LFunction_eventuallyEq`, `ps_deriv_LFunction_eq`, through
  `LFunction_eq_LSeries` on the open half-plane and `Filter.EventuallyEq.deriv_eq`):
  `‖ψ(x, χ) − (2π)⁻¹∫_{−T}^{T} F(α + it) dt‖ ⩽ K(x log²x/T + log x)`, `α = 1 + 1/log x`,
  `F(s) = psiIntegrand χ x s = −(L′/L)(s)·x^s/s`, every modulus, `x, T ⩾ 2`, absolute `K`.
- `exData q : Option (ExceptionalData zfC1 q)`: Brief 87's `exceptionalZero_option` at
  `c = zfC1` for `q ⩾ 3`, and `none` for `q ⩽ 2` (every character mod 1 or 2 is principal,
  `dc_eq_one_of_le_two`). `exData_spec`: every zero `ρ ≠ 1` of `L(·, χ)` with
  `|Im ρ| ⩽ T + 1` has `Re ρ < 1 − zfC1/log(q(T + 2))` or is the exceptional `β₁` of
  `χ = χ₁`. `IsExc q χ`, `exEps q χ ∈ {0, 1}` and `exBeta q` read it off; `isExc_props`
  collects `3 ⩽ q`, `χ ≠ 1`, `χ² = 1`, `0 < β₁ < 1`, the zero, its simplicity and
  `1 − c₁/log q ⩽ β₁`; `exBeta_ge_half` gives `β₁ ⩾ 1/2`.
- `psiChi χ x = Σ_{n ⩽ x} χ(n)Λ(n)` and `psiAP x q a = Σ_{n ⩽ x, n ≡ a} Λ(n)`, with
  `psiAP_orthogonality`: `ψ(x; q, a) = φ(q)⁻¹ Σ_χ χ̄(a) ψ(x, χ)` for `(a, q) = 1`.
  `thetaAP` (Brief 67) is **not** reused: it sums `log p` over primes, so it is `θ`, not `ψ`;
  Stage A will pass from `ψ` to `θ` (A2 of the plan).

### §45.2 WS2: (B4′)

`logDeriv_strip_bound` and `logDeriv_rect_bound`. For `T ⩾ 2`, `L = log(q(T + 2))`, and `s`
with `1 − zfC1/(2L) ⩽ Re s ⩽ 13/10` (`⩽ 1 + 1/log x` with `log x ⩾ 5` in the second form),
`|Im s| ⩽ T` and `s ≠ β₁` when `χ` is exceptional: `L(s, χ) ≠ 0` (for `χ ≠ 1` or `s ≠ 1`),
and for `s ≠ 1`

  `‖L′/L(s) + 1_{χ=1}/(s − 1) − ε_χ/(s − β₁)‖ ⩽ K L²`.

**Sign convention:** the bracket is `L′/L` plus the pole term at `1` minus the term of the
zero at `β₁`, as `lzero_logDeriv_tenth` has it (`L′/L = −1/(s − 1) + Σ m(ρ)/(s − ρ) + O(L)`
near `1`). Proof: the disc of `lzero_logDeriv_tenth` at height `Im s` covers `s`
(`strip_mem_tenth_disc`, `ps_edge_ge`); by `exData_spec` every zero in it other than `β₁`
has real part below `1 − zfC1/L`, so its distance to `s` is at least `zfC1/(2L)`; the zero
count `lzero_count` at `η = 1/10` bounds their number by `K₂(L + log 10)`, so their sum is at
most `2K₂(1 + log 10)L²/zfC1` (`ps_zeros_sum_le`); the `β₁` term is the one kept on the left.
`K = K₁ + 2K₂(1 + log 10)/zfC1 + 5`.

### §45.3 WS3: the shift (E3)

- **σ₁, the two-edge rule.** `a = 1 − c₁/(2L)`, `b = 1 − c₁/(3L)`;
  `sigmaOne q χ T = b` if `χ` is exceptional and `|β₁ − a| < c₁/(12L)`, otherwise `a`.
  `sigmaOne_props`: `a ⩽ σ₁ ⩽ b`, and `|σ₁ − β₁| ⩾ c₁/(12L)` whenever `χ` is exceptional
  (if `β₁` is near `a` it is at least `c₁/(12L)` below `b`, since `b − a = c₁/(6L)`). So the
  left edge keeps distance `c₁/(12L)` from `β₁`, and (B4′) bounds `F` there.
- **The pole.** `poleP q χ T` (`χ` exceptional and `σ₁ < β₁`) says the rectangle
  `[σ₁, α] × [−T, T]` contains `β₁`. If `β₁ ⩽ σ₁` it does not, and the term
  `x^{β₁}/β₁` in the statement is absorbed: `‖x^{β₁}/β₁‖ ⩽ 2x^{σ₁}` (`exc_mismatch_le`, `β₁ ⩾ 1/2`).
- **Filling the singularities.** `G = shiftG` is `lzeroFn χ` with the zero at `β₁` divided
  out (`dslope (lzeroFn χ) β₁`) when the pole is crossed, else `lzeroFn χ`; it is entire and
  has no zero on the closed rectangle (`shiftG_ne_zero`). Then
  `h = shiftH = −(G′/G)·x^s/s + 1_{χ=1}·dslope(x^s/s, 1) − 1_{pole}·dslope(x^s/s, β₁)`
  is differentiable at every point of the closed rectangle (`shiftH_differentiableAt`;
  `Re s ⩾ σ₁ ⩾ 9/10 > 1/4`, so `s ≠ 0`), and `F = principal parts + h` at every point of the
  rectangle other than `1` and `β₁` (`shift_identity_pt`, through `ps_logDeriv_dslope`:
  `g′/g = 1/(s − β) + k′/k` for `g = (s − β)k`, and `ps_dslope_expand`). The principal
  parts are `x/(s − 1)` (for `χ = 1`) and `−(x^{β₁}/β₁)/(s − β₁)` (if crossed). The function
  passed to `rectBoundary_residue` is this `h`, with the countable set `∅`; `F` minus its
  principal parts is never passed unfilled. The boundary integrals of `F` and of the
  decomposition agree because they agree on the four edges (`rectBoundary_congr_edges`;
  no edge meets `1` or `β₁`, `shift_edge_avoid`). Result, `shift_rectBoundary`:
  `rectBoundary F (σ₁ − iT) (α + iT) = 2πi(δ_χ x − 1_{pole} x^{β₁}/β₁)`.
- **The edges.** Left (`left_integrand_bound`, `left_integral_bound`): `‖F(σ₁ + it)‖ ⩽
  K L² x^{σ₁}/√(σ₁² + t²)`, and `∫_{−T}^{T} dt/√(σ₁² + t²) = 2 arsinh(T/σ₁) ⩽ 8 log T`
  (`ps_integral_inv_sqrt`, `ps_integral_inv_sqrt_le`; the antiderivative is
  `arsinh(t/σ)`). Horizontal (`horiz_integrand_bound`, `horiz_integral_bound`): on
  `|Im s| = T` the distances to `1` and `β₁` are at least `T`, so `‖F‖ ⩽ K L² e x/T`
  (`x^{Re s} ⩽ e x`), and the edges have length `⩽ 1`.
- **E3, general (headline 1), `psiChi_estimate`.** `rectBoundary_shift` turns the residue
  step into `V_α = V_{σ₁} + (δ_χ x − 1_{pole} x^{β₁}/β₁) + H`; with the Perron transfer,
  the edge bounds and the mismatch, for every `q ⩾ 1`, `χ`, `x ⩾ 2`, `log x ⩾ 5`, `T ⩾ 2`:

  `|ψ(x, χ) − δ_χ x + ε_χ x^{β₁}/β₁| ⩽ K(x log²x/T + log x + L² x/T + L² x^{b} log T)`,

  with `x^{b}`, `b = 1 − c₁/(3L)`, in place of `x^{σ₁}` (`σ₁ ⩽ b`, `ps_rpow_sigmaOne_le`),
  so the statement does not mention `σ₁`. The threshold `log x ⩾ 5` sufficed; no further
  `x₀` was needed.
- **E3 at `T = e^{√log x}` (headline 2), `psiChi_estimate_sqrt`.** For `x ⩾ 2`,
  `log x ⩾ 5` and `1 ⩽ q ⩽ e^{√log x}`: `⩽ K x e^{−c₃√log x}`, **`c₃ = c₁/18`**,
  `c₁ = zfC1`. With `u = √log x ⩾ 2`: `L ⩽ 3u` (`ps_L_le_three_u`); `x^{b} ⩽ x e^{−c₁u/9}`
  (`ps_term4`); the four terms are at most `20u⁴x e^{−c₁u/9}` (`ps_terms_le`); and
  `u⁴e^{−c₁u/9} ⩽ 24(72/c₁)⁴e^{−c₁u/18}` (`ps_poly_exp`, from `y⁴/4! ⩽ e^y`).

### §45.4 WS4: E4, Theorem 12.4

- `theorem12_4`: for `x ⩾ 2`, `log x ⩾ 5`, `1 ⩽ q ⩽ e^{√log x}` and `(a, q) = 1`,

  `|ψ(x; q, a) − x/φ(q) + ε(a) x^{β₁}/(β₁ φ(q))| ⩽ K x e^{−c₂√log x}`, **`c₂ = c₁/18`**,

  with `ε(a) = exChar q a = χ₁(a)` if `exData q` is `some`, else `0`. This is the §45.0 form.
  `exChar_inv`: `χ₁(a)⁻¹ = χ₁(a)` (from `χ₁² = 1`); `exChar_trichotomy`: `ε(a) ∈ {1, −1, 0}`,
  so the term is real. Proof: `ps_e4_identity` writes the left side as
  `φ(q)⁻¹ Σ_χ χ̄(a)·(ψ(x, χ) − δ_χ x + ε_χ x^{β₁}/β₁)` (orthogonality, `ps_sum_delta`,
  `ps_sum_eps`), and each term is bounded by headline 2 (`‖χ̄(a)‖ = 1`, `φ(q)` characters).
- **The inclusion lemma**, `log_pow_le_exp_sqrt_log`: `(log x)^A ⩽ e^{√log x}` once
  `log x ⩾ ((⌈2A⌉₊ + 1)!)²` (with `n = ⌈2A⌉₊` and `u = √log x ⩾ (n + 1)!`:
  `(log x)^A = u^{2A} ⩽ u^n ⩽ e^u`). `theorem12_4_logPower A` is Theorem 12.4 on
  `q ⩽ (log x)^A` under that threshold.
- **The full range** `q > e^{√log x}` (trivial bound) is **not** built: it is optional in
  the brief and Stage A does not use it. No primitive reduction is used.

### §45.5 Obligations and honesty

No obligation changes status: `siegelWalfisz_obligation` stays **open**, and nothing here
assumes Siegel's theorem or the absence of the exceptional zero. Every result of this brief is
unconditional and keeps `β₁` explicitly. These are classical results (GSM 203, ch. 12, Theorem 12.4),
formalised; nothing is new. They say nothing about Sophie
Germain primes.

### §45.6 Size

`Analytic/PerronShift.lean`: 1754 lines (estimate 2000–3000), 116 declarations.

## §46 Brief 89: Siegel's theorem by Goldfeld's argument (Stage S)

### §46.0 The route, on paper (WS0)

**Source, read at the page** (GSM 203, author's preliminary version, `tmp/koukoulopoulos.pdf`;
book page = one-based PDF page − 11 in this extraction): (12.11), (12.12) and Theorem 12.8 with
its proof (pp. 124–125), Theorem 12.9 and Goldfeld's proof (pp. 125–127), Theorem 12.10 and its
proof (p. 127). What the book does, in brief:
- (12.11), p. 124: for real non-principal `χ` with `L(β, χ) = 0`, `β ⩽ 1`,
  `L(1, χ) = ∫_β^1 L′(σ, χ) dσ ≪ (1 − β) q^{(1−β)/2} log² q` "by Lemma 11.2", whence (12.12)
  `1 − β ≫ L(1, χ)/log² q` when `β ⩾ 1 − 1/log q`.
- Theorem 12.8, pp. 124–125: `L(1, χ) ≫ 1/(√q log² q)`; its proof is the only place the
  Pólya–Vinogradov inequality is used ("Using the Pólya–Vinogradov inequality and partial
  summation", p. 125).
- Theorem 12.9, p. 125, and Goldfeld's proof, pp. 126–127: `f = 1 ∗ χ ∗ χ₁ ∗ χχ₁ ⩾ 0`,
  `F(s) = ζ(s)L(s, χ₁)L(s, χ)L(s, χχ₁)`, `S = Σ f(n) n^{−β₁} φ(n/x) ⩾ 1`, Mellin inversion,
  "the only pole of the integrand is at `s = 1 − β₁`, which is a positive number by
  Theorem 12.8", the shift to `Re s = −1`, `|F(s + β₁)| ≪ max{q, |t|}^{c₁}` "by Exercise 11.1",
  `x = c₂ q^{c₁}`, then `L(1, χχ₁) ≪ log q` "by Lemma 11.2", `Φ(1 − β₁) ⩽ 2/(1 − β₁)`,
  `L(1, χ₁) ≪ (1 − β₁) q₁^{(1−β₁)/2} log² q₁` by (12.11), giving
  `L(1, χ) ≫ q^{−(c₁ + 1/2)(1 − β₁)}/log³ q`, then (12.11) again and `ε ↦ ε/(c₁ + 1)`.
- Theorem 12.10, p. 127: the ineffective constant, since nothing is known about `χ₁`; the
  non-primitive characters "via formula (11.2)".

**The four changes** (derivations, not the book's choices):
1. **Weight `(1 − u)₊^k` with `k = 5`.** Its Mellin transform is
   `Φ₅(s) = ∫₀¹ u^{s−1}(1 − u)⁵ du = Σ_{j=0}^{5} C(5, j)(−1)^j/(s + j) = 120/(s(s + 1)⋯(s + 5))`
   (binomial expansion, then partial fractions), `|Φ₅(c + it)| ≪_c (|t| + 1)^{−6}`. On the left
   line `F(s + β₁)` grows like `(|t| + 3)⁴` (item (ii) below: three `L`-factors of degree 1 and
   `(s − 1)ζ(s)` of degree 2 divided by `|s + β₁ − 1| ≍ |t|`), so the integrand is
   `≪ (|t| + 3)^{−2}`, integrable; `k + 1 > 5` is what is needed. The plan's `k = 1` gives
   `(|t| + 3)^{4−2}`, not integrable: the plan is corrected. Mathlib's Mellin inversion
   (`mellinInv_mellin_eq`) applies, since `u ↦ (1 − u)₊⁵` is continuous on `(0, ∞)`.
2. **The shift stops at `Re s = −1/2`.** For `ε ⩽ 1/2` the zero `β₁ ∈ [1 − ε/2, 1)` has
   `β₁ ⩾ 3/4`, so `Re(s + β₁) ⩾ 1/4` on the left line, where Brief 85's bounds hold at
   `σ₀ = 1/4` (`LFunction_norm_le_nonprincipal`, `sub_one_mul_riemannZeta_norm_le`); no
   functional equation is needed. (The brief states `β₁ ∈ [1/2, 1)`; at `β₁ < 3/4` the left
   line would reach `Re = 0`, outside Brief 85's range, so the Lean statements take
   `β₁ ∈ [3/4, 1)`, which is all WS4 uses.) The poles of `Φ₅` at `−1, …, −5` lie left of
   `−1/2` and are not crossed; the pole at `0` is cancelled by `F(β₁) = 0`.
3. **Theorem 12.8 is not needed** (checked against p. 126): Goldfeld's proof uses it only to
   know that `1 − β₁ > 0`, and that follows from `L(s, χ₁) ≠ 0` on `Re s ⩾ 1`
   (`LFunction_ne_zero_of_one_le_re`). **Pólya–Vinogradov is not needed**: in the book it
   enters only the proof of Theorem 12.8 (p. 125); the proof of Theorem 12.9 uses Lemma 11.2
   for `L(1, χχ₁) ≪ log q` and for (12.11), and the trivial bound `|Σ_{n⩽y} χ(n)| ⩽ q` suffices
   for both (items (v)–(vi) below).
4. **Crude bounds suffice, except at two places.** `χ₁` and `q₁` depend on `ε` only, so every
   bound in `q₁` may be polynomial, and so may every bound in `q` whose power is absorbed by
   `x`. The two exceptions:
   - `|L(1, ψ)| ≪ log(q + 1)` for non-principal `ψ` mod `q` (used for `χχ₁`, mod `qq₁`);
   - `|L′(σ, ψ)| ≪ log²(q + 1)` for `1 − 1/(4 log(q + 1)) ⩽ σ ⩽ 1` (the (12.11) step for `χ`).
     The brief's range `1 − 1/log(q + 1)` is narrowed to `1 − 1/(4 log(q + 1))` so that the
     Cauchy disc of radius `1/(4 log(q + 1))` stays in `Re s ⩾ 1 − 1/(2 log(q + 1)) > 1/2`
     for every `q ⩾ 2`; the conversion below is adjusted accordingly.
   For `χ₁` the crude `|L′(σ, χ₁)| ⩽ 48 q₁` on `[3/4, 1]` (Cauchy, radius `1/4`, Brief 85 at
   `σ₀ = 1/2`) replaces (12.11).

**The bounds** (`ψ := χχ₁`, the product of the lifts of `χ` and `χ₁` to modulus `qq₁`;
non-principal when `χ ≠ χ₁` as primitive characters, as in Brief 87's Page theorem):
- (i) `Re w ⩾ 1/4`, `w ≠ 1`: `|F(w)| ⩽ 750 q² q₁² (|w| + 2)⁵/|w − 1|`, from
  `|(w − 1)ζ(w)| ⩽ 6(|w| + 2)²` and `|L(w, ·)| ⩽ 5·mod·(|w| + 2)` (Brief 85 at `σ₀ = 1/4`;
  the moduli are `q`, `q₁`, `qq₁`). Exponents: `q²q₁²` in the moduli, `5` in `|w|`.
- (ii) Left line `s = −1/2 + it`, `w = s + β₁`, `β₁ ∈ [3/4, 1)`: `|w − 1| ⩾ (|t| + 3)/7` and
  `|w| + 2 ⩽ |t| + 3`, so `|F(w)| ⩽ 5250 q²q₁² (|t| + 3)⁴`; `|j − 1/2 + it| ⩾ (|t| + 3)/7`
  for `j = 0, …, 5`, so `|Φ₅(s)| ⩽ 120·7⁶ (|t| + 3)^{−6}`; `|x^s| = x^{−1/2}`.
- (iii) Horizontal sides `s = σ ± iT`, `−1/2 ⩽ σ ⩽ 2`, `T ⩾ 1`:
  `|integrand| ⩽ 750·120 q²q₁² (T + 5)⁵ x² T^{−7} → 0`.
- (iv) Right line `Re s = 2`: `F(s + β₁) = Σ f(n) n^{−s−β₁}` absolutely, `|Φ₅(2 + it)| ⩽
  120·2⁶(|t| + 2)^{−6}`, so sum and integral interchange.
- (v) `|L(1, ψ)| ⩽ K₂ log(q + 1)`: Abel summation to `n ⩽ q`, tail with `|S_ψ| ⩽ q`.
- (vi) `|L′(σ, ψ)| ⩽ K₃ log²(q + 1)` on `[1 − 1/(4 log(q + 1)), 1]`: Cauchy's estimate on the
  disc of radius `1/(4 log(q + 1))`, where `|L| ⩽ K log(q + 1)` by the argument of (v).

**The chain.** Fix `ε ∈ (0, 1/2]`. Suppose some real primitive non-principal character has a
zero in `[1 − ε/2, 1)`; let `q₁` be the least conductor of one, `χ₁` one with that conductor,
and `β₁` its rightmost zero in `[1 − ε/2, 1)` (the zero set in `[1 − ε/2, 1]` is closed and
bounded, and `L(1, χ₁) ≠ 0`, so the maximum exists and is `< 1`). Let `χ` mod `q ⩾ q₁` be
real, primitive, non-principal and `χ ≠ χ₁`. With `f ⩾ 0`, `f(1) = 1`, `x ⩾ 2`:
1. `S := Σ_n f(n) n^{−β₁}(1 − n/x)₊⁵ ⩾ (1 − 1/x)⁵ ⩾ 1/32`.
2. `S = (2π)⁻¹∫ F(β₁ + 2 + it) x^{2+it} Φ₅(2 + it) dt` (Mellin inversion at `y = x/n`, then
   (iv)).
3. The shift to `Re s = −1/2` (residue lemma on `[−1/2, 2] × [−T, T]`, `T → ∞`, (iii)):
   `S = R + I`, `R = L(1, χ)L(1, χ₁)L(1, ψ)·x^{1−β₁}·Φ₅(1 − β₁)` (the residue of
   `ζ(s + β₁)` at `s = 1 − β₁` is `1`), `|I| ⩽ K₁ q²q₁² x^{−1/2}` by (ii), with
   `K₁ = 5250·120·7⁶·(2/3)/(2π)` (`∫(|t| + 3)^{−2} dt = 2/3`).
4. `x := (64K₁)² q⁸` (`q₁ ⩽ q`, so `K₁ q²q₁² x^{−1/2} ⩽ 1/64`): `|R| ⩾ 1/64`.
5. `Φ₅(1 − β₁) = 120/((1 − β₁)(2 − β₁)⋯(6 − β₁)) ⩽ 1/(1 − β₁)`;
   `|L(1, χ₁)| ⩽ 48 q₁ (1 − β₁)` (mean value theorem on `[β₁, 1]`, crude bound);
   `|L(1, ψ)| ⩽ K₂ log(qq₁ + 1) ⩽ 2K₂ log(q + 1)`; `x^{1−β₁} ⩽ x^{ε/2} = ((64K₁)²q⁸)^{ε/2}`.
6. Hence `|L(1, χ)| ⩾ c₁(ε) q^{−4ε}/log(q + 1) ⩾ c₂(ε) q^{−5ε}`, with
   `c₁(ε) = 1/(64·48 q₁·2K₂·(64K₁)^{ε})` and `log(q + 1) ⩽ C_ε q^{ε}`.
7. **Conversion.** Let `L(β, χ) = 0`, `β ∈ (0, 1)`. If `β ⩽ 1 − 1/(4 log(q + 1))` then
   `1 − β ⩾ 1/(4 log(q + 1)) ⩾ c q^{−ε}`. Otherwise (vi) and the mean value theorem give
   `|L(1, χ)| ⩽ (1 − β) K₃ log²(q + 1)`, so `1 − β ⩾ c₃(ε) q^{−7ε}`.
8. The cases left: `q < q₁` (minimality: no zero in `[1 − ε/2, 1)`, so `1 − β > ε/2`); `χ = χ₁`
   (its zeros in `[1 − ε/2, 1)` are `⩽ β₁ < 1`, so `1 − β ⩾ (1 − β₁) q₁^{ε} q^{−ε}` for `q = q₁`);
   no exceptional character at all (`c = ε/2`). **The case `χ = χ₁` is the ineffective step**: the
   constant involves `1 − β₁` and `q₁`, about which nothing is known.
9. **Rescaling.** Steps 1–8 give, for every `ε ∈ (0, 1/2]`, a `c(ε) > 0` with
   `L(σ, χ) ≠ 0` for `σ > 1 − c(ε) q^{−7ε}`; replacing `ε` by `ε/7` gives Theorem 12.9 in the
   form used, and Theorem 12.10 follows through `primitiveCharacter` (the conductor `q* ⩽ q`,
   and `L(σ, χ) = L(σ, χ*)·∏_{p ∣ q}(1 − χ*(p)p^{−σ})` with non-zero factors for real `σ > 0`).

**The paper chain closes.** The changes 1–4 are the builder's derivations, recorded here, not
citations.

### §46.1 WS1 as built: Goldfeld's coefficients

`lean/PsiQ2/Analytic/Siegel.lean`. `goldF χ χ₁ = ζ ∗ χ ∗ χ₁ ∗ (χ·χ₁)` as an
`ArithmeticFunction ℂ` (`charAF`, the product `pmul` for the pointwise product), multiplicative
(`goldF_isMultiplicative`), `goldF_one`. Non-negativity `goldF_nonneg` (`χ² = 1`, `χ₁² = 1`):
at a prime power the local value is built from the geometric sums `geomR` of `ζ ∗ χ` and
`ζ ∗ χ₁` at `p`, and the four cases `χ(p), χ₁(p) ∈ {0, ±1}` give a non-negative real
(`local_value_eq`, `goldF_prime_pow_nonneg`).
The Dirichlet series, `LSeries_goldF` (`Re s > 1`):
`L(goldF, s) = ζ(s) L(s, χ) L(s, χ₁) L(s, liftMul χ χ₁)`, where
`liftMul χ χ₁ = changeLevel χ · changeLevel χ₁` is the product of the lifts to modulus `q q₁`
(**how `χχ₁`'s modulus is chosen**: `q q₁`, so no common level or primitivity is needed).

### §46.2 WS2 as built: the bounds

`sgK0 = 3e + 1 + 15e^{1/2}`, all for non-principal `ψ` mod `q`:
- `LFunction_norm_le_log`: `‖L(s, ψ)‖ ⩽ sgK0 · log(q + 1)` for `Re s ⩾ 1/2`,
  `Re s ⩾ 1 − 1/(2 log(q + 1))`, `‖s‖ ⩽ 3` (head `n ⩽ q`, boundary, tail by Abel summation with
  `|Σ ψ| ⩽ q`); `LFunction_one_norm_le_log`: `‖L(1, ψ)‖ ⩽ sgK0 log(q + 1)`. Exponent: `log¹`.
- `deriv_LFunction_norm_le_log`: `‖L′(z, ψ)‖ ⩽ 4 sgK0 log²(q + 1)` for
  `Re z ⩾ 1 − 1/(4 log(q + 1))`, `‖z‖ ⩽ 2` (Cauchy, radius `1/(4 log(q + 1))`). Exponent: `log²`.
- `LFunction_one_norm_le_of_zero`: a zero `β ∈ [1 − 1/(4 log(q + 1)), 1)` gives
  `‖L(1, ψ)‖ ⩽ (1 − β)·4 sgK0 log²(q + 1)` (the (12.11) step, mean value inequality).
- `LFunction_one_norm_le_of_zero_crude`: a zero `β ∈ [3/4, 1)` gives `‖L(1, ψ)‖ ⩽ 40 q (1 − β)`
  (§46.0 wrote `48 q`; Cauchy at radius `1/4` from `‖L‖ ⩽ 10 q` gives `40 q`).
- `goldFL_norm_le`: `∃ K ⩾ 0`, for `χ, χ₁, χχ₁` non-principal, `w ≠ 1`, `Re w ⩾ 1/4`:
  `‖F(w)‖ ‖w − 1‖ ⩽ K q² q₁² (‖w‖ + 2)⁵`. Exponents `q² q₁²`, `(‖w‖ + 2)⁵`.
- `LFunction_real_im_eq_zero`: `L(σ, χ)` is real for real `χ`, real `σ`.

### §46.3 WS3 as built: the Mellin route and Goldfeld's inequality

- **The Mellin route.** `rieszW u = (1 − u)⁵` on `u ⩽ 1`, `0` after; `phi5 s = 120/(s(s+1)⋯(s+5))`.
  `mellin_rieszW` computes the transform through mathlib's Beta integral (`betaIntegral_six`,
  `Γ(6) = 120`), and `rieszMellin` is mathlib's `mellinInv_mellin_eq` at `y`:
  `(2π)⁻¹ ∫ y^{c+it} Φ₅(c + it) dt = rieszW(1/y)` for `c, y > 0`.
- `goldSum_eq_integral`: `S = Σ f(n) n^{−β} rieszW(n/X)` equals the integral on `Re s = c` with
  `β + c > 1` (sum and integral interchanged, absolute convergence).
- **The pole at `0`.** The integrand `G(s) = F(β + s) X^s Φ₅(s)` has the pole of `Φ₅` at `0`
  cancelled by `L(β, χ₁) = 0`: with `P(s) = (β + s − 1)ζ(β + s)·L·L·L` (entire) and
  `P(0) = 0`, `Q = dslope P 0` is entire and `G = H/(s − (1 − β))` with
  `H = Q X^s 120/((s+1)⋯(s+5))` (`goldIntegrand_eq_H`). The residue lemma is applied to the
  filled function `H`'s `dslope`, never to `G` (`goldIntegrand_rectBoundary`); the only pole
  crossed is `1 − β`, with residue `H(1 − β) = L(1,χ)L(1,χ₁)L(1,χχ₁) X^{1−β} Φ₅(1 − β)`
  (`goldH_residue`). `goldIntegrand_shift` is the shift to `Re s = −1/2`.
- Edges: `goldIntegrand_left_le` (`‖G(−1/2 + it)‖ ⩽ K q²q₁² X^{−1/2}(1 + t²)^{−1}`, integral
  `⩽ πK q²q₁² X^{−1/2}`), `goldIntegrand_horiz_le` (`⩽ K q²q₁² X² T^{−2}`),
  `goldIntegrand_right_integrable`, `goldSum_ge` (`S ⩾ (1 − 1/X)⁵`: finite support, non-negative
  terms, `n = 1`).
- **`goldfeld_inequality`**: there is an absolute `K > 0` such that for real non-principal
  `χ` mod `q`, `χ₁` mod `q₁` with `χχ₁` non-principal, a zero `β ∈ [3/4, 1)` of `L(s, χ₁)` and
  `X ⩾ 2`, `(1 − 1/X)⁵ ⩽ X^{1−β} ‖L(1,χ)L(1,χ₁)L(1,χχ₁)‖ ‖Φ₅(1 − β)‖ + K q² q₁² X^{−1/2}`
  (`T → ∞` in the shifted identity). Unconditional.

### §46.4 WS4 as built: Siegel's theorem, and where the ineffectivity enters

- `goldfeld_lower`: an absolute `C > 0` with `C ⩽ q₁ ‖L(1, χ)‖ log(q + 1) q^{8δ}` whenever
  `χ₁` mod `q₁ ⩽ q` has a zero in `[1 − δ, 1)`, `0 < δ ⩽ 1/4`, `χχ₁` non-principal
  (`X = (64K + 2)² q⁸`, steps 1–6 of §46.0 with `Φ₅(1 − β) ⩽ 1/(1 − β)`).
- `zero_gap_of_lower`: the conversion (step 7) with `log(q + 1) ⩽ 2q^δ/δ`:
  `(1 − β) q^{11δ} ⩾ min(Cδ³/(32 q₁ K₀), δ/8)`.
- **`siegel_theorem12_10`** (Theorem 12.10, p. 127, for real zeros): for every `ε > 0` there is
  `c(ε) > 0` with `β ⩽ 1 − c(ε) q^{−ε}` for every real zero `β` of `L(s, χ)`, every real
  non-principal `χ` mod `q`. **`siegel_theorem12_9`** is the primitive case;
  **`siegel_exData`** is the headline Stage A needs:
  `∀ ε > 0, ∃ c > 0, ∀ q ⩾ 1, ∀ e ∈ exData q, e.β ⩽ 1 − c q^{−ε}`.
- **Differences from §46.0** (derivations): `δ = min(ε, 1)/44` and the exponent `11δ ⩽ ε`
  replace `ε/2` and the rescaling `ε/7`; `β₁` is any zero in `[1 − δ, 1)`, not the rightmost
  one; **no primitive reduction**: when `χχ₁` is principal the two characters induce the same
  character mod `q q₁`, and the Euler factors `1 − χ(p)p^{−β}` are non-zero for real `β > 0`
  (`LFunction_changeLevel_eq_zero_iff`), so a zero of `L(s, χ)` in `(0, 1)` is a zero of
  `L(s, χ₁)` (`LFunction_eq_zero_of_liftMul_eq_one`); the levels are all `q`, not conductors,
  and the minimal level is taken over all real non-principal characters (`sgNearZero`).
- **Where the ineffectivity enters** (code comments and docstrings say so): in
  `siegel_theorem12_10` the case split on `∃ n, sgNearZero δ n` and `Nat.find` (the least level
  `q₁` with a zero in `[1 − δ, 1)`), and in `siegel_case_exceptional`, whose constant depends on
  `q₁`, on the zero `β₁` and on the distance `η` from `1` to the real zeros of `L(s, χ₁)`
  (`sg_zero_gap_exists`, from continuity at `1` and `L(1, χ₁) ≠ 0`); none of them is computed.
  The theorems are unconditional; the constant is ineffective.

### §46.5 WS5 as built: Siegel–Walfisz for `ψ` (the plan's A1)

`siegelWalfisz_psi A`: for `A > 0` there are `K, c > 0` with
`|ψ(x; q, a) − x/φ(q)| ⩽ K x exp(−c √log x)` for `(a, q) = 1`, `q ⩽ (log x)^A`, `x ⩾ 2`,
`log x ⩾ 5`, `log x ⩾ ((⌈2A⌉₊ + 1)!)²` (the explicit threshold of `theorem12_4_logPower`).
`theorem12_4_logPower` with `siegel_exData` at `ε = 1/(2A)` (the plan's alternative; `1/(4A)`
was its default): `q^{ε} ⩽ √log x`, so `x^{β₁} ⩽ x e^{−c√log x}` (`sg_rpow_le_exp`), and the
exceptional term is `⩽ 2x e^{−c√log x}` (`exceptional_term_le`, with `β₁ ⩾ 1/2`). `K` and `c`
depend on `A`; `c` is **ineffective**. The `π(x; q, a)` form, `siegelWalfisz_obligation`, is not
derived (Brief 90).

### §46.6 Records

Theorem 12.8 and Pólya–Vinogradov are not needed (§46.0 item 3; confirmed by the build: neither
appears). The plan's weight is corrected to `k = 5`. Audit: 14 headlines
(`Audit/ObligationAuditBrief89.lean`), all with no premises; `siegelWalfisz_obligation` stays
open. `Siegel.lean` is 2021 lines (estimate 2000–3000). Nothing here concerns Sophie Germain
primes or is evidence toward the Sophie Germain conjecture; the results are classical, formalised.

## §47 Brief 90: from ψ to π, `siegelWalfisz_obligation` proved, and the endpoint for `2p + 1` (Stage A)

### §47.0 The reduction on paper (WS0)

Notation: `q ⩾ 1`, `(a, q) = 1`, `φ = φ(q) ⩾ 1`; `π(n) = primeCountAP n q a`,
`θ(n) = thetaAP n q a` (both count `p ⩽ n`); `E(n) = θ(n) − n/φ`;
`w_n = 1/log n − 1/log(n + 1)` for `n ⩾ 2`, so `w_n ⩾ 0` and
`Σ_{2⩽n<N} w_n = 1/log 2 − 1/log N ⩽ 1/log 2 ⩽ 2` (telescoping). `li = logIntegral`.

1. **ψ to θ.** `psiAP N q a − θ(N) = Σ_{n⩽N, n≡a, n not prime} Λ(n) ∈ [0, ψ(N) − θ(N)]`, and
   mathlib's `Chebyshev.psi_sub_theta_le` gives `ψ(N) − θ(N) ⩽ 2√N log N` (`N ⩾ 1`). With
   Brief 89's `siegelWalfisz_psi` at level `A′`: `|θ(N) − N/φ| ⩽ (K₀ + 1) N e^{−c₀√log N}` for
   `q ⩽ (log N)^{A′}` and `log N ⩾ L₀(A′) := max(5, ((⌈2A′⌉₊ + 1)!)², (2c₀ + 5)²)`, by the
   eventual inequality `2√x (log x + 2) ⩽ x e^{−c√log x}` for `√log x ⩾ 2c + 5` (with
   `u = √log x`: `2(u² + 2) ⩽ 8eᵘ` and `8 e^{(1+c)u} ⩽ e^{u²/2} = √x`, since `e^{3u/2} ⩾ 8` for
   `u ⩾ 5`).
2. **The inverted Abel identity**, for `N ⩾ 2`, by induction on `N` (summation by parts on the
   prime indicator, not through `thetaAP_eq_abel`):
   `π(N) = θ(N)/log N + Σ_{2⩽n<N} θ(n) w_n`. Base `N = 2`: both sides are `1_{2≡a}` (the sum is
   empty, `θ(2) = 1_{2≡a} log 2`). Step: the right side grows by
   `θ(N+1)/log(N+1) − θ(N)/log N + θ(N) w_N = (θ(N+1) − θ(N))/log(N+1)`, the indicator of
   `N + 1` prime and `≡ a`. The terms `n = 0, 1` never enter (no primes below `2`).
3. **(a) The main term against li, to `O(1)`.** `M(N) := N/log N + Σ_{2⩽n<N} n w_n` (so the
   brief's `φ·M(N)`), `D(N) := M(N) − li(N)`. Then `D(2) = 2/log 2` (`li(2) = 0`) and
   `D(N + 1) − D(N) = (N+1)/log(N+1) − N/log N + N w_N − ∫_N^{N+1} dt/log t
   = 1/log(N + 1) − ∫_N^{N+1} dt/log t ∈ [−w_N, 0]`,
   since `1/log(N + 1) ⩽ 1/log t ⩽ 1/log N` on `[N, N + 1]`. By induction
   `1/log 2 + 1/log N ⩽ D(N) ⩽ 2/log 2`, so **`0 ⩽ M(N) − li(N) ⩽ 2/log 2 < 3`** for every
   `N ⩾ 2`, with an absolute constant. (This telescoping replaces the brief's route through
   integration by parts and `∫ (1 − n/t)/log² t`; it uses no bound not proved here, and neither
   `liAbel` nor `abs_liAbel_sub_le`.)
4. **The error transform.** By 2 and the definition of `M`,
   `π(N) − li(N)/φ = E(N)/log N + Σ_{2⩽n<N} E(n) w_n + (M(N) − li(N))/φ` (exact).
5. **(b) Uniformity in `q`, by a per-term bound.** Let `K, c, L₀` be those of item 1 at level
   `A′ = 2A`, `c′ = c/2`, and `log N ⩾ max(2L₀, 4)`, `q ⩽ (log N)^A`. For every `2 ⩽ n ⩽ N`:
   - if `n > √N`: `log n ⩾ (log N)/2 ⩾ L₀`, and
     `(log n)^{2A} ⩾ ((log N)²/4)^A ⩾ (log N)^A ⩾ q` because `log N ⩾ 4`; so item 1 applies at
     level `2A` and `|E(n)| ⩽ K n e^{−c√log n} ⩽ K N e^{−c′√log N}` (`√log n ⩾ √log N/√2 ⩾ √log N/2`);
   - if `n ⩽ √N`: trivially `|E(n)| ⩽ θ(n) + n ⩽ (n + 1) log n + n ⩽ 2√N (log N + 1)`.
   So `|E(n)| ⩽ B := K N e^{−c′√log N} + 2√N(log N + 1)` for all `2 ⩽ n ⩽ N`, with constants
   independent of `q`, `a` and `n`; no splitting of the sum is needed, since `Σ w_n ⩽ 2`. This
   checks and uses the brief's split in per-term form.
6. **Assembly.** With `log N ⩾ 1`: `|π(N) − li(N)/φ| ⩽ B + 2B + 3 ⩽ (3K + 3) N e^{−c′√log N}`,
   once also `√log N ⩾ 2c′ + 5` (the eventual inequality absorbs `6√N(log N + 1) + 3 ⩽
   3·2√N(log N + 2)`). Take `x₀ = ⌈exp(max(2L₀, 4, (2c′ + 5)²))⌉₊`; then `x ⩾ x₀` gives every
   threshold, and the registered statement holds with `C = 3K + 3`, `c = c′`. `C` and `c`
   depend on `A`; `c` is ineffective (through Siegel's theorem).

Both points close on paper. This reduction is the builder's derivation, not a citation.

### §47.1 ψ to θ (WS1)

`psiAP_natCast` and `psiAP_prime_part` relate the index sets explicitly: `psiAP N q a` sums over
`Icc 1 N` filtered by `n ≡ a`, `thetaAP N q a` over `range (N + 1)` filtered by primality and
`p ≡ a`; on primes the two sets agree (a prime is `⩾ 1`) and `Λ p = log p`.
`chebyshev_psi_sub_theta_eq` writes mathlib's `ψ(N) − θ(N)` as the sum of `Λ` over non-primes in
`Ioc 0 N`, and `psiAP_sub_thetaAP_bounds` gives `0 ⩽ ψ(N; q, a) − θ(N; q, a) ⩽ ψ(N) − θ(N) ⩽
2√N log N` (`Chebyshev.psi_sub_theta_le`). The eventual inequality is its own lemma,
`sqrt_mul_log_le_exp`: `2√x (log x + 2) ⩽ x e^{−c√log x}` for `c ⩾ 0`, `x ⩾ 1`,
`log x ⩾ (2c + 5)²`. `siegelWalfisz_theta` combines it with Brief 89's `siegelWalfisz_psi`:
`|θ(N; q, a) − N/φ(q)| ⩽ (K + 1) N e^{−c√log N}` for `log N ⩾ L₀ := max(5, ((⌈2A⌉₊ + 1)!)²,
(2c + 5)²)`, `1 ⩽ q ⩽ (log N)^A`, `(a, q) = 1`.

### §47.2 θ to π (WS2)

- **The identity.** `primeCountAP_eq_inv_abel` (for `N ⩾ 2`) is proved directly by induction
  on `N`, through `primeCountAP_succ` and `thetaAP_succ`, as in §47.0 item 2; it is not derived
  from `thetaAP_eq_abel`. `w_n` is `invLogStep n`; `sum_invLogStep` telescopes it and
  `sum_invLogStep_le` gives `Σ_{2⩽n<N} w_n ⩽ 2`.
- **The main term.** `liMain N = N/log N + Σ_{2⩽n<N} n w_n` (the brief's `M(N)` times
  `φ(q)`). `liMain_sub_logIntegral_bounds`: `1/log 2 + 1/log N ⩽ liMain N − li(N) ⩽ 2/log 2`
  for `N ⩾ 2`, by the telescoping of §47.0 item 3 with `logIntegral_succ_sub_bounds`
  (`1/log(n + 1) ⩽ li(n + 1) − li(n) ⩽ 1/log n`, by `integral_interval_sub_left` and monotone
  bounds for the integral). So `|φ(q)M(N) − li(N)| ⩽ 3`, an absolute constant, with no use of
  `liAbel` or `abs_liAbel_sub_le`. This replaces the brief's suggested integration by parts.
- **The error transform.** `primeCountAP_sub_li_eq` is the exact identity of §47.0 item 4.
  `abs_thetaAP_sub_le` is the per-term bound of item 5: given the `θ` bound at level `2A`, for
  `log N ⩾ max(2L₀, 4)`, `1 ⩽ q ⩽ (log N)^A`, `(a, q) = 1` and every `2 ⩽ n ⩽ N`,
  `|θ(n; q, a) − n/φ(q)| ⩽ K N e^{−(c/2)√log N} + 2√N(log N + 1)`. The case `n > √N` uses
  `(log n)^{2A} ⩾ ((log N)/2)^{2A} ⩾ (log N)^A ⩾ q` (for `log N ⩾ 4`); the case `n ⩽ √N` uses
  `thetaAP_bounds` (`θ(n) ⩽ (n + 1) log n`). `primeCountAP_sub_li_le` assembles:
  `|π(N; q, a) − li(N)/φ(q)| ⩽ 3(K N e^{−(c/2)√log N} + 2√N(log N + 1)) + 3`, uniformly in `q`
  and `a`. (The exponent loses a factor `1/2` against item 5's `1/√2`; a matter of
  convenience.)

### §47.3 The obligation and the endpoint (WS3)

`siegelWalfisz_proved : siegelWalfisz_obligation`, the registered statement imported from
`AnalyticObligations.lean`, not restated. For `A > 0`: `siegelWalfisz_theta` at level `2A` gives
`K, c, L₀`; then `C = 3K + 3`, the exponent constant `c/2`, and
`x₀ = ⌈exp(max(max(2L₀, 4), (c + 5)²))⌉₊`, which absorbs every threshold (`sw_error_absorb`
turns the bound of §47.2 into `C x e^{−(c/2)√log x}` for `log x ⩾ (c + 5)²`). `C` and `c`
depend on `A`; `c` is ineffective, through Siegel's theorem.

`exists_prime_almostPrime_two_mul_add_one` is
`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz siegelWalfisz_proved`, and
`infinite_prime_almostPrime_two_mul_add_one` is its `Set.Infinite` form. The audit records
`HEADLINE PsiQ2.exists_prime_almostPrime_two_mul_add_one | premises=[] | other=[] | ...`
and a closure with `assumed=[]`, the obligation under `proved=`.

### §47.4 Audit and size

The baseline's one changed line is `siegelWalfisz_obligation`'s status (`open` → `proved`),
with the attached `HYP_CONCLUDED_BY ... siegelWalfisz_proved | premises=[]`; six headlines
are added, all with `premises=[]`. The existing headline and closure lines do not change: a
theorem that took the obligation as a premise keeps it under `assumed=`, as with
`linearSieve_obligation` in Brief 82, because the audit's closure is per theorem. No closure is
`unjustified`. `SiegelWalfiszPi.lean` is 550 lines (estimate 1000–2000); Briefs 84–90 total
9146 lines (`docs/siegel_walfisz_plan.md`, the closing table).

The honesty frame: a formalisation of known mathematics, a Chen-type theorem for the linear
form `2p + 1`; ineffective through Siegel's theorem; an existence statement with no explicit
`p`; nothing here proves that infinitely many Sophie Germain primes exist, the Sophie Germain
conjecture remains open, and the parity barrier is untouched.

## §48 Brief 93: the quantitative Chen endpoint

**What is proved.** Everything is in `SophieGermain/LowerBound/ChenCount.lean`, with no
premises unless stated. `ChenDyadic.lean` (Brief 75) is frozen and not edited.
- `dyadicWeighted_ge_quant` (conditional on `linearSieve_obligation`,
  `siegelWalfisz_obligation` and `switchedDistribution_obligation`) and
  `dyadicWeighted_ge_quant_proved` (unconditional): eventually
  `K₁·x/(log x)² ⩽ Σ_{p ∈ support} w(2p + 1)`, with `K₁ = vConst·E/400`, `E = 2e^γ`.
- `dyadicWeighted_sub_exc_le`: for `x ⩾ 2` with `N < z·y³`,
  `(Σ w − 2·#exc)/2 ⩽ chenCountRough x`.
- **`chenCount_lower`**: there is `X₀` such that for all `X ⩾ X₀`,
  `vConst·2e^γ/1600 · X/(log X)² ⩽ chenCountRough X`. `chenCountRough X` counts the primes
  `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at least `X^{1/10}`.
- `chenCount_lower_plain` is the same bound for `chenCount`, without the size condition.
- `chenCountUpTo_lower`: `vConst·2e^γ/6400 · X/(log X)²` primes `p ⩽ X`, for all large
  `X`. `chenCountUpTo_lower_exists` is its `∃ c > 0` form.
- `exists_prime_almostPrime_two_mul_add_one_of_chenCount` re-derives the Brief 90 endpoint
  from the count. The Brief 90 declaration is kept.

**The η budget, as it ran.** It is the one in the docstring of `dyadic_positive`, with the
same filters:
- `chenMarginD_ge` gives the margin `E·m_D ⩾ E/100`.
- `chenMainSmall_combined` at `η = 1/400` loses `E/400` on `2S₁ − S₂`.
- `switched_upper_normalised` at `E/1200` for `j = 0, 1`, with the factor 2 on `T₁`, loses
  `3E/1200 = E/400`.
- That leaves `X₁·V₁·E/200`. With `X₁ ⩾ x/(2 log x)` (`msLogWeightSum_ge_half`) and
  `V₁ ⩾ vConst/log x` (`V1_zChen_ge`), this is at least `vConst·E/400 · x/(log x)²`.
- No filter hides an `x`-dependent loss: every filter is an eventual inequality with a
  constant on the right.

The headline then uses `exc_small` at `K₁/2`, giving `2·#exc < (K₁/2)·x/(log x)²`, so the
count is at least `(K₁ − K₁/2)/2 = K₁/4`.

**What is explicit.**
- `K = vConst·2e^γ/1600` is a closed form, with `vConst = exp(−(6/log 2 + 2 − log log 2))`.
- `K₁ = vConst·2e^γ/400`.
- The cumulative constant is `vConst·2e^γ/6400`.
- `X₀` is **not** explicit. It is the threshold of the eventual statements, which pass
  through Siegel–Walfisz and hence through Siegel's theorem, so it is ineffective.

**The numerical value, as evidence only.**
- `vConst ≈ 1.633 × 10⁻⁵` and `E = 2e^γ ≈ 3.562`.
- So `K₁ ≈ 1.45 × 10⁻⁷`, `K ≈ 3.6 × 10⁻⁸`, and the cumulative constant is `≈ 9.1 × 10⁻⁹`.
- These figures were computed in floating point outside Lean.
- The constant is tiny and is not claimed to be good. The point is that it is explicit.

**Against the source.** The case `(2, 1, 1)` of *Opera de Cribro* Theorem 25.11, as
reproduced by Garcia–Luca–Shi–Udell (2020), Theorem 6, gives at least
`(B/31)·t/(log t)²` primes `p ⩽ t` with `2p + 1` a `P₂` whose prime factors exceed
`t^{3/11}`, under the multiplicity reading of `docs/fidelity_audit.md` §3.1.1. The
formalised statement has the same order. It is dyadic, has a smaller constant, and has
the weaker size condition `X^{1/10}` rather than `t^{3/11}`.

**Sanity anchors** (`SanityChen.lean`): `chenCount 10 = 3` and `chenCountRough 10 = 3`.
- The primes in `(10, 20]` are 11, 13, 17 and 19, and `2p + 1` is 23, 27, 35 and 39.
- 13 is excluded, because `27 = 3³`.
- At `X = 10` the size condition is automatic, since `10^{1/10} ⩽ 2`.

The honesty frame: a formalisation of a known quantitative theorem, not new. `K` is
explicit and `X₀` is ineffective. The size condition is `X^{1/10}`, not the source's
`t^{3/11}`. Nothing here is about `2p + 1` prime, and the Sophie Germain conjecture remains
open.

## §49 Brief 94: the factor-size exponent

**Conclusion.**
- **Best exponent proved:** `51/500 = 0.102`. `ChenCountExponent.chenCountExp_lower`, with no
  premises, counts at least `vConst·2e^γ/3200 · X/(log X)²` primes `p ∈ (X, 2X]` with
  `Ω(2p + 1) ⩽ 2` and every prime factor `⩾ X^{51/500}`. It is obtained by subtracting the
  small-factor `p` from the proved margin. `chenCount_lower` (`1/10`) is unchanged.
- **The obstruction to `3/11`, in one sentence:** with Chen's weight the size condition is the
  sifting level `x^α`. The lower sieve needs `α < θ/2 < 1/4`, so it vanishes at `x^{3/11}`.
  Well before that, the constant comparison is negative for every admissible `β` from
  `α = 4/25` on (rigorous by interval computation, not Lean). Subtracting the small factors
  works only up to `γ ≈ 0.103` against the proved margin.
- **What a route to `3/11` would need:** a different device, not a re-tuning of these
  parameters. That could be a weighting that controls the small prime factors directly, or
  a count of `p` with `2p + 1 = qr`, `q < x^{3/11}`, that beats the linear sieve by a
  constant factor. Which device [3] uses is not established here; [3] was not opened
  (§49.3).

### §49.0 Where the exponents enter (WS0)

Write `z = x^α` and `y = x^β`. In the formalisation `α = 1/10` and `β = 997/3000 =
1/3 − 1/1000`, and the sieve level is `x^θ` with `θ = 0.499 = 1/2 − 1/1000`. Below,
"upper limit" means the inequality there forbids a larger `α` (or `β`), "lower limit" a
smaller one. The trace runs from `chenCount_lower` back to the definitions; every file
named is in `SophieGermain/LowerBound/` unless stated.

| Place | Declaration | Role of `z` (and `y`) | Kind of limit |
|---|---|---|---|
| The count | `ChenCount.chenCountRough`, `rpow_le_of_dvd_support` | the size condition `r ⩾ X^{1/10}` is read off the sifting: every prime factor of `2p + 1` in the support is `⩾ z`. Nothing larger is known about them, because the weight does not exclude a factor just above `z`. | none: it *is* `α` |
| The support | `ChenDyadic.dyadicSupport`, `ChenMainTerms.P1`, `zChen = x^{1/10}` | `2p + 1` has no odd prime factor `< z` | none (definition) |
| The integer parameters | `SwitchedDistribution.zN = ⌈x^{1/10}⌉`, `yN = ⌈x^{997/3000}⌉`, `NS = 4x + 3` | the weight's ranges `[z, y)` | none (definition) |
| The weight | `ChenWeight.chenWeight2 z y N m = 2 − #{q ∣ m : z ⩽ q < y} − #small triples − 2·#large triples` | small primes are those in `[z, y)`; triples have `z ⩽ p₁ < y ⩽ p₂` (or `y ⩽ p₁ ⩽ p₂`), `p₁p₂² ⩽ N`, `p₃ ⩾ z` | none (definition) |
| Positivity ⇒ `P₂` | `ChenWeight.chenWeight2_pos_isAlmostPrime` (hypothesis `N < z·y³`), `ChenDyadic.NS_lt_zN_mul_yN_cube` | the numerology `z·y³ > N`, i.e. `α + 3β > 1` | lower limit on `α + 3β` |
| The main term `S₁` | `ChenMainTerms.chenMain_lower`, `linearSieveHyp_S1` | lower linear sieve, sifting at `z`, level `x^θ`, so `s = θ/α = 4.99`; `LinearSieveConcl` asks `2 ⩽ s ⩽ 6` | upper limit `α ⩽ θ/2` (`f(s) = 0` for `s ⩽ 2`); the bound `s ⩽ 6`, i.e. `α ⩾ θ/6`, is only the obligation's stated range |
| The density at `z` | `ChenDyadic.V1_zChen_ge`, `MertensPowerRange.V1_ratio_tendsto_chen` | `V₁(z) ⩾ vConst/log x`; every term is normalised by `X₁V₁(z)` | none (sets the units, and `vConst` depends on `α`) |
| The small-prime term `S₂` | `ChenSmallTerm.S2`, `uJ`, `uJ_mem`, `chenSmall_upper` | `q` runs over `[z, y)`; each piece is an upper linear sieve sifting at `z` with level `x^θ/q`, so `u = (θ − t)/α ∈ [1.66, 3.99]`; `LinearSieveConcl` asks `1 ⩽ u ⩽ 5` | `u ⩾ 1` gives `α + β ⩽ θ`; `u ⩽ 5` gives `α ⩾ θ/6`; both are the obligation's stated range (the upper sieve is valid with `F(s) = 2e^γ/s` below `s = 1` too, by sifting only to the level) |
| The switched sums `T₀`, `T₁` | `SwitchedSieve.ySw = x^{1/6}`, `switchedLevel = x^{0.499}`, `linearSieveHyp_switched` (`u = 2.994`), `switched_upper_normalised` | sifting at `x^{1/6}`, independent of `α`; renormalising to `V₁(z)` costs `V₁(x^{1/6})/V₁(x^{1/10}) → 3/5`, in general `6α` | none structural; the factor `6α` grows with `α` |
| The switched masses | `SwitchedMass.switchedDensityBound` (`23/40`, `7/5000`), `switchedW_le_grid` | grid bounds on the densities of the triple ranges, which start at `z` and `y` | none structural |
| The switched distribution | `SwitchedBV.rpow_two_fifths_le_zN_mul_yN`, `switchedDistribution_of_siegelWalfisz` | the bilinear factor `α_j` is placed in `[x^{2/5}, 4x^{2/3}]`, using `α + β ⩾ 2/5` | lower limit on `α + β` (`1297/3000 ⩾ 2/5`) |
| The exceptions | `ChenDyadic.dyadicExc`, `card_dyadicExc_le` (`#exc ⩽ (4x + 1)/(z − 1)`), `exc_small` | squares `q² ∣ 2p + 1` with `q ∈ [z, y)`; the bound is `O(x^{1−α})` | none: `x^{1−α} = o(x/(log x)²)` for every `α > 0` |
| The constant comparison | `ChenDyadic.chenMarginD_ge`, `ChenMargin.chenMargin`, `chenMargin_ge` | `2f₀(θ/α) − ∫_α^β F₀((θ − t)/α)/t dt − (6/5)F₀(2.994)(D₀/2 + D₁) ⩾ 1/100` at `α = 1/10` | the binding upper limit (§49.1–49.2) |

**The second exponent `β`.** It enters in four places:
- the weight's ranges `[z, y)` and the triple shapes;
- the numerology `α + 3β > 1`, a lower limit on `β` that ties it to `α`;
- the upper end of `S₂`'s range, where a larger `β` subtracts more;
- the switched densities `δ(B₁)`, `δ(B₂)`, which start at `y`.

The upper-sieve range `α + β ⩽ θ` is an upper limit on `β`, but only as the obligation's
stated range. `β ⩽ 1/3` is the shape of the weight (the large triples need
`p₁ ⩽ (N/p₁)^{1/2}`).

### §49.1 The constraints in `(α, β)` (WS1)

The argument has four parameters:
- `z = x^α`;
- `y = x^β`;
- the sieve level `x^θ`, with `θ < 1/2` (Bombieri–Vinogradov);
- the switched sifting level `x^σ`, with `σ = 1/6` in the formalisation.

For it to go through, all of the following must hold.

1. **Numerology** (strict): `α + 3β > 1`. Source: the hypothesis `N < z·y³` of
   `chenWeight2_pos_isAlmostPrime`, proved as `NS_lt_zN_mul_yN_cube`; [MS2017] §6, (6.2), defines
   `B₁` and `B₂` with `x^{1/10}` and `x^{1/3−ε}`.
2. **The shape of the weight**: `β ⩽ 1/3`. The large triples `y ⩽ p₁ ⩽ p₂ ⩽ (N/p₁)^{1/2}`
   need `p₁ ⩽ N^{1/3}`.
3. **Lower sieve for `S₁`** (strict): `s₁ = θ/α > 2`, i.e. `α < θ/2`. The lower sieve
   function `f` vanishes on `(0, 2]` (`ChenMargin.sieveSmallF0`, Iwaniec's `f` at `κ = 1`,
   GSM 203 p. 202). The formal statement (`LinearSieveConcl`) also asks `s₁ ⩽ 6`, i.e.
   `α ⩾ θ/6`. That is a range of the obligation as stated, not a limit of the method.
4. **Upper sieve for the pieces of `S₂`**: `u = (θ − t)/α` for `t ∈ [α, β]`.
   `LinearSieveConcl` asks `1 ⩽ u ⩽ 5`, i.e. `α + β ⩽ θ` and `α ⩾ θ/6` (`uJ_mem`). Both
   are ranges of the obligation as stated. Below `u = 1` the bound
   `F₀(u) = 1/u` still holds, by sifting only up to the level.
5. **Switched sums**: sifting at `x^σ` with level `x^θ` gives `u = θ/σ`. The
   normalisation costs `V₁(x^σ)/V₁(x^α) → α/σ`. The coefficient of `δ` is
   `(α/σ)F₀(θ/σ)`. Since `sF₀(s) ⩾ 1`, with equality for `s ⩽ 3`, it is at least `α/θ`,
   with equality for every `σ ⩾ θ/3`. The formalisation's `σ = 1/6`, `θ/σ = 2.994`,
   attains it: `(3/5)F₀(2.994) = 0.1/0.499`. So `σ` is not a binding choice.
   - The switched distribution (`SwitchedBV`) places the bilinear factor in
     `[x^{2/5}, 4x^{2/3}]` using `α + β ⩾ 2/5`.
   - Under constraint 1, `α + β > (1 + 2α)/3 ⩾ 2/5` for every `α ⩾ 1/10`, so this never
     binds.
6. **Exceptions**: `#exc ≪ x^{1−α}` must be `o(x/(log x)²)`. This holds for every
   `α > 0` (`card_dyadicExc_le`, `exc_small`).
7. **The constant comparison** (strict): `M(α, β, θ) > 0`, where in the units of the
   weight `w = chenWeight2/2`
   `M(α, β, θ) = f₀(θ/α) − ½∫_α^β F₀((θ − t)/α) dt/t − (α/θ)(½δ₁(α, β) + δ₂(β))`.
   Its pieces:
   - `δ₁(α, β) = ∫_α^β ∫_β^{(1−a₁)/2} da₂ da₁/(a₁a₂(1 − a₁ − a₂))`;
   - `δ₂(β) = ∫_β^{1/3} ∫_{a₁}^{(1−a₁)/2} (same)`;
   - `f₀` and `F₀` are `f` and `F` divided by `2e^γ`.

   At `(α, β, θ) = (1/10, 1/3 − ε, 1/2 − ε)` this is `ChenMargin.chenMargin ε`, Paper
   Theorem 36. `chenMarginD_ge` is the same comparison at `ε = 1/1000`, in the units of
   `2w`, with `δ₁`, `δ₂` replaced by the grid bounds `23/40` and `7/5000`.

**Which binds first.**
- Constraints 1 and 4 together give `(1 − α)/3 < β ⩽ θ − α`, so `α < (3θ − 1)/2`.
- Constraint 3 gives `α < θ/2`.
- Both tend to `1/4` as `θ → 1/2`. At `θ = 0.499` they are `0.2485` and `0.2495`.
- Constraint 7 binds much earlier. With `β` chosen optimally, `M` turns negative between
  `α = 0.15` and `α = 0.16` (§49.2, rigorous by interval computation). So the constant
  comparison is the binding constraint, as the reviewer expected, at about `α ≈ 0.15`.
- The scan of §49.2 shows the best `β` is at the lower end `β ↓ (1 − α)/3` of the
  numerology. Lowering `β` shortens `S₂`'s range by more than it costs in the switched
  densities.

### §49.2 The admissible region (WS2)

**Structural ceilings, derived exactly.**
- From constraint 3: `α < θ/2 < 1/4`.
- From constraints 1 and 4 together: `(1 − α)/3 < β ⩽ θ − α`, so `α < (3θ − 1)/2 < 1/4`.
- The switched ranges impose nothing (constraint 5).
- So no `α ⩾ 1/4` is admissible for any `θ < 1/2`.

**The margin, as a function.** `M(α, β, θ)` is as defined in §49.1. Its dependence on
the parameters:
- **`θ`:** it increases in `θ`.
  - `f₀` increases.
  - `F₀((θ − t)/α)` is `1/u` on the range used for `α ⩾ 0.16`, so it decreases there.
  - `α/θ` decreases.
- **`α`:** no monotonicity in `α` is claimed. Three effects compete:
  - `f₀(θ/α)` decreases in `α`;
  - the switched coefficient `α/θ` increases;
  - `S₂`'s integrand changes shape.
- **`β`:** on the range scanned, the evidence below shows `M` decreasing in `β`.

**Evidence** (floating point, `tools/chen_exponent/margin_evidence.py`): `θ = 0.499`,
best `β` on a 41-point grid of `[(1 − α)/3, 1/3]`. Here S₁ is `f₀(θ/α)`, S₂/2 is the `S₂`
term and T is the switched term.

| `α` | best `β` | `M` | S₁ | S₂/2 | T |
|---|---|---|---|---|---|
| 0.100 | 0.30417 | +0.01822 | 0.28022 | 0.18911 | 0.07290 |
| 0.110 | 0.29667 | +0.01738 | 0.27910 | 0.18272 | 0.07900 |
| 0.120 | 0.29333 | +0.01443 | 0.27659 | 0.18102 | 0.08114 |
| 0.130 | 0.29000 | +0.01035 | 0.27179 | 0.17856 | 0.08288 |
| 0.140 | 0.28667 | +0.00576 | 0.26420 | 0.17421 | 0.08423 |
| 0.150 | 0.28333 | +0.00069 | 0.25384 | 0.16793 | 0.08521 |
| 0.200 | 0.26667 | −0.03149 | 0.16117 | 0.10821 | 0.08446 |

The best `β` is always at the lower end of the numerology. At the formalisation's point
the evidence gives `M(1/10, 997/3000, 0.499) ≈ 0.01661`, against the proved
`chenMargin_ge` bound `1/100`. In the units of `2w`, with the grid density bounds,
`chenMarginD` is `≈ 0.01740` against its proved bound `1/100`.

**Rigorous bounds** (`tools/chen_exponent/run_interval.py`).
- **Method:** interval arithmetic in `mpmath.iv` with outward rounding.
  - Every integral is enclosed piecewise, using monotone endpoints of each factor:
    - `log(t − 1)/t` is increasing on `[2, 4]`;
    - `I(u)` and `1 + I(u)` are increasing;
    - `1/u`, `1/t` and `1/a` are monotone;
    - the closed-form inner integrals `(1/c)log((c − β)/β)` and `(1/c)log((1 − 2a)/a)` are
      bounded factor by factor.
  - 400 to 600 pieces are used.
- **Status:** these are computations, not Lean proofs, and are labelled "rigorous by
  interval computation".

Lower bounds, at `θ = 0.499` and `β = (1 − α)/3 + 10⁻⁴`, which satisfies `α + 3β > 1`:

| `α` | `M ⩾` |
|---|---|
| 1/10 (`β = 997/3000`) | 0.015755 |
| 1/10 | 0.017685 |
| 11/100 | 0.016971 |
| 3/25 = 0.12 | 0.014063 |
| 2/15 ≈ 0.1333 | 0.008546 |
| 7/50 = 0.14 | 0.005448 |
| 3/20 = 0.15 | 0.000408 |

Upper bounds, over every `θ ⩽ 1/2` and every `β ∈ [(1 − α)/3, 1/3]`, covered by 40
subintervals:
- On `[b₀, b₁]`, the bound uses `S₂ ⩾ ∫_α^{b₀}`, `δ₁ ⩾ ∫_α^{b₀}∫_{b₁}^{(1−a₁)/2}` and
  `δ₂ ⩾ δ₂(b₁)`.
- `θ = 1/2` is used through the monotonicity in `θ`.

| `α` | `sup M ⩽` |
|---|---|
| 4/25 = 0.16 | −0.001150 |
| 17/100 | −0.006934 |
| 9/50 | −0.013151 |
| 1/5 | −0.026891 |

**Conclusion of WS2.**
- **Largest `α` established:** `α = 3/20`, rigorous by interval computation. There,
  `M(3/20, (1 − 3/20)/3 + 10⁻⁴, 0.499) ⩾ 0.0004 > 0`.
- **Upper bound `α* = 4/25`:** `M < 0` for every admissible `β` and every `θ < 1/2`. So,
  within this weighting, the reachable exponent lies in `(0.15, 0.16)`.
- **What `M < 0` covers.** It concerns this weighting with its term-by-term bounds:
  - Chen's weight `1 − ½Σ − ½Σ − Σ`;
  - the linear-sieve functions;
  - the switched upper bound at the optimal `σ`;
  - exact densities.

  It is not a statement about the theorem itself.
- **Status:** none of this is a Lean theorem. The formal exponent remains `1/10` unless
  WS4 says otherwise.

### §49.3 `3/11`, and the subtraction route (WS3)

**1. Raising `z` to `x^{3/11}` fails, by hand and rigorously.** Two reasons, each enough
on its own.
- **(a) The main term vanishes.** At `α = 3/11`, for every `θ < 1/2`,
  `s₁ = θ/α = 11θ/3 < 11/6 < 2`. Since `f(s) = 0` for `s ⩽ 2`, `f₀(s₁) = 0`. Then
  `M = −½∫(…) − (α/θ)(½δ₁ + δ₂) < 0`, because both subtracted terms are positive.
- **(b) The ranges are inconsistent.** The numerology needs `β > (1 − 3/11)/3 = 8/33 ≈
  0.2424`. The formal upper-sieve range needs `β ⩽ θ − 3/11 < 1/2 − 3/11 = 5/22 ≈ 0.2273`.
  `3/11` also exceeds both structural ceilings of §49.2, since `3/11 > 1/4`.

**2. Subtracting small factors, keeping `α = 1/10`.**
- **The set `B`:** the support primes `p` (counted in `dyadicSupport`) for which some
  prime `q ∈ [x^{1/10}, x^γ)` divides `2p + 1`.
- **Their weight:** such `q` lies in `[z, y)`, so `chenWeight2(2p + 1) ⩽ 1`. That is,
  `w ⩽ ½`.
- **The count:** `#{p counted with all factors ⩾ x^γ} ⩾ (Σ w₂ − #B − 2·#exc)/2`, writing
  `w₂ = chenWeight2`.
- **The bound on `#B`:** the `S₂`-type upper sieve, restricted to `q < x^γ`, gives
  `#B ⩽ X₁V₁(z)·2e^γ·(∫_{1/10}^{γ} F₀(4.99 − 10t) dt/t + o(1))`.
- **The test:** the route succeeds exactly when this integral, in units of `2w`, is
  below the margin `m_D` of `chenMarginD_ge`. It is the same comparison as §49.1
  constraint 7, with `B` given weight `0` instead of `½`.

The values:
- **At `γ = 3/11`:** the integral is `≈ 0.326` (evidence), about 19 times the actual
  margin `m_D ≈ 0.0174`. The route fails, as the reviewer expected: the count is a
  constant fraction of the main term.
- **Largest `γ`, evidence**, from `tools/chen_exponent/subtraction_evidence.py`:
  - against the actual `m_D ≈ 0.01740`: `γ ≈ 0.1062`;
  - against the proved `m_D ⩾ 1/100`: `γ ≈ 0.10354`.
- **Largest `γ`, rigorous:** using `F₀(u) ⩽ 1/3` for `u ⩾ 3` (`F₀` is `1/u` at 3 and
  decreasing), the integral is at most `(1/3)·log(10γ)`. That is `< 1/100` exactly when
  `γ < e^{0.03}/10 ≈ 0.10304`.
- **Lean target, `γ = 51/500 = 0.102`:**
  - `(1/3)·log(1.02) ⩽ (1/3)·(1/50) < 1/100`, with room `1/300` for the `η` losses.
  - The pieces `[t_i, t_{i+1})`, `i < 6`, of `ChenSmallTerm` at `J = 697` cover exactly
    `[1/10, 51/500)`, since `t_i = 1/10 + i/3000`.
  - Every such piece has `u_i ⩾ 3.97 ⩾ 3`.
  - So the existing per-piece machinery (`linearSieveHyp_piece`,
    `sum_primesRange_inv_pred_bounds`) and the proved `chenMarginD_ge` suffice. No new
    constant comparison of the size of `ChenMargin.lean` is needed.
  - This is a genuine improvement over `1/10` within the existing machinery, so WS4
    runs.
- **A sharper bound on `#B`:** sifting `(2p + 1)/q` up to its level rather than at `z`
  would replace `F₀((θ − t)/α)` by `α/(θ − t)`. The gain is small (evidence), and it is
  not used.

**3. Where `3/11` comes from.** Not found in any source opened.
- **[17, Theorem 6]** (GLSU 2020, pp. 408–409, read in Brief 92) states the size
  condition `t^{3/11}` as a reproduction of [3, Theorem 25.11]. It gives no derivation.
- **[3]** (*Opera de Cribro*) was not available and was not opened.
- **[MS2017] §6** and its appendix A.2 use `z = x^{1/10}` and `y = x^{1/3−ε}`
  ((6.2), and "Lemma A.1 with z = x^{1/10}").
- **Halberstam [11]**, re-opened for this brief from the Numdam scan:
  - p. 281 states Chen's theorem with no size condition, and with `P_k` "having at most
    k prime divisors, equal or distinct", so with multiplicity;
  - p. 282 uses the weight `1 − ½Σ_{x^{1/10} ⩽ p₁ < x^{1/3}} − ½Σ Σ` with sifting
    `(ap + h, P(x^{1/10})) = 1`.

  Neither shows `3/11`. Which weighting or parameters give `3/11` is therefore not
  established here, and the builder does not reconstruct [3] from memory. What can be
  said is only what §49.1–49.2 imply:
  - with Chen's weight and this term-by-term analysis, no `α ⩾ 4/25` is reachable;
  - so the size condition `t^{3/11}` cannot come from sifting at `x^{3/11}` with this
    weight;
  - it must come from a different device, for example a different weight, or a count
    of the small factors that does better than the linear sieve.

### §49.4 The Lean improvement (WS4)

`SophieGermain/LowerBound/ChenCountExponent.lean` (470 lines) runs the subtraction route of
§49.3 at `γ = 51/500`. It reuses the existing machinery and proves no new constant
comparison.
- **The upper sieve function:** `sieveF0_le_third` gives `F₀(s) ⩽ 1/3` on `[3, 4]`, from
  `φ(u) ⩽ 1/3` on `[2, 3]`.
- **The small-factor set:** `smallFactorSet` is `B`.
  - `exists_piece_six` places every prime of `[x^{1/10}, x^{51/500})` in one of the first
    six pieces of `ChenSmallTerm` at `J = 697`, where `t_i = 1/10 + i/3000`.
  - `card_smallFactorSet_upper` (conditional on the linear sieve and Siegel–Walfisz) bounds
    `#B` by `X₁V₁·2e^γ·101101/15000000`. It uses six pieces, each at most
    `X₁·(1/300 + 1/30000)·V₁·2e^γ·(1/3 + 1/3000)`.
- **The lower bound:** `dyadicWeighted_ge_XV` is `dyadic_positive`'s argument with a smaller
  `η` budget. It gives `X₁V₁·2e^γ·19/2000 ⩽ Σ w₂`, losing `1/4000` on the main and small
  terms and `1/4000` on the switched sums.
- **The counting lemma:** `dyadicWeighted_sub_le_exp`, for `x ⩾ 2` with `N < z·y³`, gives
  `(Σ w₂ − #B − 2·#exc)/2 ⩽ chenCountExp x`. On `B` the weight is at most `1`
  (`weight_le_one_of_small`), since its small prime is in `[z, y)`.
- **The constant:**
  - `19/2000 − 101101/15000000 = 41399/15000000 ⩾ 1/400`;
  - `X₁V₁ ⩾ vConst·x/(2(log x)²)`;
  - the exceptions are taken at `vConst·2e^γ/1600`;
  - so `K = vConst·2e^γ/3200`, about `1.8 × 10⁻⁸`.
- **The headline:** `chenCountExp_lower`, with no premises.
  `chenCountExp_le_chenCountRough` and `chenCountRough_lower_of_exp` tie it to Brief 93.
- **Sanity anchor:** `SanityChenExp.lean` checks `chenCountExp 10 = 3`, since
  `10^{51/500} ⩽ 2`.

The honesty frame:
- `K` is explicit; `X₀` is ineffective (Siegel–Walfisz).
- `51/500` is a small step above `1/10`, and nowhere near `3/11`. The literature's `3/11`
  is not reproduced.
- This is a formalisation of a known kind of argument, not new.
- Nothing here is about `2p + 1` prime.

## §50 Brief 95: the factor-size exponent, part two

**Conclusion.**
- **The exponent now proved is `103/1000`.** `ChenCountExponent2.chenCountExp2_lower`, with
  no premises, gives `K = vConst·2e^γ/80000`, 25 times smaller than Brief 94's, and an
  ineffective `X₀`. It is the limit of the subtraction route against the proved margin
  (§50.0). `chenCount_lower` (`1/10`) and `chenCountExp_lower` (`51/500`) are unchanged.
- **Where 3/11 comes from:** opened sources confirm that it is attributed to Iwaniec's
  1996 Rutgers course notes (Green–Tao §6, for `p + 2`) and to *Opera de Cribro* Theorem
  25.11 (GLSU). None describes the method.
- **Part B recommendation:** not determinable from opened sources. On our own analysis, a
  plain linear-sieve route needs a level of distribution above `x^{6/11}` (a new
  distribution theorem, large). A switching device for the small-factor range is the
  alternative, at an unknown constant.

### §50.0 The subtraction threshold against the Lean margin (WS0)

**1. The margin used.** The threshold `γ < e^{0.03}/10` of §49.3 was derived against the
**Lean-proved** margin `chenMarginD_ge` (`m_D ⩾ 1/100`, in the units of `2w`, i.e. of
`chenWeight2`). It was not derived against an interval value. The values in §49.2
(`M ≈ 0.0177` at `α = 1/10`, best `β`) are in the units of `w`, with exact densities. They
are a different quantity and play no part in Part A.

**2. The derivation.** The normalised unit is `X₁·V₁(x^{1/10})·2e^γ`.
- **The margin:** `2S₁ − S₂ − T₀ − 2T₁ ⩾ X₁V₁·2e^γ·(m_D − η-losses)`, with `m_D ⩾ 1/100`
  (`chenMarginD_ge`).
- **The cost of subtracting:**
  - `B_γ` is the set of support primes with a prime factor of `2p + 1` in
    `[x^{1/10}, x^γ)`. On `B_γ` the weight `chenWeight2` is at most `1`, so the count loses
    at most `#B_γ`.
  - The upper linear sieve on `q ∈ [x^{1/10}, x^γ)` gives
    `#B_γ ⩽ X₁V₁·2e^γ·(Σ_q F₀(u_q)/(q − 1)/X₁-normalised + o(1))`.
  - In the continuum this is `∫_{1/10}^{γ} F₀(4.99 − 10t) dt/t`.
- **The bound on `F₀`:** `F₀(u) ⩽ 1/3` for `3 ⩽ u ⩽ 4` (`sieveF0_le_third`). Every `u` here
  lies in `[3.96, 3.99]` for `γ ⩽ 0.104`. So the cost is at most `(1/3)·log(10γ)`.
- **The condition:** `(1/3)·log(10γ) < 1/100`, i.e. `γ < e^{0.03}/10 ≈ 0.1030455`. This is
  **exact for that continuous bound**, with no slack: the `η` losses and the
  discretisation come on top. With the true `F₀`, the threshold is `γ ≈ 0.10354`. That
  figure is evidence (§49.3).

**3. The discretisation at `γ = 103/1000`.**
- **The covering:** the pieces of `ChenSmallTerm` at `J = 697` have `t_i = 1/10 + i/3000 =
  (300 + i)/3000`. `[1/10, 103/1000)` is exactly the first **nine** pieces, `t₉ = 103/1000`.
- **Brief 94's per-piece bound fails here.** It uses `log(t_{i+1}/t_i) ⩽ 1/300`, giving a
  cost of `(1/3)·(9/300) = 1/100` exactly. That is zero slack, and the positive `η` losses
  then make it fail.
- **A refined per-piece bound, on the same pieces:** `log(t_{i+1}/t_i) ⩽ t_{i+1}/t_i − 1 =
  1/(300 + i)`. The cost is then at most
  `(1/3)·H` with `H = Σ_{i=0}^{8} 1/(300 + i) ≈ 0.0296074`. That is `≈ 0.0098691 < 1/100`,
  a rational slack of `1/100 − H/3 ≈ 1.31 × 10⁻⁴` before `η`. Here `H` is an exact rational,
  evaluated in Lean by `norm_num`.
- **The `η` budget for WS1:**
  - the main and small terms lose `1/100000`;
  - the two switched bounds lose `3·(1/300000) = 1/100000`;
  - each piece uses `F₀ + 1/300000` and `Σ_q 1/(q − 1) ⩽ 1/(300 + i) + 10⁻⁶`.
- **The result** (rational arithmetic, checked in Lean by `norm_num`):
  `1/100 − 2/100000 − (1/3 + 1/300000)(H + 9·10⁻⁶) ⩾ 1/10000`. This leaves
  `X₁V₁·2e^γ/10000` for the count.

**Conclusion of WS0.** `103/1000` does not fit with Brief 94's per-piece bound. It does fit
on the same `J = 697` pieces with the refined per-piece bound `1/(300 + i)`, with rational
slack `≈ 1.31 × 10⁻⁴` before `η` and `⩾ 10⁻⁴` after. WS1 runs at `γ₁ = 103/1000`. The price
is the constant:
- the slack is `10⁻⁴` against Brief 94's `1/400`;
- the explicit constant becomes `vConst·2e^γ/80000`, against Brief 94's `/3200`;
- that is 25 times smaller.

### §50.1 Part A in Lean (WS1)

`SophieGermain/LowerBound/ChenCountExponent2.lean` (447 lines; `ChenCountExponent.lean` is
not edited) runs §50.0 at `γ₁ = 103/1000`.
- **The pieces:**
  - `exists_piece_nine` places every prime of `[x^{1/10}, x^{103/1000})` in the first nine
    `J = 697` pieces;
  - `log_ratio_697_le_inv` gives the per-piece bound `1/(300 + i)`;
  - `nine_piece_cost_le` checks the exact rational inequality of §50.0 by `norm_num`.
- **The bounds:**
  - `card_smallFactorSet2_upper` (conditional on the linear sieve and Siegel–Walfisz)
    bounds `#B`;
  - `dyadicWeighted_ge_XV2` gives the positivity with the `η` budget `1/100000 + 3/300000`,
    in the units `X₁V₁·2e^γ`: `499/50000`.
- **The count:** `chenCountExp2` with factors `⩾ X^{103/1000}`.
  `chenCountExp2_le_chenCountExp` (`X ⩾ 1`) relates it to Brief 94's count.
- **The headline:** **`chenCountExp2_lower`**, with no premises:

      vConst·(2e^γ)/80000 · X/(log X)² ⩽ chenCountExp2 X   for all X ⩾ X₀.

  **`K` is 25 times smaller than Brief 94's** (`/80000` against `/3200`), because the slack
  is `10⁻⁴` against `1/400`. `X₀` is ineffective.
- **Sanity anchors:** `SanityChenExp2.lean` checks:
  - `chenCountExp2 10 = 3`;
  - `sanity_uniform_bound_too_weak`, which shows Brief 94's uniform bound `1/300` would not
    fit.

### §50.2 Where 3/11 comes from (WS2)

Sources opened, with what each contains:

1. **Green–Tao**, "Restriction theory of the Selberg sieve, with applications",
   arXiv:math/0405581v2 (10 May 2005). Read in the arXiv HTML rendering, which has no
   printed page numbers; the PDF has 36 pages.
   - **What it says:** §6, "Arithmetic progressions of Chen primes", says Chen proved the
     smallest prime factor of `p + 2` can be taken `⩾ p^{1/10}`. It then says that in
     Iwaniec's unpublished notes \[22\] "one may find a proof of Chen's theorem which leads
     to the value γ = 3/11".
   - **How it uses 3/11:** for that section a Chen prime is a `p` with `p + 2` prime or
     `p₁p₂` with `p₁, p₂ > p^{3/11}`. **Theorem 6.1**, quoted "from \[22\]", gives at least
     `c₁N/log²N` Chen primes in `(N/2, N]`.
   - **Footnote 3:** \[22\] counts in `[0, N]`, not `(N/2, N]`, and the proof adapts.
   - **Reference \[22\]:** H. Iwaniec, *Sieve methods*, Graduate course, Rutgers 1996. The
     entry itself does not say "unpublished"; the body text does.
   - **The method:** not described: no weights, no level of distribution, no switching.
   - **Correction to the reviewer's reading:** the attribution is as the reviewer saw it.
     But the statement concerns **`p + 2`** (Chen's twin form), not `2p + 1`, and the
     exponent bounds the two factors of `p + 2` by `p^{3/11}`.
2. **Cui–Li–Xue**, "On sums of subsets of Chen primes", arXiv:1206.2471v1 (2012), §1. It
   uses the same definition (`p₁, p₂ > p^{3/11}`), credits "Chen \[1\] and Iwaniec \[8\]",
   and cites \[8\] = Iwaniec, *Sieve methods*, Rutgers 1996. No derivation.
3. **Yamada**, "Explicit Chen's theorem", arXiv:1511.03409v2, §1. It says Nathanson's
   *Additive Number Theory* Chapter 10 gives a proof of Chen's theorem "based on Iwaniec's
   unpublished lecture note", using the Rosser–Iwaniec linear sieve. Yamada itself never
   mentions `3/11` or a factor-size exponent.
4. **Already extracted:**
   - Garcia–Luca–Shi–Udell (2020), Theorem 6, pp. 408–409 (Brief 92): states `t^{3/11}` for
     linear forms, citing *Opera de Cribro* Theorem 25.11, with no derivation;
   - Matomäki–Shao §6 (Brief 94): uses `x^{1/10}` and `x^{1/3−ε}`;
   - Halberstam pp. 281–282 (Brief 94): uses `x^{1/10}` and `x^{1/3}`.
5. **Not opened:** Iwaniec's 1996 Rutgers notes (no accessible copy found); Nathanson's
   book, Chapter 10; Friedlander–Iwaniec, *Opera de Cribro*, Chapter 25.

**Conclusion of WS2.** The attribution of 3/11 to Iwaniec's 1996 Rutgers course is
confirmed in two opened sources. Green–Tao states it for `p + 2`; GLSU states it for linear
forms, via *Opera de Cribro* Theorem 25.11. **No opened source contains the derivation or
describes the method.** Nothing below is presented as Iwaniec's or Friedlander–Iwaniec's
argument.

### §50.B What a 3/11 weighting would need (WS3: a feasibility map)

No opened source describes the method (§50.2). Everything in this section is therefore
**our analysis, not from a source**, unless a source is named.

**1. Why the project's weights cannot reach it** (from Briefs 94–95).
- **Raising the sifting level:** with Chen's weight the size condition is the sifting
  level `z = x^α`. The lower linear sieve at level `x^θ` is positive only for
  `s = θ/α > 2`. With `θ ⩽ 1/2` (Bombieri–Vinogradov-type input) that means `α < 1/4 <
  3/11`. Well before that, the constant comparison is negative from `α = 4/25`, by interval
  computation (§49.2).
- **Subtracting the small factors** `[x^{1/10}, x^γ)` with the upper linear sieve: the
  cost is about `0.326` at `γ = 3/11`, against a margin of about `0.017`. Against the
  proved margin the route stops at `γ ≈ 0.103` (§50.0, Lean at `103/1000`).

**2. What has to change: candidate ingredients.** The sources do not show which of these
is used.
- **(a) A level of distribution above `x^{1/2}`.**
  - **What it gives:** a lower sieve with sifting level `x^{3/11}` needs `θ > 6/11 ≈
    0.545`, since `f(s) = 0` for `s ⩽ 2`. This is an exact consequence of the linear sieve's
    `f`.
  - **What it needs:** level `θ > 6/11` for the remainders of the linear sieve on
    `{2p + 1 : p ⩽ x}`, i.e. for primes in residue classes `p ≡ −1/2 (mod d)`, with
    well-factorable weights. The class is fixed by `2p + 1`, so a statement uniform in a
    fixed class `a` would apply.
  - **Not checked here:** results of Bombieri–Friedlander–Iwaniec type give a level beyond
    `1/2` for well-factorable weights and a fixed class. **We did not open such a source in
    this brief**, so we name no theorem and no exponent. Whether it is used for 3/11 is not
    known from opened sources.
  - **With it:** the Chen weight with `z = x^{3/11}` and a suitable `y` would have to be
    re-optimised. The S₂ and switched terms would change too, and their positivity is not
    checked here.
- **(b) A switching device for the small-factor range.** Instead of bounding
  `Σ_{x^{1/10} ⩽ q < x^{3/11}} S(A_q, q)` above by the upper linear sieve (our cost 0.326),
  treat it like Chen's large-factor term: write `2p + 1 = q·m` and swap the roles of `p`
  and the factorisation. This needs a remainder estimate for a bilinear sum of the shape
  the project's `SwitchedDistribution` handles, over new ranges. Whether the resulting
  constant beats 0.326 is not computed here.
- **(c) A different weight.** A Richert-type logarithmic weight, or Chen's weight with a
  different `y` and more terms, could change the constant comparison. Brief 94's region
  analysis covers only the present weight family. Other families are not analysed.
- **(d) The sources name nothing else** (§50.2).

**3. The project's distance to each.**

| ingredient | already in Lean | missing | rough size |
|---|---|---|---|
| (a) level `> 6/11` | the linear sieve `linearSieve_proved` at level `x^{1/2}`; Bombieri–Vinogradov for `Λ` from `siegelWalfisz_proved`; `wellFactorableBV_obligation` reduced, at level `x^{1/2−ε}` only | a distribution theorem beyond `x^{1/2}` for primes in a fixed class with well-factorable weights. In the literature such results use the dispersion method and bounds for sums of Kloosterman sums; none of that is in the project or, as far as we know, in mathlib | very large: larger than the whole Bombieri–Vinogradov arc (Briefs 61–70) and the Siegel arc (84–90) together; not estimated more precisely |
| (b) switching for small factors | `SwitchedSieve`, `SwitchedMass`, `SwitchedDistribution` (the switched sums at sifting `x^{1/6}`), and the Brief 94–95 subtraction | the switched sum over new ranges, its density integral, a new constant comparison, and an analysis of whether it fits | about the size of the switched-sum arc, several briefs, *if* the constant works; unknown whether it does |
| (c) another weight | the margin machinery (`ChenMargin`, interval tools in `tools/chen_exponent/`) | a weight family and its region analysis; then a new margin proof of `ChenMargin.lean`'s size | one brief of analysis; a Lean margin proof is of `ChenMargin.lean`'s size if it works |

**4. Recommendation: not determinable from opened sources.**
- **Unknown:** which device gives 3/11 cannot be determined without Iwaniec's notes or
  *Opera de Cribro* Chapter 25.
- **Our analysis:** a plain linear-sieve route needs level `> 6/11`, i.e. a new
  distribution theorem, large. A switching route (b) might avoid that, at an unknown
  constant.
- **The cheapest next step, if any:** obtain and open *Opera de Cribro* Chapter 25 (or
  Nathanson, Chapter 10). Failing that, run a records-only evidence computation of route
  (b)'s constant before any Lean.
- **The decision to start is Alby's.**

## §51 Brief 96: what gives 3/11, and does it carry over to 2p + 1?

**Conclusion.**
- **What gives 3/11: not determined from opened sources.**
  - Every exposition opened that shows a mechanism works at level 1/2 and sifts at
    `x^{1/8}` or `x^{1/10}`.
  - The only located pointer is Tao's comment that *Opera de Cribro* §25.6 allows
    `z = x^{3/11}`; the book was not opened.
  - Tested in the Brief 94 model, rigorous by interval computation: the project's weight
    reaches `α = 3/11` if the lower sieve and the `S₂` upper sieve both have level about
    `x^{0.571}`, just below `x^{4/7}`. No level up to 0.565 suffices.
- **Does it carry over to 2p + 1: unclear.**
  - The local factors and the switched sums carry over.
  - The located level-`4/7` theorem (Bombieri–Friedlander–Iwaniec, as stated by Lichtman)
    needs a fixed integer residue class. For `2p + 1` the class `−2̄ (mod d)` varies with
    `d`, so it would need a stated `a·b̄` form or a re-proof.
  - Formalising Route B is very large. Route A (`X^{1/8}` at level 1/2) needs no new
    analytic input.

### §51.1 The expositions, tabulated (WS1)

`z` is the sifting level, `y` the end of the small-prime range of the weight, and `D` the
sieve level. Every row was opened on 2026-12-25 unless it says otherwise.

| source (opened at) | problem | `z` | `y` | `D` and remainder input | weight | factor size stated | 3/11? |
|---|---|---|---|---|---|---|---|
| Tao, *254A Supplement 5: the linear sieve and Chen's theorem* (blog, 29 Jan 2015), §3 | `p + 2` | `x^{1/8}` | `x^{1/3}` | `D = x^{1/2−ε}`. Bombieri–Vinogradov (his Notes 3, Thm 17) for `A₁` and `A_{2,p}`; the general Bombieri–Vinogradov (Notes 3, Thm 16) with Siegel–Walfisz for the switched sum `A₃`, upper sieve at sifting level `D^{1/(1+ε)}` | Chen's: `1 − ½Σ_{p ⩽ x^{1/3}} 1_{p∣n} − ½Σ 1_{n = p₁p₂p₃}` (his Lemma 11) | "each of which is at least `p^{1/8}`" (§3) | in the **comments**: Tao's reply of 10 July 2019 says that §25.6 of Friedlander–Iwaniec allows `z` as large as `x^{3/11}`. No mechanism is given. An anonymous comment proposes `z = x^{1/k}` with `k ≈ 7.585` for the same argument. That is evidence only, not checked |
| R. Baxter, "Chen's Theorem", Columbia, Spring 2024 (`math.berkeley.edu/~avizeff/additive/talk_19.pdf`), pp. 1–3 (text extracted only from pp. 1–3) | Goldbach, `N = p + P₂` | `N^{1/8}` (eq. (1)) | `N^{1/3}` (eq. (2)) | not reached in the extracted pages | `1 − ½Σ_{z ⩽ q < y} k − ½Σ_{z ⩽ p₁ < y ⩽ p₂ ⩽ p₃}` (eq. (3)); Theorem 3 is the Chen-type lower bound | none in pp. 1–3 | not in pp. 1–3 |
| Bordignon–Johnston–Starichkova, arXiv:2207.09452v6, §5 eq. (104), Lemma 37 (read through the arXiv HTML; §§6–11 not read) | Goldbach, explicit | `N^{1/8}` | `N^{1/3}` | explicit distribution in progressions at level about 1/2 (§4, Lemmas 35–36); no well-factorable form and no level above 1/2 in the parts read | Nathanson's Theorem 10.2 form (Lemma 37) | none in the parts read | not in the parts read |
| Matomäki–Shao, arXiv:1512.03213v2 (Compositio 153 (2017) 1220–1256), Hypothesis 6.3, Theorem 6.4, Appendix A, Lemma A.1 | linear forms | `x^{1/10}` | `x^{1/3−ε}` | `x^{1/2−ε}` with **well-factorable** weights. Lemma A.1 is the linear sieve with Iwaniec's well-factorable error term (Acta Arith. 37 (1980)), cited from *Opera de Cribro* Theorems 12.19–12.20 | Chen's, in general form | prime factors `⩾ x^{1/10}` (Theorem 6.4) | no |
| Halberstam, Astérisque 24–25 (1975), pp. 281–282 (Brief 94) | Goldbach and `p + 2` | `x^{1/10}` | `x^{1/3}` | Bombieri–Vinogradov at level 1/2 | `1 − ½Σ − ½ΣΣ` | none stated | no |
| Green–Tao, arXiv:math/0405581v2, §6 (Brief 95); J. Théor. Nombres Bordeaux 18 (2006) 147–182 | `p + 2` | — | — | — | — | `p₁, p₂ > p^{3/11}`, attributed to Iwaniec's 1996 Rutgers notes | yes, attribution only |
| Lichtman, arXiv:2109.02851v2, §1 eq. (1.3) and Theorem 2.2 | twin-prime upper bound, not Chen | — | — | states the Bombieri–Friedlander–Iwaniec theorem (their \[2, Theorem 10\]). For a **fixed** `a ∈ ℤ` and a well-factorable `λ` of level `Q ⩽ x^{4/7−ε}`, the `λ`-weighted sum over `q ⩽ Q`, `(q, a) = 1`, of `π(x; q, a) − π(x)/φ(q)` is `≪_{a,A,ε} x/(log x)^A`. Also Maynard `x^{7/12}` and his own `x^{10/17}` for modified weights | — | — | no |

**Tried and not opened:**
- Motohashi, *Sieve methods and prime number theory*, TIFR Lectures 72: the URL
  `www.math.tifr.res.in/~publ/ln/tifr72.pdf` failed its certificate check, and
  `mathweb.tifr.res.in/~publ/ln/tifr72.pdf` returned 404;
- Iwaniec, *Sieve methods*, Rutgers 1996: no copy found;
- Nathanson, *Additive Number Theory: The Classical Bases*, Chapter 10: not open;
- Friedlander–Iwaniec, *Opera de Cribro*, §25.6 and Theorem 25.11: not open;
- Bombieri–Friedlander–Iwaniec (Acta Math. 156 (1986)), and Iwaniec, Acta Arith. 37
  (1980): not opened. They are cited above only as their statements appear in Lichtman and
  Matomäki–Shao.

**What WS1 establishes:**
- Every exposition opened that gives a mechanism runs at level 1/2. With Bombieri–Vinogradov
  or its well-factorable form, the sifting level is `x^{1/8}` (Tao, Baxter,
  Bordignon–Johnston–Starichkova) or `x^{1/10}` (Halberstam, Matomäki–Shao).
- The one pointer to 3/11 with a location is Tao's comment: *Opera de Cribro* §25.6, which
  was not opened.
- No opened source shows the mechanism behind 3/11.

### §51.2 Testing mechanisms for 3/11 (WS2)

**The model.** The margin of §49.1 is
`M(α, β; θ₁, θ₂, θ₃) = f₀(θ₁/α) − ½∫_α^β F₀((θ₂ − t)/α) dt/t − (α/θ₃)(½δ₁ + δ₂)`, in
`w`-units:
- `θ₁` is the level of the lower sieve on `S₁`;
- `θ₂` is the level of the upper sieve on the `S₂` pieces;
- `θ₃` is the level of the upper sieve on the switched sums.

`tools/chen_exponent/margin_levels.py` implements it. Raising a level is a **hypothesis**
about an input, not a fact. The model itself is the one Brief 94 derived for the project's
weight. Using it at `α > 1/4` with levels above 1/2 is **our analysis, not from a source**,
and is not checked in Lean.

**1. Regression.** At equal levels `0.499` the new code reproduces Brief 94. In evidence:
`M(0.1, 0.30010) = 0.018177876` and `M(0.15, 0.28343) = 0.000668851`, identical in both
codes. Rigorous: `M ⩾ 0.017685` at `(1/10, 3/10 + 10⁻⁴)`, as in §49.2.

**2. The 1/8 route, at level 1/2** (the project's existing inputs). Rigorous by interval
computation, at `θ = 0.499`:
- `M ⩾ 0.003765` at `α = 1/8`, `β = 1/3`: the seminar note's and Tao's parameters (R1);
- `M ⩾ 0.012114` at `α = 1/8`, `β = 7/24 + 10⁻⁴`, the project's best `β` (R2).

So `X^{1/8}` is reachable with the existing analytic inputs and a new margin proof. This is
not new information beyond §49.2, which already gave `M ⩾ 0.000408` at `α = 3/20`. In the
Lean units (`2w`) the margin at `1/8` is about `0.024`, against the `1/100` proved for
`1/10`.

**3. The level hypothesis.** The evidence scan (`levels_evidence.py`) is floating point:
| `θ₁` | `θ₂` | `θ₃` | largest `α` with `M > 0` (evidence) | `M` at `α = 3/11`, best `β` |
|---|---|---|---|---|
| 1/2 | 1/2 | 1/2 | 0.1513 | inadmissible (`f₀(11/6) = 0`) |
| 1/2 | 1/2 | 4/7 | 0.1702 | inadmissible |
| 1/2 | 1/2 | 3/5 | 0.1758 | inadmissible |
| 1/2 | 4/7 | 1/2 | 0.1922 | −0.0431 |
| 1/2 | 4/7 | 4/7 | 0.2022 | −0.0380 |
| 1/2 | 3/5 | 3/5 | 0.2099 | −0.0361 |
| 4/7 | 1/2 | any | 0.2485 | inadmissible (`α + β ⩽ θ₂` fails) |
| 4/7 | 4/7 | 1/2 | 0.2731 | +0.0018 |
| 4/7 | 4/7 | 4/7 | 0.2759 | +0.0070 |
| 3/5 | 3/5 | 3/5 | 0.2948 | +0.0468 |

The smallest common level that reaches 3/11 is `≈ 0.56705`; with `θ₃ = 1/2` it is
`θ₁ = θ₂ ≈ 0.57027` (evidence). At `α = 3/11` the best `β` is at the bottom of its range,
`β ↓ α`: the `S₂` range is empty, and only the triples remain.

Rigorous by interval computation (`run_levels.py`):
- **(R3)** at levels `(0.571, 0.571, 0.571)`, just below `4/7`: `M(3/11, 3/11 + 10⁻⁴) ⩾
  0.006213`;
- **(R4)** at levels `(0.571, 0.571, 0.499)`: `M(3/11, 3/11 + 10⁻⁴) ⩾ 0.000963`;
- **(R5)** at all levels `⩽ 0.565`: `sup_β M(3/11, β) ⩽ −0.002834`;
- **(R6)** at levels `⩽ (1/2, 0.6, 0.6)`: `sup_β M(3/11, β) ⩽ −0.033458`;
- exactly: `θ₁ > 6/11` is necessary, since `f₀(s) = 0` for `s ⩽ 2`.

**Which levels were raised:** to reach 3/11 with these weights, both the lower sieve
(`θ₁`) and the upper sieve on the `S₂` pieces (`θ₂`) must be raised to about 0.57, just
below 4/7. The switched sums can stay at 1/2.

**4. Other mechanisms.**
- **A switching argument for the small factors**, or a different weight: no opened source
  describes one. They do not fit this framework without a derivation of their densities,
  so they are not tested.
- **Subtraction** (Briefs 94–95) is the special case already tested; it stops at `103/1000`
  against the proved margin.

**Conclusion of WS2: no source shows the mechanism.** Of the mechanisms tested, the level
hypothesis reaches 3/11 with the project's weight, rigorous by interval computation in the
Brief 94 model. It needs level `x^{0.571}`, just below `x^{4/7}`, for the lower and upper
sieves on `{2p + 1}`; the switched sums stay at 1/2. No level up to 0.565, and no
combination with `θ₁ = 1/2`, reaches it. The numerology matches Tao's pointer to *Opera de
Cribro* §25.6 and the Bombieri–Friedlander–Iwaniec level `4/7`. That Friedlander–Iwaniec
**use** this mechanism is not established from opened sources.

### §51.3 Does it carry over to 2p + 1? (WS3)

This takes each ingredient WS2 needs (levels `θ₁ = θ₂ ≈ 0.571`, `θ₃ = 1/2`) in turn.

**1. The residue class: the decisive difference.**
- **At level 1/2 (what the project has):** Bombieri–Vinogradov bounds
  `Σ_{d ⩽ D} max_{(a,d)=1} |π(x; d, a) − π(x)/φ(d)|`. The maximum is over all classes, so
  the form of the class is irrelevant. `d ∣ 2p + 1` means `p ≡ −2̄ (mod d)`, and that is
  covered exactly as `p ≡ −2 (mod d)` is for `p + 2`. This is why the project's
  `linearSieve_proved` route works for `{2p + 1}`. Its remainder hypothesis
  (`LinearSieveHyp`, last clause) sums `|r_d|` in absolute value over `d ⩽ D`, which is
  this kind of statement.
- **Above level 1/2:** the one theorem located is Bombieri–Friedlander–Iwaniec, as stated
  in Lichtman, arXiv:2109.02851v2, Theorem 2.2 and eq. (1.3). It needs:
  - a **fixed** `a ∈ ℤ`, with the implied constant depending on `a`;
  - `(q, a) = 1`;
  - a **well-factorable** `λ`, so a signed weighted sum and not an absolute value;
  - level `Q ⩽ x^{4/7−ε}`.
- **For `p + 2`:** the class is `a = −2`, a fixed integer. The theorem applies directly
  (our reading of the statement).
- **For `2p + 1`:** the class is `a_d ≡ −2̄ (mod d)`, i.e. `a_d = (d − 1)/2` for odd `d`.
  It is not a fixed integer: it grows with `d`. The theorem as stated in Lichtman does not
  cover it. Equivalent forms:
  - `2p ≡ −1 (mod d)`, a fixed class for the sequence `{2p}`;
  - `p ≡ −1·2̄`, a class "`a/b`" with fixed `a = −1`, `b = 2`.
- **Verdict on the class (our analysis, not from a source): unclear, probably a re-proof.**
  The 2p + 1 case does not follow from the stated theorem by a change of variable, because
  the class mod `d` is not a fixed integer. It would need either a version of the theorem
  for classes `a·b̄` with fixed `a, b`, or a re-proof. *Opera de Cribro* Theorem 25.11
  asserts the conclusion for every `ap + b = cs` (GLSU p. 408, Brief 92). That suggests
  Friedlander–Iwaniec have such a form, but the book was not opened, and the suggestion is
  not a proof of any step.

**2. The lower and upper sieve themselves.** Above level 1/2 the remainder must be in
Iwaniec's well-factorable form: the linear sieve weights are well-factorable, and the
remainder is the signed sum against them. The opened statement is Matomäki–Shao Lemma A.1,
citing *Opera de Cribro* Theorems 12.19–12.20 and Iwaniec, Acta Arith. 37 (1980). The
project's linear sieve (`LinearSieveHyp`) asks for the absolute-value remainder, which
cannot exceed level 1/2 for general sequences. So a **new sieve theorem** is needed in Lean:
the linear sieve with well-factorable remainder. It is independent of `2p + 1`.

**3. The singular series and local factors.** For `{2p + 1 : p ⩽ x}`:
- `g(2) = 0`, since `2p + 1` is odd;
- `g(q) = 1/(q − 1)` for odd `q`;
- the same density as for `p + 2` away from 2.

The project already uses these at level 1/2. Raising the level changes only the remainder
input, not the densities or `V(z)` (our analysis). Nothing changes here.

**4. The switched sums.**
- **Level needed:** WS2 needs no raise here; `θ₃ = 1/2` suffices, with `M ⩾ 0.00096`
  (R4).
- **What exists:** the project's switched machinery (`SwitchedDistribution` and the
  others, at level 1/2, proved from Siegel–Walfisz) is unchanged.
- **The class here is fixed:** the switched sum sieves `(m − 1)/2` for `m = p₁p₂p₃`, so
  `d ∣ (m − 1)/2` means `m ≡ 1 (mod 2d)`, a fixed integer class (our analysis). So even a
  later raise of `θ₃` would not meet the class problem of item 1; it would meet the
  different problem of a level above 1/2 for the bilinear sequence of triples. That is not
  needed.
- **The margin is very small (0.00096)** at `θ₃ = 1/2`. A Lean proof would need a very
  tight constant comparison.

**5. What [17] and [3, Theorem 25.11] imply.**
- **What GLSU say (Brief 92):** GLSU (J. Number Theory 208 (2020), p. 408) state
  Theorem 6 as "Chen, Friedlander–Iwaniec" and cite "[9, Thm. 25.11]", their \[9\] being
  *Opera de Cribro*.
- **Its hypotheses:** `a, c ⩾ 1`, `b ≠ 0`, `a, b, c` pairwise coprime, `2 ∣ abc`, and `t`
  large in terms of `abc`.
- **Its conclusion:** at least `W(abc)/(31c)·Bt/(log t)²` primes `p ⩽ t` with
  `ap + b = cs`, `s` having at most two prime factors, each larger than `t^{3/11}`.
- **Its proof:** GLSU give none and state no distribution input.
- **What this implies:** the literature claims the result for `(2, 1, 1)`. Neither source
  opened here shows how. The claim is not treated as a proof of the class step (item 1) or
  of any other step.

### §51.4 Cost map and recommendation (WS4)

The sizes come from the existing files:
- the linear sieve proof `LinearSieve*.lean` is about 5,200 lines;
- `ChenMargin.lean` is 2,411;
- the Chen main, small, dyadic and positivity files together are about 1,900;
- the switched files (`SwitchedSieve`, `SwitchedMass`, `SwitchedDistribution`,
  `SwitchedBV`) are about 3,600.

The Bombieri–Vinogradov arc was Briefs 61–70 and the Siegel arc Briefs 84–90.

**Route A: `X^{1/8}` (or up to `X^{2/15}`) at level 1/2.**
- **Inputs:** no new analytic input. `linearSieve_proved`, `siegelWalfisz_proved` and the
  switched machinery at level 1/2 are all already proved.
- **Missing:**
  - a re-parametrisation of the pipeline from `z = x^{1/10}` to `z = x^{1/8}`: the pieces
    of `ChenSmallTerm`, the numerology `N < z·y³`, the switched densities and the
    exception bound;
  - a new margin proof at `α = 1/8`. Rigorously its margin is `⩾ 0.0121` in `w`-units, so
    the comparison is comfortable, though not trivial.
- **Size:** about `ChenMargin.lean` (2,400 lines) for the margin, plus a re-run of the
  pipeline files at the new parameters. Roughly two to four briefs.
- **Gain:** `0.103 → 0.125`. At `2/15 ≈ 0.133` the margin is `⩾ 0.0085`, at similar cost.
  At `3/20` it is only `⩾ 0.0004`, which would make the Lean comparison much harder.

**Route B: `X^{3/11}` by the level hypothesis.** The missing pieces:
1. **The linear sieve with Iwaniec's well-factorable remainder,** lower and upper bound.
   This is a new sieve theorem. The project's sieve uses the absolute-value remainder.
   Size: comparable to the existing linear sieve proof, about 5,000 lines, several briefs.
   In the literature it is a combinatorial argument with no new analysis.
2. **A Bombieri–Friedlander–Iwaniec type theorem at level `x^{4/7−ε}`** for well-factorable
   weights, in the class `−2̄ (mod d)`. Its proof in the literature uses the dispersion
   method and estimates for sums of Kloosterman sums. None of this is in the project, and
   as far as we know it is not in mathlib. Item 1 of §51.3 adds a class-form question.
   Size: **larger than the Bombieri–Vinogradov and Siegel arcs together**, likely much
   larger. Not estimated more precisely: the sources were not opened.
3. **A new margin proof at `α = 3/11`** with levels `(0.571, 0.571, 0.499)`. The margin is
   only `⩾ 0.00096`, rigorous by interval computation. With `θ₃` also raised it is
   `⩾ 0.0062`, but that needs a level above 1/2 for the switched sums too. Size: about
   `ChenMargin.lean`, with a much tighter comparison.
4. **A re-parametrisation of the pipeline** at `z = x^{3/11}`, `y ≈ z`. Several briefs.

**Intermediate exponents with a single new input.** In evidence (§51.2):
- raising only `θ₃` to 4/7 gives `α ≈ 0.170`;
- raising only `θ₂` to 4/7 gives `α ≈ 0.192`;
- raising `θ₁` needs `θ₂` too, since `α + β ⩽ θ₂`.

Raising `θ₂` meets the same class problem and the same Bombieri–Friedlander–Iwaniec input
as Route B, so it is no cheaper. Raising `θ₃` alone needs a level above 1/2 for the
bilinear sequence of triples, in the fixed class `1 (mod 2d)`. No opened source gives one,
so its cost is unknown.

**Ranked recommendation (gain against cost):**
1. **Route A at `X^{1/8}` (or `X^{2/15}`).** Modest gain (`0.103 → 0.125`) at moderate
   cost, with no new analytic input. A clean target with a comfortable rigorous margin.
2. **Obtain and read *Opera de Cribro* §25.6 and Theorem 25.11** before any Route B work.
   They would settle the mechanism and the class form for `ap + b`. The cost is access to
   the book, no Lean.
3. **Route B (`X^{3/11}`).** Large gain at very large cost. It is dominated by a
   Bombieri–Friedlander–Iwaniec type theorem, with an open question about its class form
   for `2p + 1`. Not advisable until item 2 is done.

The decision is Alby's.

## §52 Brief 97: factor size `X^{1/8}`, part one

**Conclusion.**
- **The reduction (WS1) is proved.** `chenMarginGen_tenth` shows that the general margin
  at `α = 1/10`, `β = 1/3 − ε` is Brief 73's `chenMargin ε`.
- **The comparison at `α = 1/8` (WS2) is proved.** `chenMargin8_ge` gives
  `1/200 ⩽ chenMarginGen (1/8) (3/10) (1/1000)`, so `c₈ = 1/200`, against an interval value
  of `≈ 0.0115`.
- **Size:** 644 lines, plus 133 for the general file, against `ChenMargin.lean`'s 2,411.
- **The plan** needs three more briefs (about 4,600 lines). The one numerical risk is the
  switched density grids (§52.3).
- **No count at `X^{1/8}` is proved.** A margin is not the endpoint.

### §52.0 The parameter audit (WS0)

**The scan.** `tools/chen_exponent/param_scan.py` is a heuristic text scan, not a proof.
For each file on the chain from `chenCount_lower` back to its definitions, it counts the
declarations whose text names a parameter of the frozen chain:
- `α` (`z = x^{1/10}`: `zN`, `zChen`, `1/10`);
- `β` (`y = x^{997/3000}`: `yN`, `997/3000`);
- `ε` (`499/100`, `2994/1000`, `1/1000`, `499/1000`);
- derived constants (`J = 697`, the η budget `1/400`, `1/1200`);
- the switched sifting level (`ySw = x^{1/6}`, `3/5`).

Then each hit is classified by hand.

| file | declarations | naming a parameter | classification of the hits |
|---|---|---|---|
| `ChenWeight`, `ChenDecomposition`, `ChenExceptionBound`, `ChenDistribution`, `LinearSieve*` | 11, 17, 10, 57, 156 | 0 | **parametric**: stated for general `z, y, N` (the weight and `chenWeight2_pos_isAlmostPrime`), or for general `X, y, u` (`LinearSieveHyp`/`LinearSieveConcl`, `linearSieve_proved`). Reused unchanged |
| `SwitchedDistribution` | 20 | 10 | hard-coded definitions `zN`, `yN` and their `ceil` lemmas. `NS = 4x + 3` and `switchedLevel = x^{499/1000}` do not depend on `α, β`. **Mechanical** |
| `ChenMainTerms` | 26 | 10 | `zChen`, `P1`, `S1` and the sieve call at `u = 4.99`. **Mechanical** (`u = 3.992` lies in the lower-sieve range `[2, 6]`) |
| `ChenSmallTerm` | 37 | 27 | the mesh `tJ` on `[1/10, 997/3000]`, the piecewise upper sieve on the `S₂` pieces, the integral comparison. **Mechanical**: the continuity and mesh argument is an ε–δ argument; the pieces use `u = (θ − t)/α ∈ [1.592, 2.992] ⊆ [1, 5]` |
| `SwitchedMass` | 94 | 4 by the scan; by hand also the grids `grid0a = (20 + i)/200`, `grid0b = (66 + k)/200`, `grid1a`, the boxes and about 70 column-table lemmas | the density bounds `D₀ = 23/40 ⩾ δ₁`, `D₁ = 7/5000 ⩾ δ₂` by explicit grids at resolution `1/200` in the exponent. **New numerical inequalities**: new grids for `(1/8, 3/10)`. Both are multiples of `1/200`, so the grid machinery (`switchedW_le_grid`, `cover0`, `cover1`) applies with new tables. The `T₂` cover becomes wider (`p₁ ∈ [x^{60/200}, x^{67/200})`, 7 columns instead of 1) |
| `SwitchedSieve` | 41 | 17 | `ySw = x^{1/6}` (independent of `α`), the switched sieve at `u = 2.994` (unchanged), and the ratio `V(x^{1/6})/V(x^{1/10}) → 3/5` (`V1_ratio_tendsto_chen`). **Mechanical**: the ratio becomes `→ 6α = 3/4` |
| `SwitchedBV` | 63 | 21 | the window convolution of Brief 76: pairs `(p₁, p₂)` from `zN, yN`, `β(n) = 1` for primes `n ⩾ zN`, and `rpow_two_fifths_le_zN_mul_yN` (`α + β ⩾ 2/5`). Also `zN_facts`, through `x^{1/50}`, which needs only `z ⩾ x^{1/10}`. **Mechanical** |
| `ChenPositiveCount` | 29 | 7 | the `ε = 1/1000` constants of the main term. **Mechanical** |
| `ChenDyadic` | 19 | 18 | `chenMarginD_ge`, the η budget, `dyadic_positive`, `NS_lt_zN_mul_yN_cube`. **New numerical inequality**: the margin with the new grid densities `D₀⁸, D₁⁸`, in place of `chenMarginD_ge`. The rest is mechanical |
| `ChenCount` | 24 | 10 | the count and its constant `K`. **Mechanical** |
| `ChenMargin` | 334 | 198 | the numerical enclosures at `α = 1/10`. **Not re-proved**: this brief's `ChenMarginGeneral` and `ChenMargin8` replace it at the new parameters |

**Totals:**
- 938 declarations on the chain;
- 322 name a parameter by the scan, plus about 70 grid-table lemmas found by hand in
  `SwitchedMass`;
- the remaining 616 are parametric or do not depend on `(α, β, ε)`.

**No real change in the argument is needed anywhere.** The hard-coded declarations are
mechanical generalisations, except two new numerical inequalities: the switched density
grids and the margin with those grid densities.

**The constraints on `(α, β)`**, read from the Lean statements, at `(1/8, 3/10)`:
| constraint | Lean source | value at `(1/8, 3/10)` |
|---|---|---|
| `z·y³ > N` eventually: `201/200 ⩽ α + 3β` | `four_mul_add_three_lt_of` (SwitchedMass), used by `NS_lt_zN_mul_yN_cube` | `41/40 = 1.025 ⩾ 1.005` ✓ |
| switched pairs: `α + β ⩾ 2/5` | `rpow_two_fifths_le_zN_mul_yN` (SwitchedBV) | `17/40 = 0.425` ✓ |
| `β ⩽ 1/3` and the `T₂` range `x^β ⩽ p₁ ⩽ x^{1/3}` | `switchedTriples`, `cover1` | ✓ |
| `S₁`: lower sieve with `2 ⩽ u ⩽ 6`, `u = θ/α` | `LinearSieveConcl` | `u = 3.992` ✓ |
| `S₂` pieces: upper sieve with `1 ⩽ u ⩽ 5`, `u = (θ − t)/α`, `t ∈ [α, β]` | `LinearSieveConcl` | `u ∈ [1.592, 2.992]` ✓ (`u ⩾ 1` at `t = β` means `β ⩽ θ − α = 0.374`) |
| switched sieve: `u = 6θ = 2.994`, sifting level `x^{1/6}` | `SwitchedSieve` | unchanged ✓ |
| exceptions `q² ∣ 2p + 1`, `q ∈ [z, y)`: at most `(4x + 3)/(z − 1)` | `card_dyadicExc_le` | `≪ x^{7/8}`, negligible against `x/(log x)²` ✓ |
| `z ⩾ x^{1/10}` for `zN_facts` | `SwitchedBV` | ✓ |

**Conclusion: the new files.**
1. `ChenParams8` (or parametric versions): `zN8 = ⌈x^{1/8}⌉`, `yN8 = ⌈x^{3/10}⌉` and their
   lemmas. About 100 lines.
2. `ChenMainTerms8`: `S₁` at `u = 3.992`. About 350 lines.
3. `ChenSmallTerm8`: `S₂` on the mesh over `[1/8, 3/10]`. About 650 lines.
4. `SwitchedMass8`: new density grids, `D₀⁸ ⩾ δ₁(1/8, 3/10)` and `D₁⁸ ⩾ δ₂(3/10)`. About
   1,200 lines; the main numerical risk (§52.3).
5. `SwitchedDistribution8`, `SwitchedBV8` and `SwitchedSieve8`: the switched sums at the
   new ranges, and the ratio `→ 3/4`. About 1,500 lines, mostly mechanical copies.
6. `ChenDyadic8`: the margin with `D⁸` and the positivity. About 450 lines.
7. `ChenCount8`: `chenCount8_lower`. About 360 lines.

That is roughly 4,600 lines, over two or three briefs (§52.3).

### §52.1 The general margin (WS1)

`ChenMarginGeneral.lean` defines, with `θ = 1/2 − ε`,
`chenMarginGen α β ε = f₀(θ/α) − ½∫_α^β F₀((θ − t)/α) dt/t − 6α·F₀(6θ)·(½δ₁(α, β) + δ₂(β))`.
Its densities `chenDelta1Gen α β` and `chenDelta2Gen β` are the double integrals of
`chenDelta1`/`chenDelta2` with `1/10` replaced by `α` and `1/3 − ε` by `β`.

**Where the pieces come from:**
- **the `S₁` term:** the lower sieve at level `x^θ` and sifting level `x^α`, so
  `s = θ/α`;
- **the `S₂` term:** the upper sieve on the pieces `A_p`, `p ∈ [x^α, x^β)`, at level
  `x^θ/p`;
- **the switched term:** the upper sieve at sifting level `x^{1/6}` (`ySw`) and
  `s = 6θ`, renormalised by `V(x^{1/6})/V(x^α) → 6α`. At `α = 1/10` this is the `3/5` of
  `V1_ratio_tendsto_chen`.

**The reduction is proved.**
- `chenMarginGen_tenth : chenMarginGen (1/10) (1/3 − ε) ε = chenMargin ε`, for every
  `ε`. The proof is definitional, plus three `ring` rewrites of the arguments.
- `chenMarginGen_chain` gives the frozen chain's parameters, `(1/10, 997/3000, 1/1000)`.
- `chenMarginGen_tenth_ge` re-reads `chenMargin_ge` through it.

**Agreement with `margin_levels.py`.**
- `switched_coeff_eq` proves `6α·F₀(6θ) = α/θ` for `0 < θ ⩽ 1/2`, which is the script's
  `(α/θ₃)` at equal levels. Its `S₁` and `S₂` are the same expressions, and its `δ₁, δ₂`
  are the single-integral forms `chenDelta1Gen_eq`, `chenDelta2Gen_eq`.
- In evidence, `margin_levels.M_ev` at three levels `0.499` gives `0.0166129` at
  `(1/10, 997/3000)`, which is `chenMargin(1/1000)`, and `0.0114794` at `(1/8, 3/10)`. An
  independent evaluation of the Lean formula gives the same values to 30 digits. So the
  script's interval values are evidence for the Lean definition, though not a proof
  about it.

### §52.2 The comparison at `α = 1/8` (WS2)

**The parameters.**
- `β₈ = 3/10` and `ε₈ = 1/1000`, so the level is `x^{499/1000}`, as in the frozen chain.
- `β₈` is a multiple of `1/200`, which suits the density grids (§52.0). It gives
  `α + 3β = 41/40`, with slack `0.02` over the numerology's `201/200`.
- The best `β` (`≈ 7/24`) would give a larger margin (`0.0125` against `0.0115`), but
  only `0.004` of slack and an awkward grid.
- Interval value of the margin at `(1/8, 3/10, 1/1000)`: `≈ 0.011479` (`margin_levels.py`
  evidence; Brief 96's rigorous bounds were at other `β`).

**The theorem.** `chenMargin8_ge : 1/200 ⩽ chenMarginGen (1/8) (3/10) (1/1000)`. It is
proved; `c₈ = 1/200`. The branches:
- **main term:** `s = 3.992` lies on the branch `[2, 4]` of `f₀`, where
  `f₀(s) = log(s − 1)/s`, so `f₀(3.992) ⩾ 2·0.54797103/3.992`;
- **`S₂`:** `s = 8(0.499 − t) ∈ [1.592, 2.992]` for `t ∈ [1/8, 3/10]`, on the branch
  `F₀(s) = 1/s`. So the integral has the closed form `log(4488/995)/3.992`
  (`chen8G_integral_eq`), with `log(4488/995) ⩽ 1.50641972`;
- **switched term:** `F₀(2.994) = 1/2.994`, with coefficient `3/4`;
- **`δ₁(1/8, 3/10) ⩽ 0.558562685`:** 40 steps of width `7/1600` (value `0.54848`);
- **`δ₂(3/10) ⩽ 0.024951008`:** 10 steps of width `1/300` (value `0.022666`).

The bound obtained is `0.00964`, over `1/200`. None of `ChenMargin.lean`'s `I`-tables
were needed: at `α = 1/8` no argument of `F₀` exceeds 3.

**Size:** `ChenMargin8.lean` is 644 lines and `ChenMarginGeneral.lean` 133, against
`ChenMargin.lean`'s 2,411. `ChenMargin8.lean` compiled at the first attempt;
`ChenMarginGeneral.lean` needed one no-op tactic removed.

### §52.3 The plan (WS3)

**Brief 98: the sieve side at `(1/8, 3/10)`.**
- **New files:**
  - `ChenParams8` (`zN8`, `yN8`, `zChen8`);
  - `ChenMainTerms8` (`S₁` at `u = 3.992`, from `linearSieve_proved`);
  - `ChenSmallTerm8` (the mesh on `[1/8, 3/10]`, the pieces at `u = (θ − t)/α`, and the
    comparison with `∫ chen8G`).
- **Reused unchanged:** `LinearSieve*`, `ChenWeight`, `ChenDecomposition` and the
  Mertens/`V` machinery.
- **Decision point:** none expected; the sieve ranges hold with room.
- **Size:** about 1,100 lines.

**Brief 99: the switched side.**
- **New files:**
  - `SwitchedDistribution8` and `SwitchedBV8` (the window convolution at `zN8, yN8`;
    `α + β = 17/40 ⩾ 2/5`);
  - `SwitchedSieve8` (the ratio `V(x^{1/6})/V(x^{1/8}) → 3/4`; the switched sieve at
    `u = 2.994`, unchanged);
  - `SwitchedMass8` (the grids).
- **Decision point: the grid densities.**
  - The margin with grid densities stays positive only while
    `½D₀⁸ + D₁⁸ < 0.3427`; for the η budget unchanged (margin `⩾ 1/200`), it must be at
    most `0.3227`.
  - The exact values give `0.2969`.
  - At `α = 1/10` the resolution-`1/200` grids overshot `δ₁` by about 15%
    (`23/40` against `0.4988`).
  - The same overshoot at `α = 1/8` would give about `0.343`, which is **not enough**.
  - **Fallbacks:** a finer grid (`1/400`, or non-uniform near `p₁ = x^{1/8}` where the
    integrand is largest); a smaller η budget, which keeps positivity at a smaller
    constant; or `α` slightly below `1/8` (for example `3/25`), at a smaller gain.
  - This is the one place where an inequality might fail.
- **Size:** about 2,700 lines.

**Brief 100: the assembly.**
- **New files:**
  - `ChenDyadic8`: the margin with `D⁸` (as `chenMarginD_ge`, now from `chenMargin8_ge`'s
    pieces), `dyadic_positive8`, and `NS < zN8·yN8³` (`41/40 ⩾ 201/200`);
  - `ChenCount8`: `chenCount8_lower`, the count of primes `p ⩽ X` with `2p + 1 = P₂` and
    every prime factor `> X^{1/8}`.
  - The exceptions are `≪ x^{7/8}`.
- **Decision point:** none beyond Brief 99's.
- **Size:** about 800 lines.

**The constant, as evidence.**
- Theorem 41's `K = 2e^γc₀/1600` comes from a margin of `1/100` in doubled units, the η
  budget, and `V(z) ⩾ vConst/log x`. That last bound does not depend on `z`.
- If Brief 99 keeps the doubled margin `⩾ 1/100`, the same budget gives `K₈ = K`, so the
  exponent rises from `103/1000` to `1/8` with no loss in the constant (evidence).
- With a smaller grid margin, `K₈` scales down in proportion.

**Parametric versions or copies.** The frozen files cannot be edited, so every
hard-coded declaration needs a new version. Stating them for general `(α, β)` under the
§52.0 constraints, rather than copying them with `1/8` built in, would cost perhaps 20%
more. It would make a later exponent (for example `2/15`, notes §51.4) a matter of new
numerics only. We recommend parametric versions for briefs 98–99.

## §53 Brief 98: factor size `X^{1/8}`, part two (the sieve side)

**Conclusion.** The sieve side of Chen's chain is machine-checked for general exponents
`(α, β)` and instantiated at `(1/8, 3/10)`.
- **What is proved:**
  - the lower bound for `S₁` at sifting level `x^α` (`chenMainGen_lower`);
  - the upper bound for `S₂` on `[x^α, x^β)` (`chenSmallGen_upper`);
  - their combination for `2S₁ − S₂` (`chenMainSmallGen_combined`).
- **Conditions:** each conditional form assumes `linearSieve_obligation` and
  `siegelWalfisz_obligation`, as the frozen `1/10` statements do. Each has a `_proved`
  form with no premises.
- **Consistency:** at `(1/10, 997/3000)` the general theorems give back the frozen
  statements (`chenMainGen_tenth`, `chenSmallGen_tenth`, `chenMainSmallGen_tenth`).
- **The bracket at `(1/8, 3/10)`:** it exceeds the switched part by at least `1/100`
  (`bracket8_ge`, from Brief 97's `chenMargin8_ge`).
- **What is not proved:** this is **not** a count at `X^{1/8}`. The switched sums (Brief 99)
  and the assembly (Brief 100) remain.
- **The optional evidence (WS5):**
  - With `SwitchedMass`'s grid scheme unchanged at resolution `1/200`, the margin at
    `(1/8, 3/10)` is slightly **negative** (`−4.4·10⁻⁵`).
  - The excess sits mostly in the `T₂` grid, whose shared rows count `p₂ < p₁`.
  - Resolution `1/400` with rows that start at each column's own `aᵢ` gives `0.00645`,
    which keeps the `1/200` budget (§53.5).

No frozen file and no existing theorem is edited. Nothing here concerns `2p + 1` prime.

### §53.1 The parameters (WS1, `ChenParamsGen.lean`)

- **Definitions:**
  - `zGen α x = ⌈x^α⌉₊` and `yGen β x = ⌈x^β⌉₊`;
  - `zChenGen α x = x^α` and `P1Gen α x = oddPrimesBelow (zChenGen α x)`.
- **Ceiling lemmas:** `le_zGen_iff`, `lt_yGen_iff`, `le_yGen_iff`.
- **Anchors, all by `rfl`:** `zGen (1/10) = zN`, `yGen (997/3000) = yN`,
  `zChenGen (1/10) = zChen`, `P1Gen (1/10) = P1`.
- **The admissible region:** `ChenAdmissible α β θ` records the §52.0 constraints:
  - `0 < α ⩽ β ⩽ 1/3`;
  - `201/200 ⩽ α + 3β`;
  - `2/5 ⩽ α + β`;
  - `β ⩽ θ − α`.

  `admissible_eight` and `admissible_tenth` are the instances at `θ = 499/1000`. The sieve
  side uses only the last constraint; the other three are for the switched side.

### §53.2 The main term (WS2, `ChenMainTermsGen.lean`)

- **`S1Gen α x`** counts the primes `p ∈ (x, 2x]` with no odd prime factor of `2p + 1`
  below `x^α`. It reuses the frozen instance data (`seqA`, `gInst`, `msLogWeightSum`, the
  remainders) unchanged. `S1Gen (1/10) = S1` holds by `rfl`.
- **`chenMainGen_lower`:** for `α > 0` with `2 ⩽ θ/α ⩽ 6` (`θ = 499/1000`) and every
  `η > 0`, eventually `X₁·V₁(x^α)·(2e^γ f₀(θ/α) − η) ⩽ S1Gen α x`.
  - The proof is Brief 74's.
  - `zChen_rpow_main` is generalised to `zChenGen_rpow_level`: `(x^α)^{θ/α} = x^θ`.
- **Instances:**
  - `chenMain8_lower` at `θ/α = 499/125 = 3.992`;
  - `chenMain8_lower_proved` and `chenMainGen_lower_proved`, with no premises.
- **Consistency:** `chenMainGen_tenth` derives the frozen `chenMain_lower` statement.

### §53.3 The small-prime term and the combination (WS3–WS4, `ChenSmallTermGen.lean`)

- **`S2Gen α β x`** is `Σ_{x^α ⩽ q < x^β}` of the `S1Gen α` count with `q | 2p + 1`.
  `S2Gen (1/10) (997/3000) = S2` holds by `rfl`.
- **The mesh:**
  - `tJG α β J i = α + i(β − α)/J`, the pieces `RpG`, and the levels
    `uJG = (θ − t_{i+1})/α`;
  - `uJG_mem`: `1 ⩽ u ⩽ 5`.
- **The Riemann sum:** `riemannG_piece` and `riemannG_upper` generalise `riemann_piece`
  and `riemann_upper`, with `Fu` replaced by `FuG α t = F₀((θ − t)/α)`.
- **`chenSmallGen_upper`:** for `0 < α < β`, `α + β ⩽ θ` and `θ ⩽ 6α`, eventually
  `S2Gen ⩽ X₁·V₁(x^α)·(2e^γ ∫_α^β F₀((θ − t)/α)/t dt + η)`.
  - Instances: `chenSmall8_upper` and its `_proved` form.
  - Consistency: `chenSmallGen_tenth`.
- **`chenMainSmallGen_combined`:** under the same hypotheses,
  `X₁·V₁(x^α)·2e^γ·(2f₀(θ/α) − ∫ − η) ⩽ 2S1Gen − S2Gen`.
  - Instances: `chenMainSmall8_combined` and its `_proved` form.
  - Consistency: `chenMainSmallGen_tenth`.
- **The link to the margin:** `two_chenMarginGen_eq` generalises `two_chenMargin_eq`:
  `2·chenMarginGen α β (1/1000)` is the bracket minus twice the switched part
  `6α·F₀(6θ)·(δ₁/2 + δ₂)`. `bracket8_ge` applies it at `(1/8, 3/10)`.

### §53.4 Differences from the brief

- **Hypotheses.** The general theorems take `0 < α < β`, `α + β ⩽ θ` and `θ ⩽ 6α`
  directly, rather than `ChenAdmissible`.
  - `α + β ⩽ θ` is `ChenAdmissible.pieces`.
  - `θ ⩽ 6α` keeps every piece in the upper sieve's range `u ⩽ 5`. It holds at `1/8`
    (`6α = 3/4`) and at `1/10` (`6α = 3/5`).
  - `2 ⩽ θ/α` follows from `α < β` and `α + β ⩽ θ`.
- **`θ` is fixed** at `499/1000`, the level of the frozen remainder sums. A general `θ`
  would need a general remainder exponent and was not asked for.
- **The integrand** at `(1/8, 3/10)` is kept in the form `F₀((θ − t)/α)/t`, not rewritten
  as `F₀(3.992 − 8t)/t`. At `1/10` it is rewritten (`integrand_tenth`) to match the frozen
  statements.
- **Cost.** The general version was built directly; it costs no more than a copy would.
  - Size: 1,020 lines against the estimate of about 1,100:
    - `ChenParamsGen` 101 lines;
    - `ChenMainTermsGen` 142;
    - `ChenSmallTermGen` 777.
  - The fallback (a direct `(1/8, 3/10)` instance) was not needed.

### §53.5 The switched density grids (WS5, evidence only)

`tools/chen_exponent/grid8_evidence.py` computes the grid sums exactly as rationals, by
`SwitchedMass`'s scheme:
- `gridSum` over boxes `[x^{aᵢ}, x^{aᵢ₊₁}) × [x^{bₖ}, x^{bₖ₊₁})`;
- each column's row count set by the cover condition `a + 2b ⩾ 201/200` of
  `four_mul_add_three_lt_of`;
- every box with `aᵢ₊₁ + bₖ₊₁ ⩽ 7/10`.

The densities and the margin are mpmath quadrature (floating point). As a check, at
`(1/10, 997/3000)` and resolution `1/200` the script reproduces the frozen sums `0.574705…`
and `0.001391…`.

Margins below are in `chenMarginGen` units, the units of `chenMargin8_ge ⩾ 1/200`. Exact
values at `(1/8, 3/10)`: `δ₁ = 0.548480`, `δ₂ = 0.022666`, margin `0.011479`.
- Positivity with grids needs `½D₀ + D₁ < 0.34273`.
- The `1/200` budget needs `½D₀ + D₁ < 0.32277`.

| Resolution | `T₂` rows | `D₀` | `D₁` | `½D₀ + D₁` | Margin with grids |
|---|---|---|---|---|---|
| `1/200` | shared (as frozen) | 0.594765 | 0.045524 | 0.3429 | −0.0000437 |
| `1/400` | shared | 0.578442 | 0.043478 | 0.3327 | 0.00251 |
| `1/800` | shared | 0.570336 | 0.042560 | 0.3277 | 0.00376 |
| `1/200` | from `aᵢ` | 0.594765 | 0.030802 | 0.3282 | 0.00364 |
| `1/400` | from `aᵢ` | 0.578442 | 0.027763 | 0.3170 | 0.00645 |
| `1/800` | from `aᵢ` | 0.570336 | 0.026361 | 0.3115 | 0.00782 |

Reading:
- **The `T₁` grid** overshoots `δ₁` by 8.4% at `1/200`, against 15.2% at `1/10`.
- **The `T₂` grid** is the larger problem.
  - At `1/8` the `T₂` range `[x^{3/10}, x^{67/200})` has seven columns, against one at
    `1/10`.
  - The frozen grid's rows are shared by all columns and start at `β`, so they count
    pairs with `p₂ < p₁`. `D₁` is twice `δ₂`.
- **Rows from `aᵢ`.** Starting each column's rows at its own `aᵢ` (valid, since
  `p₂ ⩾ p₁ ⩾ x^{aᵢ}`) removes most of the excess.
  - This is not `gridSum`'s shape. It needs a version of `switchedW_le_grid` with a row
    start per column, a small change to a proof that sums over boxes anyway.
- **Recommendation for Brief 99:** resolution `1/400` with rows from `aᵢ` keeps the `1/200`
  budget, and with it the expected constant.
  - Fallback: `1/400` with shared rows keeps positivity, at a constant about half as
    large.
  - Resolution `1/200` with shared rows, the frozen scheme unchanged, does **not** work at
    `(1/8, 3/10)`.

This is evidence, not proof; Brief 99 must certify whichever grid it uses in Lean.

## §54 Brief 99: factor size `X^{1/8}`, part three (the switched side)

**Conclusion.** The switched side of Chen's chain is machine-checked for general exponents
and instantiated at `(1/8, 3/10)`, with the density grids certified in Lean.
- **The grid branch:** the primary one. Resolution `1/400`, the `T₁` grid with shared rows
  (70 columns), the `T₂` grid with rows starting at each column's own `aᵢ` (14 columns).
  No fallback was needed.
- **The grid margin (proved):** `chenMarginD8_ge`, unconditional. The bracket of
  `chenMainSmall8_combined` exceeds `2·6·(1/8)·F₀(2.994)·(½D₀⁸ + D₁⁸)` by at least `1/100`
  (doubled units; `1/200` in the units of `chenMarginGen`), with
  `D₀⁸ = 578443/1000000 ⩾ 0.5784423…` and `D₁⁸ = 27763/1000000 ⩾ 0.0277629…`. The interval
  value of the excess is `≈ 0.0129`, against `0.01` needed.
- **The switched side at `(1/8, 3/10)`:**
  - the switched distribution from Siegel–Walfisz (`switchedDistribution8_of_siegelWalfisz`,
    with `_proved`);
  - the masses `W_j ⩽ (D_j⁸ + η)·2x/log x` (`switchedMass8_le`, with `_proved`);
  - the switched sums `½T₀ + T₁ ⩽ X₁V₁(x^{1/8})·2e^γ·(6·(1/8)·F₀(2.994)·(½D₀⁸ + D₁⁸) + η)`
    (`switchedSum8_upper`, conditional on the linear sieve and Siegel–Walfisz, with
    `_proved`), in the units of `chenMainSmall8_combined`.
- **What Brief 100 needs:** `ChenDyadic8`, the dyadic weighted sum at `(1/8, 3/10)` with
  `2S₁ − S₂ − T₀ − 2T₁ ⩽` the weighted sum (Brief 93's `dyadicWeighted_ge` with the general
  triples), the exceptional set at the new parameters, and `chenCount8_lower`. Expected
  constant: `K₈ = 2e^γ·c₀/1600`, as in Theorem 41 (`c₀ = vConst`). Two facts support this:
  `chenMarginD8_ge` gives the same `1/100` doubled-units budget the frozen chain uses, and
  `V1_zChen_ge`'s proof uses only `x^α ⩽ x`, so `V₁(x^{1/8}) ⩾ c₀/log x` holds as well.
  Brief 100 must prove it.
- **What is not proved:** this is **not** a count at `X^{1/8}`.

No frozen file and no existing theorem is edited. Nothing here concerns `2p + 1` prime.

### §54.1 The switched sequence (WS1, `SwitchedDistributionGen.lean`)

- `switchedTriplesGen α β j x m`: Brief 75's triples at `z = ⌈x^α⌉`, `y = ⌈x^β⌉`, and with
  them `switchedAGen`, `switchedWGen`, `switchedWCoprimeGen`, `switchedClassGen`,
  `switchedRemSumGen`. The frozen ones are the case `(1/10, 997/3000)`, by `rfl`.
- `switchedDistributionGen_obligation α β`, a named `Prop` with
  `switchedDistributionGen_frozen_iff` to the frozen `switchedDistribution_obligation`.
  It is proved for `1/10 ⩽ α ⩽ β`, `2/5 ⩽ α + β` in WS3.

### §54.2 The density grids (WS2, `SwitchedMassGen.lean`, `SwitchedGrid8.lean`)

- **The per-column grid theorem** `switchedWGen_le_gridCol`: Brief 75's
  `switchedW_le_grid` with rows `b i k` for column `i`, conditional on
  `siegelWalfisz_obligation` through the frozen `fiber_le_box`. The frozen statement is
  rederived as the case `b i = b` (`switchedW_le_grid_of_gridCol`), as a check.
- **The tables at resolution `1/400`:**

  | Grid | Columns | Rows of column `i` | Sum | Bound |
  |---|---|---|---|---|
  | `T₁` | `(50 + i)/400`, `i < 70` | `(120 + k)/400`, `k < (113 − i)/2` | `0.5784424` | `578443/1000000` |
  | `T₂` | `(120 + i)/400`, `i < 14` | `(120 + i + k)/400`, `k < (43 − 3i)/2` | `0.0277629` | `27763/1000000` |

  Row counts come from the cover condition `a + 2b ⩾ 201/200`
  (`four_mul_add_three_lt_of`). Every box has `aᵢ₊₁ + b ⩽ 7/10`. Each column sum is one
  `norm_num` lemma; the rational bounds were computed exactly beforehand. The whole file
  checks in under a minute.
- **The covers** `cover8_zero` and `cover8_one`. The `T₂` cover uses `p₂ ⩾ p₁ ⩾ x^{aᵢ}` for
  the first row of each column.
- **`chenMarginD8_ge`:** the margin with `D₀⁸`, `D₁⁸`, by the same rational bounds as
  `chenMargin8_ge` (`sieveSmallF0_eight_ge`, `chen8G_integral_eq`, `log_S2_le`).

### §54.3 The switched distribution (WS3, `SwitchedBVGen.lean`)

- Brief 76's proof with the exponents as parameters. Parameter-free lemmas of
  `SwitchedBV.lean` are used unchanged. The 29 declarations that mention `z`, `y` or the
  switched weights are restated with suffix `Gen`.
- **Hypotheses:**
  - `α ⩽ β`, for `z ⩽ y`;
  - `2/5 ⩽ α + β`, for the support `k ⩾ x^{2/5}` of `α_j`;
  - `1/10 ⩽ α`, for `z ⩾ 3` and `log(z − 1) ⩾ (log x)/25` (the proof of `zN_facts` with
    `x^{1/10} ⩽ x^α`).
- **Instance** at `(1/8, 3/10)`, with `_proved` forms. The frozen
  `switchedDistribution_of_siegelWalfisz` is rederived at `(1/10, 997/3000)`
  (`switchedDistribution_of_siegelWalfisz_viaGen`), as a check.

### §54.4 The switched upper sieve (WS4, `SwitchedSieveGen.lean`)

- Brief 75's switched sieve on the general triples. The sifting level `x^{1/6}`,
  `u = 2.994` and the level `x^{0.499}` are unchanged.
- **The correction** `W^{(d)} → W` keeps `x^{29/30} log x`: every prime factor of a counted
  value is `⩾ x^α ⩾ x^{1/10}`.
- **Sizes:**
  - `W_j ⩽ 18x` always (`switchedWGen_le_eighteen`, from `a_j ⩽ 9`);
  - the lower bound `c·x/log x ⩽ W_j` is a hypothesis of the general theorems, proved at
    `(1/8, 3/10)` by Brief 75's two boxes (`switchedW8_ge`), which lie in both regions.
- **The ratio** `V1_ratio_tendsto_gen`: `V₁(x^{1/6})/V₁(x^α) → 6α` for `0 < α ⩽ 1/6`, and
  `V1_ratio_tendsto_eight` (`3/4`).
- **The normalisation** `switched_upper_normalisedGen`: a density bound `D` for `W_j` as
  hypothesis, `6α` in place of `3/5`.
- **Instance:** `switched_upper8` per `j`, and `switchedSum8_upper` for `½T₀ + T₁`, each
  with `_proved`.

### §54.5 Differences from the brief

- `β ⩽ 1/3` is not a hypothesis of `switchedDistributionGen_of_siegelWalfisz`: the proof does
  not use it.
- The general switched-sieve theorems take the lower bound for `W_j` and the density bound
  as hypotheses rather than proving them for all `(α, β)`. Both are proved at
  `(1/8, 3/10)`, where the endpoints have only the linear sieve and Siegel–Walfisz as
  premises.
- The consistency check at `1/10` was optional and is not done for WS4. WS2 and WS3 have
  their frozen statements rederived.
- **Line counts:**

  | File | Lines |
  |---|---|
  | `SwitchedDistributionGen.lean` | 108 |
  | `SwitchedMassGen.lean` | 251 |
  | `SwitchedGrid8.lean` | 593 |
  | `SwitchedBVGen.lean` | 757 |
  | `SwitchedSieveGen.lean` | 920 |
  | **Total** | **2,629** |

  The estimate was about 2,700.

## §55 Brief 100: factor size `X^{1/8}`, part four (the assembly and the count)

**Conclusion.** Chen's chain at `(α, β) = (1/8, 3/10)` is assembled into a count, with no
premises:

> `chenCount8_lower`: for all large `X`, at least `vConst·2e^γ/1600 · X/(log X)²` primes
> `p ∈ (X, 2X]` have `2p + 1` with at most two prime factors counted with multiplicity,
> and every prime factor `r` of `2p + 1` satisfies `X^{1/8} ⩽ r`.

- **The statement.** The counted set is written out as a filter of `Finset.Ioc X (2X)`
  (`p.Prime ∧ IsAlmostPrime 2 (2p + 1) ∧ ∀ r, r.Prime → r ∣ 2p + 1 → X^{1/8} ⩽ r`).
  `chenCount8_lower_omega` unfolds `IsAlmostPrime 2` to
  `2p + 1 ≠ 0 ∧ (2p + 1).primeFactorsList.length ⩽ 2`. The named count `chenCount8` is
  tied to the filter by `chenCount8_eq` (`rfl`).
- **The constant.** `K₈ = vConst·2e^γ/1600 ≈ 3.6·10⁻⁸`, `vConst = exp(−(6/log 2 + 2 −
  log log 2))`. **`K₈ = K`**, the constant of Theorem 41 (`chenCount_lower`); the ratio is
  exactly `1`. Three reasons, each proved: the margin keeps the frozen `1/100` budget in
  doubled units (`chenMarginD8_ge`); the η budget leaves `E/200`, as in the frozen chain;
  and `V₁(x^{1/8}) ⩾ vConst/log x` (`V1_zChenGen_ge`), as at `x^{1/10}`. The threshold `X₀`
  is ineffective (Siegel–Walfisz, hence Siegel's theorem).
- **The exceptional set** is a theorem of its own, unconditional and with no sieve input:
  `#dyadicExc8 x ⩽ (4x + 1)/(⌈x^{1/8}⌉ − 1)` for `x ⩾ 2` (`card_dyadicExc8_le`), and
  eventually `#dyadicExc8 x ⩽ K·x/(log x)²` for every `K > 0` (`exc8_small`).
- **Consistency.** For `X ⩾ 1`,
  `chenCount8 ⩽ chenCountExp2 ⩽ chenCountExp ⩽ chenCountRough ⩽ chenCount`
  (`chenCount8_chain`). Each earlier count gets the constant `K₈`. For `chenCountRough` this
  restates `chenCount_lower`, which is kept; for `chenCountExp2` it improves Brief 95's
  constant fiftyfold. The Brief 90 endpoint is re-derived from the new count
  (`exists_prime_almostPrime_two_mul_add_one_of_chenCount8`).
- **Not new.** `X^{1/8}` is the sifting level of the textbook expositions of Chen's
  theorem (notes §51). This is a formalisation of a known argument. The literature's
  `t^{3/11}` is not reached. Nothing here concerns `2p + 1` prime; the Sophie Germain
  conjecture remains open.

No frozen file and no existing theorem is edited.

### §55.1 The assembly (WS1, `ChenDyadic8.lean`)

- `dyadicSupport8 x`: the primes `p ∈ (x, 2x]` with no odd prime factor of `2p + 1` below
  `x^{1/8}`; its size is `S1Gen (1/8) x` (`rfl`). `dyadicWeighted8 x` sums Chen's weight at
  `z = ⌈x^{1/8}⌉`, `y = ⌈x^{3/10}⌉`, `N = 4x + 3`.
- `dyadicWeighted8_ge`: `2S₁ − S₂ − T₀ − 2T₁ ⩽ Σ w`, with `S1Gen`, `S2Gen` and
  `switchedTGen`; the proof of the frozen `dyadicWeighted_ge` at the new exponents.
- `NS_lt_zGen_mul_yGen_cube8`: `4x + 3 < z·y³` eventually, from
  `(1/8 + 3/10) + 2·(3/10) = 41/40 ⩾ 201/200`.
- `V1_zChenGen_ge`: `vConst/log x ⩽ V₁(x^α)` for `0 < α ⩽ 1`, `x ⩾ 2`. As expected, the
  proof needs only `1 < x^α ⩽ x`. The frozen `V1_zChen_ge` is rederived at `α = 1/10`.
- **The η budget** of `dyadicWeighted8_ge_quant`, in units of `X₁·V₁(x^{1/8})·E`:

  | Term | Bound |
  |---|---|
  | margin (`chenMarginD8_ge`) | `2f₀ − ∫ ⩾ 1/100 + 2B` |
  | sieve side, `η = 1/400` | `2S₁ − S₂ ⩾ 2f₀ − ∫ − 1/400` |
  | switched side, `η = 1/800` | `T₀ + 2T₁ ⩽ 2B + 1/400` |
  | **total** | `2S₁ − S₂ − T₀ − 2T₁ ⩾ 1/200` |

  Here `B = 6·(1/8)·F₀(2.994)·(½D₀⁸ + D₁⁸)`. With `X₁ ⩾ x/(2 log x)` and
  `V₁ ⩾ vConst/log x`, the sum is at least `vConst·E/400 · x/(log x)²`.

### §55.2 The exceptions (WS2, `ChenException8.lean`)

- `dyadicExc8 x`: the support primes with `q² | 2p + 1` for a prime
  `q ∈ [⌈x^{1/8}⌉, ⌈x^{3/10}⌉)`.
- The bound goes through the injection `p ↦ 2p + 1` into Brief 48's `chenExceptions (2x)`
  and `chenExceptions_card_le`. It uses only `z = ⌈x^{1/8}⌉ ⩾ 2`. It feeds the counting
  step: the exceptions carry weight at most `2` each, and `2·#dyadicExc8` is absorbed by
  half of the positivity constant.

### §55.3 The count and the chain (WS3–WS4, `ChenCount8.lean`)

- The counting lemma `dyadicWeighted8_sub_exc_le`:
  `(Σ w − 2·#exceptions)/2 ⩽ #(the explicit filter)`, through `chenWeight2_pos_isAlmostPrime`
  (Brief 50), with `z ⩽ y` and `N < z·y³`; the factor size comes from the support.
- `chenCount8_lower_of` (conditional on the linear sieve and Siegel–Walfisz) and the
  instance `chenCount8_lower`. The constant `vConst·E/1600` is a quarter of the positivity
  constant, as in `chenCount_lower` (`headline_const_eq`).
- **Anchors at `1/10`.** The general constructions specialise to the frozen ones by
  anchors proved in earlier briefs: `S1Gen_tenth`, `S2Gen_frozen`, `zGen_tenth`,
  `yGen_frozen` (Brief 98), the `*_frozen` anchors of `SwitchedDistributionGen` and
  `switchedDistribution_of_siegelWalfisz_viaGen` (Brief 99). As the brief directs,
  `chenCount_lower` is not re-derived from the general chain at `1/10`.
- **Sanity:** `SanityChen8.lean` proves `chenCount8 10 = 3` (11, 17, 19; not 13, since
  `27 = 3³`), where `10^{1/8} ⩽ 2` makes the size condition automatic.

### §55.4 Size

| File | Lines |
|---|---|
| `ChenDyadic8.lean` | 282 |
| `ChenException8.lean` | 150 |
| `ChenCount8.lean` | 299 |
| `SanityChen8.lean` | 56 |
| **Total** | **787** |

The estimate was about 800.

## §56 Brief 101: the exponent frontier

**Conclusion.** This brief is records only: no Lean theorem is added, and no exponent above
`1/8` is claimed.
- **The current weight, with the full budget (the same `K`):**
  - with the existing Lean lemmas (cover threshold `201/200`), up to `α = 3/23 ≈ 0.1304` at
    the grid resolution `1/400` that `SwitchedGrid8.lean` already handles, and up to
    `9/67 ≈ 0.1343` at `1/1600`;
  - with one new cover lemma at threshold `2001/2000`, up to `13/96 ≈ 0.1354` at `1/400` and
    `5/36 ≈ 0.1389` at `1/1600`.
- **The current weight, with any positive budget:** up to `13/90 ≈ 0.1444` (`K_α ≈ 0.009 K`)
  with the existing lemmas, and `11/74 ≈ 0.1486` (`K_α ≈ 0.004 K`) with the new cover lemma,
  both at `1/1600`.
- **Other weights.** Among the weights of Chen's shape that the Lean combinatorial core
  supports, Chen's coefficients are optimal, and none has a positive margin at any
  `α ⩾ 0.158`. No source opened gives a weight with factor size above `x^{1/8}` at level `1/2`.
  **No tested weight passes `0.15`** by a usable margin.

Every margin and grid sum quoted below is **rigorous by interval computation**
(`tools/chen_exponent/frontier.py`, `weights.py`), and none is checked by Lean. The searches
for `β` and the scan over `α` are evidence. The `(λ, μ, ν)` constraint and the Lean cost
estimates are our analysis, not from a source.

### §56.0 Fidelity at paper v54 (WS0)

v54 states Theorem 41 with `X^{1/8}`. `fidelity_map.tsv` now gives:
- `chenCount8_lower` and `chenCount8_lower_omega` the role *statement*;
- the `X^{1/10}` count (`chenCount_lower`, `chenCount_lower_plain`, `chenCountUpTo_lower`)
  the role *consequence*;
- `chenCount8_chain` the role *supporting*.

`FIDELITY_STATEMENTS.md` is regenerated. The verdict is **exact** (`docs/fidelity_audit.md`,
the Brief 101 entry). v54's proof sketch and remark agree with the Lean. Two phrases are
slightly broader than it, and are left for the reviewer:
- "for general exponents": the general theorems carry side conditions, among them
  `θ ⩽ 6α`, `α + 3β ⩾ 201/200` and `a + b ⩽ 7/10` on every grid box;
- "so K is the same": this also needs the lower bound on `V₁` (`V1_zChenGen_ge`).

### §56.1 The current weight (WS1)

**The scheme.** `frontier.py` builds the grids of `SwitchedMassGen.switchedWGen_le_gridCol`
with per-column rows for general `(α, β)`:
- `T₁`: columns from `α` to `β`, rows from `β`;
- `T₂`: columns from `β`, rows from each column's own `aᵢ`;
- in both, the last row of column `i` ends exactly at the cover bound `(T_c − aᵢ)/2`.

In `T₁` every row starts at `β`, because `p₂ ⩾ y` whatever `p₁` is; so "per-column" changes
only the row counts there. Grids with geometric spacing (finer at small `a` and `b`, where
`1/(ab(1 − a − b))` is largest) were tested too.

**Regression.** At `(1/8, 3/10)`, `1/400`, with rows snapped to multiples of `1/400` as in
Lean, the script reproduces `SwitchedGrid8.lean` exactly:
- `D₀ = 0.5784424`, `D₁ = 0.0277629`;
- grid margin `0.0064499`;
- `70` and `14` columns.

**Simple branches.** For `1/8 ⩽ α < θ/2` every sieve function is on its simple branch (our
analysis):
- `s = θ/α ∈ (2, 4]`, so `f₀(s) = log(s − 1)/s`;
- `u ⩽ 3` on `[α, β]`, so `F₀ = 1/u`, and the `S₂` integral has the closed form
  `(α/θ)·log(β(θ − α)/(α(θ − β)))`;
- `6α·F₀(2.994) = α/θ`.

So a new margin proof needs no `δ` tables. The count uses only the grid margin, as
`ChenDyadic8` uses `chenMarginD8_ge` and not `chenMargin8_ge`.

**The budget.** Brief 100's η split scales (checked against `dyadicWeighted8_ge_quant`):
- with grid margin `c`, take `η = c/2` on the sieve side and `η = c/4` on the switched side;
- this leaves `c` in units of `X₁·V₁·E`;
- the lower bounds on `X₁` and `V₁` do not depend on `α` (`V1_zChenGen_ge` holds for every
  `α ∈ (0, 1]`).

So `K_α = 200c·K`, and `c ⩾ 1/200` keeps `K`.

**The table.** `θ = 499/1000` and cover threshold `201/200`. `β` is the admissible multiple of
`1/1000` with the best grid margin at `1/1600`; it is always the numerology bound
`⌈1000(201/200 − α)/3⌉/1000`. Grid margins are lower bounds.

| `α` | `β` | exact margin | `1/400` | `1/800` | `1/1600` | geo `0.005` | `K_α/K` at `1/400`, `1/800`, `1/1600` |
|---|---|---|---|---|---|---|---|
| `1/8` | `147/500` | `[0.012201, 0.012237]` | `0.007591` | `0.008724` | `0.009291` | `0.008682` | `1.52`, `1.75`, `1.86` |
| `2/15` | `291/1000` | `[0.008540, 0.008574]` | `0.003788` | `0.004954` | `0.005539` | `0.004886` | `0.76`, `0.99`, `1.11` |
| `1/7` | `36/125` | `[0.003874, 0.003906]` | `−0.001036` | `0.000179` | `0.000781` | `0.000084` | `0`, `0.036`, `0.156` |
| `29/200` | `287/1000` | `[0.002834, 0.002865]` | `−0.002125` | `−0.000895` | `−0.000284` | `−0.000998` | `0`, `0`, `0` |
| `3/20` | `57/200` | `[0.000265, 0.000296]` | `−0.004796` | `−0.003532` | `−0.002905` | `−0.003640` | `0`, `0`, `0` |

With one new cover lemma at threshold `2001/2000` (grid margins at `1/400`, `1/800`, `1/1600`):

| `α` | `1/400` | `1/800` | `1/1600` | `K_α/K` |
|---|---|---|---|---|
| `2/15` | `0.006045` | `0.007177` | `0.007746` | `1.21`, `1.44`, `1.55` |
| `1/7` | `0.001288` | `0.002466` | `0.003053` | `0.26`, `0.49`, `0.61` |
| `29/200` | `0.000216` | `0.001409` | `0.002004` | `0.04`, `0.28`, `0.40` |
| `3/20` | `−0.002420` | `−0.001194` | `−0.000582` | `0` |

**The reviewer's extrapolation, tested.**
- "The full budget survives only to about 2/15": true at `1/1600`, false at `1/400`. At
  `1/400`, `2/15` supports only `0.76 K`, and the full budget stops at `3/23`.
- "0.14 is positive only with a much smaller K": confirmed. At `1/7 ≈ 0.143`, `K_α` is
  `0.036 K` at `1/800` and `0.16 K` at `1/1600`.

**Where the overshoot comes from.** The grid margin falls short of the exact margin by about
`0.0022` at every resolution, because the cover needs rows up to `(201/200 − a)/2` rather
than `(1 − a)/2`. The threshold `201/200` is that of the frozen `four_mul_add_three_lt_of`.
Any threshold above `1` holds eventually, so a new lemma at `2001/2000` recovers most of
this; the table above shows it. The rest of the overshoot halves with each doubling of the
resolution. Geometric grids are no better than uniform ones with as many cells.

**A note on `1/8` itself.** With `β = 147/500` in place of `3/10`, the grid margin at the
existing resolution `1/400` is `0.00759`, which would give `K₈ ≈ 1.5 K`. This is not
formalised.

**Scan** (evidence; α = p/q with q ⩽ 100; each endpoint re-checked by interval computation):

| threshold, resolution | largest `α`, full budget (`K_α/K`) | largest `α`, positive budget (`K_α/K`) |
|---|---|---|
| `201/200`, `1/400` | `3/23 ≈ 0.1304` (`1.029`) | `11/78 ≈ 0.1410` (`0.0043`) |
| `201/200`, `1/800` | `13/98 ≈ 0.1327` (`1.061`) | `1/7 ≈ 0.1429` (`0.036`) |
| `201/200`, `1/1600` | `9/67 ≈ 0.1343` (`1.004`) | `13/90 ≈ 0.1444` (`0.0091`) |
| `2001/2000`, `1/400` | `13/96 ≈ 0.1354` (`1.015`) | `9/62 ≈ 0.1452` (`0.024`) |
| `2001/2000`, `1/800` | `11/80 ≈ 0.1375` (`1.023`) | `9/61 ≈ 0.1475` (`0.019`) |
| `2001/2000`, `1/1600` | `5/36 ≈ 0.1389` (`1.022`) | `11/74 ≈ 0.1486` (`0.0037`) |

**Lean cost** (our analysis). The general theorems need, at the new `(α, β)`:
- a grid file, about `250 + 4·(columns)` lines. That is about `570` at `1/400` (80–85
  columns, about 3,000 cells, as in `SwitchedGrid8`); about `900` at `1/800` (about 160
  columns, 11,000 cells); and about `1,550` at `1/1600` (about 320 columns, 45,000 cells,
  sixteen times `SwitchedGrid8`'s `norm_num` load, which is the main risk);
- a bracket file of about 150 lines: a rational bound on `log(s − 1)/s`, and the `S₂` closed
  form generalising `chen8G_integral_eq`;
- the instances of `ChenDyadic8`, `ChenException8` and `ChenCount8`, about 730 lines;
- for the new threshold, one cover lemma of about 20 lines.

Brief 75's boxes for the lower bound on `W_j` still lie in both regions at these `(α, β)`.
All the `α` above satisfy the general theorems' side conditions (`1/10 ⩽ α ⩽ 1/6`,
`θ ⩽ 6α`, admissibility). That gives **one brief** of about 1,500 lines at `1/400` or `1/800`,
and one to two briefs at `1/1600`, depending on how `norm_num` scales.

### §56.2 Other weights at level `1/2` (WS2)

**1. Chen's weight with free coefficients.** Let
`w = 1 − λ·#{p | m : z ⩽ p < y} − μ·#T_small − ν·#T_large`, with the triple sets of
`ChenWeight.lean`; Chen's coefficients are `(1/2, 1/2, 1)`. `chenWeight2_pos_length_le_two`
splits on `a = #{p | m : z ⩽ p < y}` for `m` with `Ω(m) ⩾ 3`. The same argument proves the
`P₂` conclusion exactly when (our analysis):
- `λ ⩾ 1/2`: the case `a ⩾ 2`, where no triple is guaranteed;
- `λ + μ ⩾ 1`: the case `a = 1`, where one small triple is guaranteed;
- `ν ⩾ 1`: the case `a = 0`, where one large triple is guaranteed.

Each case occurs with exactly the minimal count, so these are also necessary for the
argument. Nonnegative coefficients keep `w ⩽ 1` and the signs of the sieve bounds.

The margin `f₀ − λS₂ − (α/θ)(μδ₁ + νδ₂)` decreases in every coefficient, and on
`λ ∈ [1/2, 1]` it is linear in `λ`. So its supremum is at `(1/2, 1/2, 1)` or at `(1, 0, 1)`.
Upper bounds over all `θ′ ⩽ 1/2` and all `β` with `α + 3β ⩾ 1` (rigorous by interval
computation):

| `α` | `(1/2, 1/2, 1)` | `(1, 0, 1)` |
|---|---|---|
| `0.15` | `⩽ 0.00419` | `⩽ −0.0941` |
| `0.17` | `⩽ −0.00705` | `⩽ −0.0935` |
| `0.2` | `⩽ −0.0282` | `⩽ −0.0890` |

Chen's coefficients are optimal, since `S₂ > (α/θ)δ₁` throughout (for example `0.336`
against `0.139` at `α = 0.15`; evidence). The brief's two-parameter family, with one `μ` for
both triple sets, needs `μ ⩾ 1` and is worse still. **No weight in the admissible family has
a positive margin at any `α ⩾ 0.158`**: the bound for `(1/2, 1/2, 1)` is `−0.0000466` at
`0.158`. At `3/20` the exact margin is positive (`⩾ 0.000265`), so the family's threshold lies
in `(0.150, 0.158)`.

**2. Sources opened** (arXiv HTML versions, read in the browser):

| Source | Weight | Sifting level | Distribution level | Factor size above `x^{1/8}`? |
|---|---|---|---|---|
| R. Li, "On Chen's theorem, Goldbach's conjecture and almost prime twins II", arXiv:2405.05727v4 | Lemma 3.1 (§3): Chen-type, with many switched and Buchstab terms | `N^{1/11.49}` | Lichtman and Pascadi levels above `1/2` (§2) | no: the sifting level is below `1/8`, and only the constant is improved (Theorem 1.1: 1.9728) |
| M. Bordignon, D. R. Johnston, V. Starichkova, "An explicit version of Chen's theorem and the linear sieve", arXiv:2207.09452v6 | Lemma 37 (§5), after Nathanson's Theorem 10.2: `S(A, z) − ½Σ S(A_q, z) − ½S(B, y)` | `z = N^{1/8}`, `y = N^{1/3}` ((104)) | `1/2`, explicit | no: exactly `1/8`, the textbook level; Theorem 3 states no factor size |
| J. B. Friedlander, H. Iwaniec, "Sifting for small primes from an arithmetic progression", arXiv:2303.06122v1 | none for Chen | — | — | no: it concerns Linnik's theorem |

- The PDFs of these papers, and of arXiv:1504.00533, could not be read as text here. 1504.00533
  is not recorded as opened.
- Sources tried in Briefs 95–96 (Green–Tao, Cui–Li–Xue, Yamada, Matomäki–Shao, Lichtman, Wu)
  gave no weight above `x^{1/8}` at level `1/2` either (§§50–51).
- *Opera de Cribro* §25.6 remains unopened.

**3. A theoretical bound.** Within the method, the bound of item 1 is one: for weights of the
admissible shape, with the linear-sieve functions at level at most `1/2` and the switched
sums bounded by the upper linear sieve, no `α ⩾ 0.158` is reached (rigorous by interval
computation). No argument covering every Chen-shaped weight (more triple types, Buchstab
iterations, variable coefficients) and giving a bound `α* < 1/4` was found.

**Conclusion of WS2:** no tested weight passes `0.15`.

### §56.3 Recommendation (WS3)

Ranked by gain against cost. **The decision is Alby's.**

1. **(a) The current weight at `13/96 ≈ 0.1354` with the same `K`**, at grid resolution
   `1/400`, with one new cover lemma at threshold `2001/2000`.
   - Gain: factor size `X^{13/96}` in place of `X^{1/8}`, the same constant.
   - Cost: one brief of about 1,500 lines. The grid is the size of `SwitchedGrid8`, so the
     `norm_num` load is already known.
   - Without the new lemma, `3/23 ≈ 0.1304` at the same cost.
   - Pushing to `5/36 ≈ 0.1389` needs `1/1600`, about sixteen times the `norm_num` load, for
     `+0.0035` in the exponent.
2. **(b) The current weight at the largest positive budget**, for example `9/61 ≈ 0.1475` at
   `1/800` with the new lemma (`K_α ≈ 0.019 K`), or `11/74 ≈ 0.1486` at `1/1600`
   (`K_α ≈ 0.004 K`).
   - Gain: about `0.01` more in the exponent than (a), at a constant 50 to 270 times smaller.
   - Cost: as (a), at a larger grid.
   - Poor value.
3. **(c) A new weight:** none found. Within the shape the Lean core supports, Chen's
   coefficients are optimal and the ceiling is below `0.158`. Passing it would need a new
   combinatorial core and a new margin, with no candidate in hand.
4. **(d) The route to `3/11` at a level above `1/2`** (Brief 96), unchanged. It needs
   *Opera de Cribro* §25.6 and a Bombieri–Friedlander–Iwaniec type theorem for the class
   `−2̄ mod d`. It is the largest by far.

A side option, cheaper than (a): re-instance `1/8` with `β = 147/500`. That gives
`K₈ ≈ 1.5 K` at the existing resolution, with the same files' shape (§56.1).

### §56.4 Files

| File | Lines |
|---|---|
| `tools/chen_exponent/frontier.py` | 267 |
| `tools/chen_exponent/weights.py` | 78 |

No Lean file changed.

## §57 Brief 102: the last two steps at level ½ (`X^{13/96}` with the same `K`, `X^{1/8}` with `(3/2)·K`)

**Conclusion.** Chen's assembly is proved for general exponents `(α, β)` with the margin
budget `c` as a parameter (`chenCountGen_lower_of`, conditional on the linear sieve and
Siegel–Walfisz, both proved in the library); the count it gives has constant
`(c/(1/100))·K`, `K = vConst·2e^γ/1600`. Two instances follow with no premises:

> `chenCount1396_lower`: for all large `X`, at least `K·X/(log X)²` primes `p ∈ (X, 2X]`
> have `2p + 1` with at most two prime factors counted with multiplicity, every prime factor
> `r` of `2p + 1` satisfying `X^{13/96} ⩽ r`; `K` is Theorem 41's constant.
>
> `chenCount8b_lower`: the same with `X^{1/8}` and constant `K₈′ = (3/2)·K`
> (`c₈′ = 3/200` in doubled units, `3/400` in margin units); the counted set is that of
> `chenCount8_lower`, whose constant is `K`.

The level-`½` work on this weighting ends here. Brief 101 found the ceiling for Chen's
coefficients, and for any coefficients the combinatorial core of Theorem 17 accepts, below
`x^{0.158}` (notes §56.2), and `13/96 ≈ 0.1354` is the largest exponent that keeps the full
budget at grid resolution `1/400` (notes §56.1). Further steps would trade the constant for a
little exponent (option (b) of §56.3), or need a level above `½` (option (d)). The
literature's `t^{3/11}` is not reached. Nothing here is new: this is Chen's argument,
formalised at other parameters. Nothing here concerns `2p + 1` prime; the Sophie Germain
conjecture remains open. All thresholds are ineffective (Siegel–Walfisz, hence Siegel's
theorem).

No frozen file and no existing theorem is edited; every new declaration is in a new file.

### §57.1 The general assembly (WS1, `ChenAssemblyGen.lean`)

- `dyadicSupportGen α x`, `dyadicWeightedGen α β x` and `dyadicWeightedGen_ge`
  (`2S₁ − S₂ − T₀ − 2T₁ ⩽ Σ w`), the proof of Brief 100's decomposition at general exponents.
- `NS_lt_zGen_mul_yGen_cubeGen`: `4x + 3 < z·y³` eventually, from `201/200 ⩽ α + 3β`.
- The exceptional set `dyadicExcGen` with `card_dyadicExcGen_le` and `excGen_small`
  (unconditional), and the counting lemma `dyadicWeightedGen_sub_exc_le`.
- `dyadicWeightedGen_ge_quant`: with densities `D` bounding the switched masses and a margin
  `c + 2·(6α·F₀(2.994)·(½D₀ + D₁)) ⩽ 2f₀(θ/α) − ∫_α^β F₀((θ − t)/α)/t dt`, eventually
  `Σ w ⩾ vConst·E·c/4 · x/(log x)²`. The η split is `c/4` on the sieve side and `c/8` on
  each switched sum.
- `chenCountGen_lower_of`, under the side conditions `1/10 ⩽ α < β`, `α ⩽ 1/6`,
  `2/5 ⩽ α + β ⩽ 499/1000`, `499/1000 ⩽ 6α`, `1/4 ⩽ β ⩽ 1995/6000`, `201/200 ⩽ α + 3β`.
  **Proportionality:** the constant is `(c/(1/100))·K`, so the full budget `c = 1/100`
  (doubled) gives `K` exactly.
- **Consistency:** `chenCount8_lower_of_gen` re-derives Brief 100's `chenCount8_lower_of`
  from the general theorem at `(1/8, 3/10, c = 1/100)` with Brief 99's grids; Brief 100's
  theorem is kept.

### §57.2 `X^{13/96}` (WS2)

- **Shared numerics (`ChenNumericsGen.lean`):** the cover threshold `2001/2000`
  (`eventually_four_mul_add_three_lt_tc`, `four_mul_add_three_lt_of_tc`), the closed form of
  the `S₂` integral for `θ/4 ⩽ α ⩽ β < θ` (`chenS2_integral_eq`), and the `δ₁`, `δ₂`
  integrands for general `β` with continuity and step bounds.
- **The exact margin:** `chenMargin1396_ge : 1/200 ⩽ chenMarginGen (13/96) (29/100) (1/1000)`,
  from 40- and 10-step rational tables (lower bound `0.005508`; interval value `≈ 0.00762`).
  `θ/α = 5988/1625 ∈ [2, 4]`; `(θ − t)/α ∈ [1.54, 2.69]` on `[α, β]`.
- **The grids (`SwitchedGrid1396.lean`), resolution `1/400`:** `T₁` columns
  `max(13/96, (54 + i)/400)`, `i < 62`, rows `min((116 + k)/400, (2001/2000 − aᵢ)/2)`;
  `T₂` columns `min((116 + i)/400, 2001/6000)`, `i < 18`, rows from each column's own
  `aᵢ`. Every last row ends exactly at the cover bound, so one generic lemma covers each
  column; `a + b ⩽ 7/10` on every box. Grid sums `0.53951448… ⩽ D₀ = 2697573/5000000` and
  `0.04159843… ⩽ D₁ = 83197/2000000`, one `norm_num` lemma per column.
- **The grid margin:** `chenMarginD1396_ge`, at least `1/100` in doubled units (`1/200` in
  margin units), against the evidence value `0.005074` (single units): the full budget, so
  `K` is unchanged. Brief 101's per-column exact last rows were essential; rows snapped to
  the grid would give only `0.00342`.
- **The count (`ChenCount1396.lean`):** `chenCount1396_lower` (no premises), its
  conditional form, `chenCount1396_lower_omega` (`IsAlmostPrime` unfolded) and the named
  count with `chenCount1396_eq`.

### §57.3 `X^{1/8}` with `β = 147/500` (WS3)

- **Evidence first** (`tools/chen_exponent/grids102.py`): grid margin `0.0151823` in doubled
  units with the frozen threshold `201/200`; exact margin lower bound `0.010191` (single).
- `chenMargin8b_ge : 1/100 ⩽ chenMarginGen (1/8) (147/500) (1/1000)` (interval value
  `≈ 0.0122`).
- **The grids (`SwitchedGrid8b.lean`):** `T₁` columns `min((50 + i)/400, 147/500)`, `i < 68`,
  rows `min(max(147/500, (117 + k)/400), (201/200 − aᵢ)/2)`; `T₂` columns
  `max(147/500, (117 + i)/400)`, `i < 17`, rows from the column's own `aᵢ`. Grid sums
  `0.60082645… ⩽ D₀ = 1201653/2000000` and `0.03696895… ⩽ D₁ = 36969/1000000`.
- **The proved budget:** `chenMarginD8b_ge` with `c₈′ = 3/200` in doubled units (`3/400` in
  margin units), as expected.
- **The count (`ChenCount8b.lean`):** `chenCount8b_lower` with constant
  `3/2·(vConst·2e^γ/1600)`, written out; `chenCount8b_lower_omega`; the ratio
  `chenCount8b_const_ratio` (`(3/200)/(1/100) = 3/2`); and `chenCount8_lower_of_8b`,
  Brief 100's statement as a corollary.

### §57.4 The chain (WS4, `ChenChain1396.lean`)

- `chenCount1396_le_chenCount8` for `X ⩾ 1`, and `chenCount1396_chain`:
  `chenCount1396 ⩽ chenCount8 ⩽ chenCountExp2 ⩽ chenCountExp ⩽ chenCountRough ⩽ chenCount`.
- `chenCount8_lower_of_1396` and `chenCount_plain_lower_of_1396`: the earlier counts with
  constant `K` from the new count.
- `exists_prime_almostPrime_two_mul_add_one_of_chenCount1396`: the Brief 90 endpoint
  re-derived. The earlier theorems are kept.
- **Sanity:** `SanityChen1396.lean` proves `chenCount1396 10 = 3`, where
  `10^{13/96} ⩽ 10^{1/7} ⩽ 2` makes the size condition automatic.

### §57.5 Size

| File | Lines |
|---|---|
| `ChenAssemblyGen.lean` | 587 |
| `ChenNumericsGen.lean` | 213 |
| `ChenMargin1396.lean` | 541 |
| `SwitchedGrid1396.lean` | 830 |
| `ChenCount1396.lean` | 114 |
| `ChenMargin8b.lean` | 541 |
| `SwitchedGrid8b.lean` | 856 |
| `ChenCount8b.lean` | 135 |
| `ChenChain1396.lean` | 94 |
| `SanityChen1396.lean` | 58 |
| **Total** | **3,969** |

Under the brief's stop line of about 4,500. The margin and grid files are generated by
`tools/chen_exponent/grids102.py` from exact rationals and re-checked by `norm_num`.

## §58 Brief 103: the route to `3/11` from open sources (records only)

This section records what the open literature says about distribution theorems above level
½ for the sequence `{2p + 1}`, what the project's Chen weight needs at those levels, and what
the route would cost. **No Lean theorem is added, and no exponent above `13/96` is claimed.**
Every statement about a source cites the theorem and page that were opened; everything else
is labelled **our analysis, not from a source**. Friedlander–Iwaniec's argument for `3/11` is
not reconstructed here: *Opera de Cribro* was not available.

**Conclusion.**
- **Is there an opened distribution theorem above level ½ for `2p + 1`?** No. Every opened
  theorem above ½ with sieve weights (Bombieri–Friedlander–Iwaniec I, Theorem 10, at
  `x^{4/7}`; Maynard II at `x^{3/5}` and `x^{7/12}`; Lichtman up to `x^{66/107}`) is for one
  fixed integer class. `q ∣ 2p + 1` puts `p` in the class `−2̄ (mod q)`, which depends on `q`.
  The opened theorems that allow such classes (Maynard III) are too weak or stop at
  `x^{1/2+1/1000}`. Treating `{2p}` in the fixed class `−1` is the likely way through, but
  whether BFI's argument carries over is **not determinable from opened sources** (§58.1–§58.2).
- **Does `3/11` survive grid densities?** Not at levels `(4/7, 4/7, 1/2)`. The exact margin there
  is 0.000215, below the grid overshoot at every resolution to 1/1600, and the best exponent with
  the full budget is about 0.267. It survives with a positive budget if the switched sums also
  have level `4/7`, and comfortably at level `3/5`. No opened theorem supplies either (§58.3).
- **What would the route cost?** A well-factorable linear sieve (3–5 briefs), a BFI-type
  distribution theorem for `{2p}` (15–30 briefs), level parameters through the margin, grids and
  switched side (2–3), and an assembly (1). Above all it needs the **Deshouillers–Iwaniec bounds
  for sums of Kloosterman sums**, which every opened proof uses. They come from the spectral
  theory of automorphic forms, which is beyond mathlib. Whether to start is Alby's decision
  (§58.4).

### §58.0 Fidelity at paper v56 (WS0)

- `docs/fidelity_map.tsv`, Theorem 41: `chenCount1396_lower` and `chenCount1396_lower_omega`
  are now *statement* (v56 states the `X^{13/96}` count). `chenCount8_lower`,
  `chenCount8_lower_omega` and `chenCount8b_lower`, which v56's remark names, are now
  *consequence*. The chains stay *supporting*. `docs/FIDELITY_STATEMENTS.md` is regenerated.
- `docs/fidelity_audit.md`: the Theorem 41 verdict against v56 is **exact**, clause by clause.
  Two wording notes for the reviewer, in the audit file:
  1. v56's sentence "x<sup>13/96</sup> is the largest exponent with the full budget at the
     grid resolution of the formal proof" comes after the parenthesis "(all by interval
     computation, not in Lean)", so it reads as outside that label. It is Brief 101's interval
     computation over the rational exponents searched, not a Lean theorem.
  2. "For general exponents" carries the side conditions of `ChenAdmissible` and of the
     switched theorem (`1/10 ⩽ α ⩽ 1/6`).

### §58.1 The distribution theorems above level ½ (WS1)

**What is needed.** For odd `q`, `q ∣ 2p + 1` holds exactly when `p ≡ −2̄ (mod q)`, where `2̄`
is the inverse of 2 modulo `q`; equivalently `2p ≡ −1 (mod q)`. The sieve on `{2p + 1}` at
level `x^θ` needs

`E(θ) = Σ_{q ⩽ x^θ} λ_q (#{p ∈ (x, 2x] : q ∣ 2p + 1} − (main term)/φ(q))`

to be `≪ x/(log x)^A` for Iwaniec's well-factorable linear-sieve weights `λ_q`, both the
upper and the lower ones. The class `−2̄ ≡ (q − 1)/2 (mod q)` depends on `q`. No fixed integer
`a` lies in it for every `q`: that would need `q ∣ 2a + 1` for every odd `q`.

**How the sources were read.** Every source below was opened as a full text on 2026-12-25.
The arXiv papers were converted with `pdftotext`. BFI I is a scan with an OCR text layer, in
which some formulas are garbled; the statements below were checked against the restatements
in Maynard II and Lichtman (2023) where they overlap. Page numbers are the printed ones for
BFI I and the PDF page numbers for the arXiv papers. Quotations are under 15 words.

| Source | Theorem (page) | Level | Weights | Residue class | Error, constants |
|---|---|---|---|---|---|
| Bombieri–Friedlander–Iwaniec, Acta Math. 156 (1986) 203–251 ("BFI I") | Theorem 10 (p. 209) | `Q = x^{4/7−ε}` | any well-factorable `λ` of level `Q` (definition p. 208: for every `Q₁Q₂ = Q`, `λ = λ₁ ∗ λ₂` with `|λᵢ| ⩽ 1` supported on `[1, Qᵢ]`) | a fixed integer `a ≠ 0`, `(q, a) = 1` | `≪ x(log x)^{−A}`, constant depending on `ε, a, A` |
| BFI I | Theorem 8 (p. 208) | `q₁q₂`, `q₁ ⩽ x^{θ₁}`, `q₂ ⩽ x^{θ₂}`, `θ₁ < 1/3`, `θ₂ < 1/5`, `5θ₁ + 2θ₂ < 2`, `θ₁ + θ₂ < 29/56` | bilinear `γ_{q₁}δ_{q₂}` with divisor-bounded coefficients | fixed `a ≠ 0` | constant depending on `θ₁, θ₂, a, A, B` |
| BFI I | Theorem 9 and Corollary 1 (p. 208) | moduli `rq` with `r < x^{1/10}` (the rest of the condition is garbled in the OCR) | absolute values in `q` | fixed `a ≠ 0` | constant depending on `ε, a, A` |
| Maynard, arXiv:2006.06572v2 ("Maynard I") | Theorem 1.1 (p. 3), Corollaries 1.2–1.4 (pp. 3–4) | `q₁q₂` with (1.3)–(1.5); up to `x^{11/21−ε}` (Cor. 1.4) | absolute values, moduli with a conveniently sized factor | `a ∈ ℤ` fixed, `(q, a) = 1` | `≪_{a,ε,A} x/(log x)^A` |
| Maynard, arXiv:2006.07088v1 ("Maynard II") | Theorem 1.1 (p. 2) | `x^{3/5−ε}` | triply well-factorable (Definition 2, p. 2) | `a ∈ ℤ` fixed | `≪_{a,A,ε}`; p. 6: `a` "a fixed positive integer throughout the paper" |
| Maynard II | Theorem 1.2 (p. 3) | `x^{7/12−ε}` | Iwaniec's well-factorable **upper** linear-sieve weights `λ⁺` | `a ∈ ℤ` fixed | `≪_{a,A,ε} x/(log x)^A` |
| Maynard, arXiv:2006.08250v1 ("Maynard III") | Theorem 1.1 (p. 3) | `q₁q₂`, `Q₁ ⩽ x^{1/10−3δ}`, `Q₂ ⩽ x^{2/5+4δ}` | absolute values | **sup over `(a, q₁q₂) = 1` inside the sum** (any `a_q`) | weak: `≪ δπ(x) + x(log log x)²/(log x)²` |
| Maynard III | Theorem 1.2 (p. 3) | `x^{1/2+δ}`, `0 < δ < 1/1000`, `q₁q₂q₃` with `Q₂, Q₃` in stated ranges | absolute values | `a` free modulo `q₃`, but `a ≡ b (mod q₁q₂)` with `b` independent of `q₃` | `≪_{A,δ} x/(log x)^A` |
| Maynard III | Theorem 1.3 (p. 4), Corollary 1.4 (p. 4) | `x^{1/2+δ}`, `δ` "sufficiently small" (not quantified) | absolute values | uniform in `a` | for a **minorant** `ρ` of the primes with `Σρ ⩾ π(x)/8`, not for the primes |
| Lichtman, arXiv:2211.09641v1 | Theorem 1.4 (p. 2) | `x^{17/32−ε}` | quadrilinear `α_qβ_rγ_sλ_t` | fixed nonzero `a ∈ ℤ` | `≪_{a,ε,A}` |
| Lichtman, arXiv:2309.08522v1 | Corollary 1.5 (p. 3), Theorem 1.7 (p. 4) | `< 66/107 ≈ 0.617` | triply well-factorable | fixed nonzero `a`; (1.6) uniform for `|a| < x^δ`, (1.7) for `|a| < x^{1+δ}` at level `(5 − θ)/8 − ε` | sup over `a` **outside** the sum over `q` |
| Lichtman, arXiv:2309.08522v1 | Proposition 6.6 (p. 28), §7 (pp. 28–29) | between `7/12` and `66/107`, depending on the anatomy of `d` (Prop. 6.1) | Iwaniec's modified linear-sieve weights `λ̃^±` | fixed `a`; used with `a = −2` (twin primes) and `a = N` (Goldbach) | as above |

**Ingredients and where they enter.**
- *BFI I.* Heath-Brown's identity (Lemma 5, p. 211). Linnik's dispersion method: Cauchy's
  inequality in the coefficient `α_m`, a smooth majorant `f(m)`, squaring out into
  `𝒮₁ − 2𝒮₂ + 𝒮₃` (§3, pp. 214–216). Poisson summation (Lemma 2, p. 210). The
  Deshouillers–Iwaniec bound for sums of Kloosterman sums (Lemma 1, p. 210, citing
  Deshouillers–Iwaniec Theorem 12), which comes from the spectral theory of automorphic
  forms. A shifted-divisor estimate (Lemma 3, p. 211). On p. 207 BFI say that in these
  arguments "the parameter a is now forced to be (more or less) fixed".
- *Maynard I* (§3.1, p. 5). Vaughan's or Heath-Brown's identity, the dispersion method,
  Fourier expansion, then the Weil and Deligne bounds or the Deshouillers–Iwaniec bounds via
  the Kuznetsov trace formula. On p. 2 the Deshouillers–Iwaniec estimates require "a is fixed
  (or a small power of x)".
- *Maynard II* (§2, pp. 4–5). Heath-Brown's identity, Cauchy–Schwarz, Fourier expansion,
  Deshouillers–Iwaniec via Kuznetsov on `Γ₀(r₁r₂)`, plus Weil-bound divisor estimates for the
  remaining ranges.
- *Maynard III* (§§1–2, pp. 2, 5–7). Heath-Brown's identity, Cauchy–Schwarz and Fourier
  completion with the classes `a_{q,r}` inside the exponentials, Zhang's method, and Weil and
  Deligne bounds. On p. 2 he says spectral methods restrict one to the same class `a ≪ x^ε`
  for all moduli; his uniform results avoid the spectral theory.
- *Lichtman (2023)* (§2, pp. 5–7). The same dispersion route with Heath-Brown's identity, and
  a refined Deshouillers–Iwaniec bound (Theorem 1.8) whose dependence on `a` is explicit,
  which gives the uniformity in `|a| < x^{1+δ}`.

**Coverage of `E(θ)`, source by source.**
- *Directly:* none. Every theorem at a level above ½ with well-factorable or sieve weights
  (BFI I Thm 10, Maynard II Thms 1.1–1.2, Lichtman Cor. 1.5, Thm 1.7, Prop. 6.6) is for one
  integer `a` independent of `q`, and the class `−2̄` is not of that form.
- *By the change of variables `{2p}` in the class `−1`:* no opened source states a theorem
  for the sequence `{2p}` (that is, `Λ(n/2)1_{2∣n}`), or for a general integer multiple
  `{bp}`. BFI I Theorem 10 is stated for `Λ`. §58.2 discusses whether its proof carries over.
- *By dilation:* the same. No opened source treats `π(x; q, −b̄)` for a fixed `b ⩾ 2`.
- *By a uniform-class theorem:* Maynard III Theorem 1.1 allows any `a_q`, but its error is only
  `δπ(x)`, a fixed fraction of the trivial bound. That is not a sieve remainder. Theorem 1.3
  is for a minorant of the primes, and the Chen weight is not nonnegative. Theorem 1.2 is
  discussed in §58.2.
- *By a modification the source indicates:* none of the sources indicates one for a
  non-integer class. Lichtman (2022, p. 3) notes that a rigid problem (shifted primes) can fall
  outside the triply well-factorable theorem; Maynard II (p. 3) leaves applications through
  Chen's switching principle to future work.

**Not opened.**
- Bombieri–Friedlander–Iwaniec II, Math. Ann. 277 (1987) 361–393: no open copy reached (the
  EuDML page linked no PDF; a GDZ entry was not located).
- Bombieri–Friedlander–Iwaniec III, JAMS 2 (1989) 215–224: the AMS PDF address returned an
  HTML page, not the paper.
- Iwaniec, *A new form of the error term in the linear sieve*, Acta Arith. 37 (1980) 307–320:
  the IMPAN page links no PDF. Its content is recorded here only as Maynard II (p. 3) and
  Lichtman (2023, p. 28) describe it: the modified linear-sieve weights of level `D` are
  linear combinations of well-factorable sequences. That is a secondary statement.
- Friedlander–Iwaniec, *Opera de Cribro*: not available (§58.4 lists what to obtain).

**Conclusion of WS1.** The best opened theorem for well-factorable weights is BFI I
Theorem 10: level `x^{4/7−ε}`, any well-factorable weight, for one fixed integer class `a ≠ 0`,
with constants depending on `a`. For Iwaniec's upper linear-sieve weights Maynard II
Theorem 1.2 reaches `x^{7/12−ε}`, and for the modified weights Lichtman's Proposition 6.6
reaches between `7/12` and `66/107`, also for a fixed integer class. **None of them applies to
`E(θ)` as stated**, because `q ∣ 2p + 1` puts `p` in the class `−2̄`, which depends on `q`. The
uniform-class theorems that do allow this class (Maynard III) are either too weak in their
error term or not for the primes, or stop at level `x^{1/2 + 1/1000}`.

### §58.2 The class `−2̄` (WS2; our analysis, not from a source)

Everything in this subsection is **our analysis, not from a source**. It reads the published
arguments for where the class enters. It does not reconstruct Friedlander–Iwaniec's argument
for `3/11`, which the project has not seen.

**Where the fixed class is used.** In the dispersion argument of BFI I §3 (pp. 214–216), the
condition `mn ≡ a (mod qr)` is detected after Cauchy's inequality in `m`, and Poisson
summation in `m` turns it into exponentials of the shape `e(ah n̄ / qr)`-type terms (the
Maynard II outline, p. 4, displays them with `a` in the numerator). Those sums of
Kloosterman sums are then bounded by Deshouillers–Iwaniec (BFI I Lemma 1), whose bounds grow
with the size of the numerator. That is why `a` must be fixed, or at most `x^ε` (Maynard I
p. 2, Maynard III p. 2), or at most `x^{1+δ}` with Lichtman's refined bound. For
`a = −2̄ (mod q)` the numerator is `(q − 1)/2`, of size `q`, and it changes with `q`. So the
theorems do not apply as stated.

**The sequence `{2p}` in the class `−1`.** This is the natural way to make the class a fixed
integer: `q ∣ 2p + 1` is the same as `n ≡ −1 (mod q)` for `n = 2p`. In the bilinear (type II)
pieces of the Heath-Brown decomposition the factor 2 can be attached to the coefficient that
BFI's §3 removes by Cauchy's inequality (`α_m`, used only through `‖α‖`, pp. 214–215). The
bilinear form then has the fixed class `−1`, with `α` supported on even `m`. That part looks
within reach of BFI's argument. The pieces in which every factor is smooth (BFI I §§11–14,
"Special case I–IV") are different: there the 2 has to sit on a smooth variable, and its
inverse returns inside the exponentials (`e(−h·\overline{2n}/q)`), or a parity condition has
to be carried through Poisson summation and the Kloosterman bounds. Whether that costs
anything is not settled by anything opened here. The main term and the Siegel–Walfisz input
change trivially (the density of `{2p}` in a class prime to an odd `q`).

**A uniform-class theorem.** Maynard III Theorem 1.2 needs `a ≡ b (mod q₁q₂)` with `b`
independent of `q₃`. The class `−2̄ (mod q₁q₂q₃)` reduces to `−2̄ (mod q₁q₂)`, which depends
only on `q₁q₂`, so **the residue condition of Theorem 1.2 is met**. But:
- its level is `x^{1/2+δ}` with `δ < 1/1000`, at most `x^{0.501}`, far below what §58.3 needs;
- it is stated with absolute values over moduli `q₁q₂q₃` with `Q₂, Q₃` in narrow ranges, and
  whether Iwaniec's linear-sieve weights can be split in that shape is not stated in any
  opened source.

Theorem 1.1 allows every class but has the error `δπ(x)`; Theorem 1.3 concerns a minorant.
Neither gives a sieve remainder for `{2p + 1}`.

**Conclusion of WS2: not determinable from opened sources.** No opened theorem covers `E(θ)`
above level ½ with well-factorable weights. The route most likely to work is BFI I's
argument for the sequence `{2p}` in the fixed class `−1`, at level `x^{4/7−ε}`. Its bilinear
pieces appear to carry over, but its all-smooth pieces would need to be checked. That is a
statement about where the difficulty lies, not a proof, and it does not reconstruct the
Friedlander–Iwaniec argument.

### §58.3 The margin at three levels (WS3)

**Model.** `tools/chen_exponent/frontier.py` now has three-level versions of its exact and grid
margins (`exact_margin_lv_iv`, `grid_margin_lv_iv`), and `run_levels103.py` produces every
number below. The margin, in the units of `chenMarginGen` (full budget `1/200`), is

`M = f₀(θ₁/α) − ½∫_α^β F₀((θ₂ − t)/α) dt/t − (α/θ₃)(½δ₁ + δ₂)`,

with `θᵢ = (level) − 1/1000` for the lower sieve on `S₁`, the upper sieve on the `S₂` pieces,
and the upper sieve on the switched sums. The grid margin replaces `δ₁, δ₂` by the per-column
grid sums of `switchedWGen_le_gridCol`, with the cover threshold `T_c = 201/200`. The bracket
uses `margin_interval`'s general enclosures, so no simple branch of `f₀` or `F₀` is assumed.

- For `θ₃ ⩽ 1/2` the switched coefficient `α/θ₃` is the Lean pipeline's `6αF₀(6θ₃)`. For
  `θ₃ > 1/2` it assumes the switched sequence is sifted at `z = x^{θ₃/3}` rather than
  `x^{1/6}` (**our analysis, not from a source**; the Lean switched theorem has
  `1/10 ⩽ α ⩽ 1/6` and sifts at `x^{1/6}`).
- **Regression:** Brief 96's (R4) and (R3) at levels `0.571` are reproduced, `0.0009626` and
  `0.006213`.
- **Labels:** margins are **rigorous by interval computation** (outward rounding, monotone
  Riemann enclosures, exact rational grids). The choices of `β` and the `α` scan are
  **evidence**. Nothing is checked by Lean, and every level above ½ is a **hypothesis**: §58.1
  found no opened theorem giving it for `{2p + 1}`.

**At `α = 3/11`** (best `β` is the bottom of its range, `β = α`, so the `T₁` grid is empty):

| Levels `(θ₁, θ₂, θ₃) + 1/1000` | exact densities | grid 1/400 | grid 1/800 | grid 1/1600 |
|---|---|---|---|---|
| `(4/7, 4/7, 1/2)` | `⩾ 0.000215` | `⩾ −0.00447` | `⩾ −0.00325` | `⩾ −0.00265` |
| `(4/7, 4/7, 4/7)` | `⩾ 0.00543` | `⩾ 0.00133` | `⩾ 0.00240` | `⩾ 0.00293` |
| `(3/5, 3/5, 1/2)` | `⩾ 0.0399` | `⩾ 0.0353` | `⩾ 0.0365` | `⩾ 0.0371` |

The grid sum `D₁` is `⩽ 0.08483`, `0.08260` and `0.08149` at the three resolutions. The grid
overshoot costs between 0.0028 and 0.0049 at `α = 3/11`.

The negative entries are lower bounds, not proofs of failure. In the `(4/7, 4/7, 1/2)` row,
though, the exact margin is only 0.000215, which is less than the grid overshoot at every
resolution tested.

**Largest `α`** (`α = p/q` with `q ⩽ 120` in `[1/8, 3/10]`, `β` a multiple of `1/500` or the
bottom of its range; the search is evidence, the margin at the point found is rigorous):

| Levels | exact, full budget | exact, positive | grid 1/400, full budget | grid 1/400, positive |
|---|---|---|---|---|
| `(4/7, 4/7, 1/2)` | `17/63 ≈ 0.2698` (`⩾ 0.00568`) | `31/114 ≈ 0.2719` (`⩾ 0.00176`) | `27/101 ≈ 0.2673` (`⩾ 0.00511`) | `10/37 ≈ 0.2703` (`⩾ 0.0000272`) |
| `(4/7, 4/7, 4/7)` | `3/11 ≈ 0.2727` (`⩾ 0.00543`) | `11/40 = 0.275` (`⩾ 0.000549`) | `13/48 ≈ 0.2708` (`⩾ 0.00515`) | `3/11` (`⩾ 0.00133`) |
| `(3/5, 3/5, 1/2)` | `30/103 ≈ 0.2913` (`⩾ 0.00557`) | `32/109 ≈ 0.2936` (`⩾ 0.000345`) | `20/69 ≈ 0.2899` (`⩾ 0.00520`) | `26/89 ≈ 0.2921` (`⩾ 0.000358`) |

**Does `3/11` survive grid densities?**
- **At `(4/7, 4/7, 1/2)`: no.** Brief 96's barely positive margin (0.00096 at level 0.571) is
  0.000215 at `4/7 − 1/1000`, and the grid overshoot is larger than that at every resolution
  down to 1/1600. Even the exact margin is far below the full budget.
- **The switched level it needs** with `θ₁ = θ₂ = 4/7 − 1/1000` (bisection to 1/1000;
  rigorous margin at the level found):

  | Densities | positive margin | full budget |
  |---|---|---|
  | exact | `1/2` (`⩾ 0.000215`) | `0.566` (`⩾ 0.00508`) |
  | grid 1/1600 | `0.532` (`⩾ 0.0000383`) | `0.604` (`⩾ 0.00504`) |
  | grid 1/400 | `0.554` (`⩾ 0.0000535`) | `0.629` (`⩾ 0.00505`) |

- **Is that switched level available?** The switched sum sieves `(p₁p₂p₃ − 1)/2`, and
  `d ∣ (m − 1)/2` means `m ≡ 1 (mod 2d)`, a **fixed integer class** (§51.4, our analysis). So
  the class problem of §58.1 does not arise there. What is needed instead is a level above ½
  for products of three primes, with linear-sieve weights. Two opened statements are of that
  kind. Both are for a fixed `a` and both require every factor in `[x^{1/4}, x^{3/7+ε}]`:
  - Maynard I, Proposition 7.4 (p. 14), for the moduli of his Theorem 1.1, up to `x^{11/21}`;
  - Lichtman (2022), Proposition 5.4 (p. 9), for quadrilinear moduli up to `x^{17/32}`.

  At `α = 3/11`, our analysis gives the following:
  - the switched triples have `p₁ ⩾ x^{3/11} > x^{1/4}`, but the largest factor reaches
    `x^{5/11} > x^{3/7}`;
  - neither proposition is stated for linear-sieve weights;
  - `11/21 ≈ 0.524` and `17/32 ≈ 0.531` are both below the 0.532 that the 1/1600 grid needs.

  So no opened theorem supplies it.
- **At `(4/7, 4/7, 4/7)`** the grid margin is positive but below the full budget: 0.00293 at
  1/1600, which would give `K_α/K ≈ 0.59` under Brief 100's `η` split. That needs a switched
  level of `4/7`, which is not available (above).
- **At `(3/5, 3/5, 1/2)`** `3/11` survives with a wide margin (`⩾ 0.037` at 1/1600) and the
  switched sums at ½. But level `3/5` is known only for triply well-factorable weights
  (Maynard II, Theorem 1.1); for linear-sieve weights the opened values are `7/12` (Maynard II,
  Theorem 1.2, upper weights only) and up to `66/107` depending on the moduli (Lichtman 2023,
  Proposition 6.6). All of these are for a fixed integer class.

**Conclusion of WS3.** With Chen's weights as the project formalises them and grid densities,
`3/11` is **not** reached at levels `(4/7, 4/7, 1/2)`. It is reached with a positive (not full)
budget if the switched sums also have level `4/7`, and comfortably at `(3/5, 3/5, 1/2)`. None
of those inputs exists for `{2p + 1}` in an opened source.

At `(4/7, 4/7, 1/2)` the best exponents are:
- with grid densities at 1/400: `α ≈ 0.267` (`27/101`) with the full budget, and `≈ 0.270`
  (`10/37`) with any positive budget;
- with exact densities: `17/63 ≈ 0.270` and `31/114 ≈ 0.272`.

### §58.4 What the route would cost (WS4)

The sizes below are **our analysis, not from a source**, in units of past briefs: the linear
sieve took six (Briefs 77–82), Siegel–Walfisz seven (Briefs 84–90), the Bombieri–Vinogradov
arc about ten (Briefs 61–70), and the exponent work from `1/8` to `13/96` six (Briefs 97–102).

| Piece | What it is | Size (briefs) | Needs a level parameter? |
|---|---|---|---|
| 1. Well-factorable linear sieve | Iwaniec's modified weights `λ̃^±` (Acta Arith. 37, 1980, not opened; described by Maynard II p. 3 and Lichtman 2023 p. 28) and the error term in well-factorable form | 3–5, on top of the existing `linearSieve_proved` | the sieve level `D = x^θ` is already a parameter of the linear sieve; the well-factorable decomposition is new |
| 2. The distribution theorem for `{2p + 1}` | A BFI I Theorem 10 analogue for `{2p}` in the class `−1` (§58.2): Heath-Brown's identity, the dispersion method, Poisson summation, the bilinear ranges and the all-smooth special cases (BFI I is 49 pages) | 15–30, **excluding** piece 3, and only if the class question of §58.2 resolves favourably | new; it replaces the level-½ Bombieri–Vinogradov input for `S₁` and `S₂` |
| 3. The Kloosterman input | Deshouillers–Iwaniec bounds for sums of Kloosterman sums (BFI I Lemma 1, p. 210), from the Kuznetsov trace formula | see the gate below | — |
| 4. Margin and grids at the new levels | A three-level margin, `θ₃` switched level, finer grids, and a new cover for `α > 1/6` | 2–3 | **yes**: `ChenParamsGen` fixes `θ = 499/1000`; the switched theorem has `1/10 ⩽ α ⩽ 1/6` and sifts at `x^{1/6}` |
| 5. Assembly | Reusing `chenCountGen_lower_of`, whose constant is `(c/(1/100))·K` for the proved margin `c` | 1 | the sieve and switched inputs must take the new levels |

**Which pieces need a level parameter added (our analysis).**
- `ChenParamsGen.lean`, `ChenMainTermsGen.lean` and `ChenSmallTermGen.lean` take `θ` fixed at
  `499/1000`. A separate `θ₁` (lower sieve) and `θ₂` (upper sieve on `S₂`) would be needed.
- The switched side (`SwitchedDistributionGen`, `SwitchedMassGen`, `SwitchedBVGen`,
  `SwitchedSieveGen`) runs at level ½ from Siegel–Walfisz. It is restricted to
  `1/10 ⩽ α ⩽ 1/6` and sifts at `x^{1/6}`. `α = 3/11` is outside that range.
- §58.3 shows that at `(4/7, 4/7, 1/2)` the margin at `3/11` is below the grid overshoot, so the
  switched sums would also need a level above ½ (about 0.53 for a positive budget at 1/1600).
  That is a further distribution theorem, for products of three primes in the fixed class
  `1 (mod 2d)` (§58.3), not counted in the table.

**The hard gate.** Every opened proof of a level above ½ with well-factorable weights uses the
Deshouillers–Iwaniec bounds for sums of Kloosterman sums:
- BFI I, Lemma 1 (p. 210);
- Maynard I, §3.1 (p. 5);
- Maynard II, §2 (p. 4);
- Lichtman (2023), §2 and Theorem 1.8 (pp. 4–6).

Those bounds come from the spectral theory of automorphic forms (the Kuznetsov trace formula
on `Γ₀(q)`). The pinned mathlib has none of it: no Maass forms, no Kuznetsov formula and no
spectral large sieve. It would be a project of its own, larger than any arc so far.

The one opened route that avoids spectral theory is Maynard III. It uses Zhang's method and
the Weil and Deligne bounds (pp. 2, 5–7), but it stops at level `x^{1/2+δ}` with `δ < 1/1000`
for the primes. The Deligne bounds are themselves far beyond mathlib.

So **the route to `3/11` needs Deshouillers–Iwaniec**, which is beyond mathlib. Whether to start
it is Alby's decision.

***Opera de Cribro* (Friedlander–Iwaniec, AMS Colloquium Publications 57, 2010): what to
obtain.** These sections are pointed to by the opened sources; their page numbers are not known
here.
- **§25.6**, which Tao's comment of 10 July 2019 (Brief 96, §51.1) says allows `z` as large as
  `x^{3/11}`: the mechanism for `3/11`.
- **Theorem 25.11**, which GLSU (J. Number Theory 208 (2020), p. 408; Brief 92) cite for the
  `3/11` statement. Read it with the rest of Chapter 25 (Chen's theorem).
- **§12.4** (Lichtman 2023, p. 28) and **Chapter 12.7** (Maynard II, p. 22): the precise
  definition of Iwaniec's well-factorable linear-sieve weights, for piece 1.
- **Theorem 6.12** (Maynard II, p. 7; Lichtman 2023, p. 10): the fundamental lemma as these
  papers use it, and **Lemma 12.1** (Maynard III, p. 12).
- Whatever distribution theorem §25.6 relies on, and especially how it handles the class
  `−2̄`, or the sequence `{2p}`, at a level above ½. This is the open question of §58.2.

## §59 Brief 104: the `3/11` route from first principles, design (records and one definitions file)

This section is the design for both jobs of the `3/11` route that Alby decided to build from
first principles: Job 1, the chain conditional on one explicit distribution hypothesis `H`, and
Job 2, the proof of `H`. **No Lean theorem is added.** The only Lean change is
`WellFactorableHyp.lean`, which contains definitions only and registers `H` as an open
obligation. Statements about sources cite the opened page; everything else is labelled
**our analysis, not from a source**. Nothing here claims that `H` holds, that the class
reduction of §59.4 works, or anything about `3/11` beyond what is computed and labelled.

**Conclusion.** Iwaniec's Theorem 1 (1980, p. 309), now opened, gives the linear sieve with a
remainder that is a sum of at most `exp(8ε^{−3})` bilinear forms over `m < M`, `n < N`, `MN = D`,
for every `z ⩽ D^{1/2}` (§59.0). At `α = 3/11` the best `β` is `α` itself, which empties `S₂`, so
only the **lower** sieve on `{2p + 1}` needs a level above ½: `289/500` on the Lean grid at
resolution `1/400` (`577/1000` at `1/800`, `23/40` with exact densities), while the switched sums
stay at ½ (§59.1, interval computation; the searches are evidence). That level lies above BFI's
`4/7` and below Maynard's and Lichtman's `7/12`, `10/17`, `3/5`, all proved for fixed classes
only. Apart from the level, every side condition of the chain at `(3/11, 3/11)` is a mechanical
generalisation (§59.2). `H` is registered, open, as `wellFactorableLevel_obligation`
(`WellFactorableHyp.lean`, definitions only, §59.3). By our analysis the class `−2̄` becomes a
fixed numerator at modulus `2q`, `S(2̄m, n; q) = (−1)^m S(m, 2n; 2q)`, but whether the spectral
bounds accept the result is **not settled** (§59.4). Job 2 needs Kloosterman sums, the Weil bound
and the Kuznetsov–Deshouillers–Iwaniec theory, none in mathlib: roughly 35–80 briefs with very
high uncertainty, and no partial discharge reaches `289/500` (§59.5). Job 1, the chain conditional
on `H`, is about five briefs, 105–109 (§59.6). Nothing here is evidence toward the Sophie Germain
conjecture, and `3/11` is not reached.

### §59.0 Iwaniec 1980 (WS0)

**Reference.** H. Iwaniec, *A new form of the error term in the linear sieve*, Acta Arithmetica
37 (1980), 307–320, received 28.12.1977, revised 31.03.1980. Open copy: the ICM digital
archive, `https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf` (a scan with no text layer,
8 PDF pages of two journal pages each, pp. 306–321). It was downloaded into the gitignored
`tmp/sources/`, rendered to page images, and read in full, pp. 307–320, on 2026-12-25. It is
not committed. Page numbers below are the printed ones. This replaces the secondary
description recorded in §58.1 under "Not opened".

**Setting (§1, pp. 307–308).** A finite sequence `𝒜`, a set of primes `𝒫`,
`P(z) = ∏_{p < z, p ∈ 𝒫} p`, `S(𝒜, 𝒫, z)` the number of elements with no prime factor
`p < z` in `𝒫`, and `|𝒜_d| = (ω(d)/d)X + r(𝒜, d)` for squarefree `d | P(z)`, with `ω`
multiplicative and `0 ⩽ ω(p) < p`. Two hypotheses, for all `z > w ⩾ 2` with constants
`K, L > 1`:
- (1) `∏_{w ⩽ p < z, p ∈ 𝒫} (1 − ω(p)/p)^{−1} ⩽ (log z/log w)^κ (1 + K/log w)` (the dimension
  condition; the linear case is `κ = 1`);
- (2) `Σ_{w ⩽ p < z, p ∈ 𝒫} Σ_{α ⩾ 2} ω(p^α)/p^α ⩽ L/log 3w`.

The classical form (3)–(4) has the remainder (5) `R(𝒜, D) = Σ_{d < D, d | P(z)} |r(𝒜, d)|`, in
which every error term appears in absolute value, so "there cannot be any cancellation of the
errors" (p. 308). `F`, `f` are the Jurkat–Richert functions [6]: `sF(s) = 2e^C` on `0 < s ⩽ 3`,
`sf(s) = 0` on `0 < s ⩽ 2`, `(sF(s))' = f(s − 1)` for `s > 3`, `(sf(s))' = F(s − 1)` for `s > 2`
(p. 309).

**Theorem 1 (p. 309), paraphrased.**
- *Hypotheses:* `0 < ε < 1/3`, `M > 1`, `N > 1`, `D = MN`, (1) and (2) (at `κ = 1`).
- *Conclusion,* for all `2 ⩽ z ⩽ D^{1/2}`, with `s = log D/log z`:
  - (7) `S(𝒜, 𝒫, z) ⩽ V(z)X{F(s) + E(ε, D, K, L)} + R⁺(𝒜, M, N)`;
  - (8) `S(𝒜, 𝒫, z) ⩾ V(z)X{f(s) − E(ε, D, K, L)} − R⁻(𝒜, M, N)`;
  - `E(ε, D, K, L) ≪ ε + ε^{−8}e^{K+L}(log D)^{−1/3}`, with absolute implied constants.
- *The remainder* (9): for `ν = ±`,
  `R^ν(𝒜, M, N) = Σ_{l < exp(8ε^{−3})} Σ_{m < M, m | P(z)} Σ_{n < N, n | P(z)} a^ν_{m,l} b^ν_{n,l} r(𝒜, mn)`.
  The coefficients depend at most on `M`, `N` and `ε`, and are bounded by 1 in absolute value.
  **Note the `l`-sum,** which the brief's summary omits: `R^ν` is a sum of at most
  `exp(8ε^{−3})` bilinear forms, a number depending only on `ε`.
- *Remark in the theorem:* (7) and (8) remain true if `m` and `n` in the remainder are
  constrained by `mn | P(z)`.
- *Both bounds hold for `z ⩽ D^{1/2}`.* The upper bound is in fact proved for `z ⩽ D` before the
  reduction (p. 312), but Theorem 1 states the common range.

**The applications stated** (p. 310; "the proofs will appear elsewhere"): Theorem 2, that an
irreducible `an² + bn + c` with `a > 0`, `c` odd has infinitely many values with at most two
prime factors; Theorem 3, a Brun–Titchmarsh bound `π(x; q, a) < (2 + ε)x/(φ(q) log D(x, q))`
with `D(x, q)` explicit in three ranges of `q`, and conditional improvements under the
Lindelöf and Hooley conjectures. Pp. 309–310 also list the methods for treating `R^ν`:
Fourier expansion of `r(𝒜, mn)` with Cauchy–Schwarz, Perron's formula with mean-value or
Halász–Montgomery–Huxley estimates, and Linnik's dispersion method.

**Structure of the proof, as read.**
1. *Theorem 4 (p. 311)* is the sharper statement. For `R ⩾ 1`, `0 < ε < 3^{−R}`, `D ⩾ 2` it
   bounds Rosser-type sums `W^±_R(𝒜, 𝒫, z)` (p. 310: `S(𝒜, 𝒫, z)` plus or minus sums of
   `S(𝒜_{p₁⋯p_k}, 𝒫, p_k)` over primes satisfying the conditions `(w^±)`), with two
   remainders: `R^ν_1 = Σ_{d < D^ε, d | P(D^{ε²})} φ^ν_d(D^ε) r(𝒜, d)` and
   `R^ν = Σ_{(D₁,…,D_r) ∈ 𝒟^ν} Σ_{d < D^ε} λ^ν_d(ε, D₁, …, D_r) H_d(…)`, where `H_d` sums
   `r(𝒜, dp₁⋯p_r)` over primes `D_i ⩽ p_i < D_i^{1+η}`. The `D_i` run over the geometric grid
   `𝒢 = {D^{ε²(1+η)^n}}`, `η = ε⁹`, and `𝒟^±` are the admissible sequences, with
   `|𝒟^ν| < exp(8ε^{−3})` (p. 311).
2. *§2 (pp. 311–312), Theorem 1 from Theorem 4.* Lemma 1 (p. 312): every admissible sequence
   splits into two admissible subsequences with products `⩽ M` and `⩽ N` (induction on `r`,
   using `D₁⋯D_{r−1}D_r² ⩽ D`). This turns each `R^ν` term into a bilinear form. The lower
   bound is extended to all `z ⩽ D^{1/2}` by Buchstab's identity, with the subtracted terms
   `S(𝒜_p, 𝒫, D^{1/4})` bounded by Rosser's upper-bound sieve with weights `φ⁺_d`, `|φ⁺_d| ⩽ 1`,
   supported on `d < D^{1/4}` (the exponent in the text is partly cut off in the scan; the
   displayed sum runs over `d < D^{1/4}`). Its remainder is again bilinear: `p` and `d` are the
   two variables when `N ⩾ D^{1/4}`, and `pd` is one variable otherwise (p. 312).
3. *§3 (pp. 313–314), main lemmas from Iwaniec's "Rosser's sieve", Acta Arith. 36 (1980)
   171–202 [5].* Rosser's weights `μ^±_d` (the admissibility conditions `p₁⋯p_{2l}p³_{2l+1} < D`
   and `p₁⋯p_{2l−1}p³_{2l} < D`); Lemma 2 = Lemma 1 of [5], the identities
   `W^±(𝒜, 𝒫, z) = Σ_{d | P(z)} μ^±_d |𝒜_d|`; Lemma 3 = Lemmas 18 and 20 of [5], the main
   terms `M^±(D, 𝒫, z) = Σ μ^±_d ω(d)/d` within `V(z){F(s) + O(e^{√K−s}(log D)^{−1/3})}` and
   `V(z){f(s) − …}` for `z ⩽ D`, `z ⩽ D^{1/2}`. Remark 1 cites Iwaniec 1971 [4] for the exponent
   `−1` in place of `−1/3` and for `Σ_{d < D} |μ^±_d| ≪ D(log D)^{−2}`. Remark 2: for `z < D^{1/2}`
   every `d` in the support of `μ^±` factors as `d = d₁d₂`, `d₁ < M`, `d₂ < N`, for any `MN = D`;
   p. 314 compares Selberg's `λ_d = Σ_{[d₁,d₂]=d} ρ_{d₁}ρ_{d₂}` and credits Motohashi [7].
4. *Lemma 4 (p. 316):* the fundamental lemma at level `D^ε` (Halberstam–Richert [2]), with
   `φ^±_1 = 1`, `|φ^±_d| ⩽ 1`, `φ^±_d = 0` for `d ⩾ D^ε`, and main term `V(u)(1 + O(…))`.
5. *§4 (pp. 314–317), the remainders.* For `z < D^{−1/log ε}` reduce to `z₁ = D^{−1/log ε}`. For
   `D^{−1/log ε} ⩽ z < D^{1/2}` set `u = D^{ε²}`, sift `𝒜` first by the primes below `u` (Lemma 4),
   then apply Lemma 2 to the rest, with every prime above `u` placed in its interval
   `[D_i, D_i^{1+η})`; the admissibility is decided on the interval endpoints, which is what makes
   the remainder bilinear. This gives (23)–(24) with main terms `Λ^±` (25)–(26).
6. *§5 (pp. 317–320), the main terms.* `Λ^± = M^±(D^ε, 𝒫, u)·L^±(ε, D, P(z)) + O(EV(z))` (29),
   and `L^+` is compared with `M^+(D, 𝒫̃, z)` by sorting the moduli into four classes (p. 318):
   `A`, not squarefree; `B`, two prime factors in one interval; `C` and `D`, near the
   admissibility boundary. The estimates (31)–(33) give `O(ε³ + ε^{−6}K³e^L(log D)^{−1})`, and
   Lemma 3 finishes (27), the upper main term; (28) "much the same".

**Earlier results used.** Rosser's sieve as developed in [5] (Lemmas 1, 18, 20), the fundamental
lemma [2], the Jurkat–Richert functions [6], Buchstab's identity, and [4] in Remark 1.

**How the project's linear sieve relates** (our analysis, not from a source). The project
proved `linearSieve_obligation` in Briefs 77–82 by Rosser's weights at `β = 2`, following
Kumchev–Tolev and Bombieri–Jurkat–Sinnott (`RosserWeights.lean`, `LinearSieveMain.lean`,
`LinearSieveProof.lean`):
- *Reusable as they stand:* the weights `rosserLam` and the sandwich `rosserUpper_sandwich`,
  `rosserLower_sandwich` (Iwaniec's Lemma 2 in sandwich form); the signed identity
  `sum_lam_divSum`, `Σ λ(S)A_{∏S} = X·G + Σ λ(S) r_S`, which already keeps the remainder signed;
  the main terms `rosserG_upper_le`, `rosserG_lower_ge` (`G⁺ ⩽ V(z)(𝔽(s) + 29600ε)` for `s ⩾ 1`,
  `G⁻ ⩾ V(z)(𝕗(s) − 29600ε)` for `s ⩾ 2`: Iwaniec's Lemma 3 with other constants); the
  fundamental lemma (`FundamentalLemma.lean`, Iwaniec's Lemma 4); `𝔽 = 2e^γ·sieveF0`,
  `𝕗 = 2e^γ·sieveSmallF0`; the small-prime removal E1 of `LinearSieveProof.lean`.
- *What the project's statements consume:* `rosserRem`, the **absolute** sum
  `Σ_{S ⊆ P, ∏S < D} |r_S|`, and Axiom 3 in `LinearSieveHyp` as `Σ |sieveRemainder| ⩽ X/(log X)^A`.
  That is the classical (5), which cannot go above level ½ for `{2p + 1}` with the project's
  inputs.
- *What a bilinear-remainder version needs:* (i) Iwaniec's interval weights: primes above
  `u = D^{ε²}` grouped into the intervals of `𝒢`, with admissibility decided on the endpoints;
  (ii) Lemma 1, the splitting of an admissible sequence into products `⩽ M` and `⩽ N`; (iii) the
  main-term comparison of §5 (classes `A`–`D`), showing that the interval weights cost `O(ε)`;
  (iv) the Buchstab step that extends the lower bound to `z ⩽ D^{1/2}`; (v) a conclusion in the
  form `LinearSieveConcl` with a bilinear remainder hypothesis in place of Axiom 3. The project's
  `G±` bounds could replace Lemma 3, and its fundamental lemma Lemma 4, so the new work is
  (i)–(iv). Size: 3–5 briefs, as in §58.4 (refined in §59.6).

### §59.1 Choosing `H`: the minimal sieve level (WS1)

**Model.** `tools/chen_exponent/run_levels104.py`, on `frontier.py`'s three-level margins
(§58.3), at `α = 3/11` with the switched sums at `θ₃ = 499/1000` (level ½, which
Siegel–Walfisz covers). A level `L` is evaluated at `θ = L − 1/1000`, the `ε` of the hypothesis.
Margins are in the units of `chenMarginGen`, full budget `1/200`. Every margin written `⩾` is
**rigorous by interval computation** (a lower bound); the bisections, the `β` choices and the
values on the failing side are **evidence** (floating point). Nothing is checked by Lean, and
every level above ½ is a **hypothesis**.

**`β = α` is optimal, re-checked.** At every level tested the best admissible `β` is the bottom
of its range, `β = α = 3/11` (the numerology `α + 3β ⩾ 201/200` holds there, `12/11`). With
`β = α`, `y = z` and **the sum `S₂ = Σ_{z ⩽ p < y} S(𝒜_p, z)` is empty**, and so is the switched
set `T₀` (`z ⩽ p₁ < y`). The margin is then `f₀(θ_lower/α) − (α/θ₃)·D₁`, where `D₁` is the `T₁`
density (or its grid sum). The upper sieve on `{2p + 1}` is not used at all; the switched sums
use the upper sieve on their own sequence at level ½. *(Our analysis, from the margin's form.)*

**1. The common level** (both sieves at `θ*`, switched sums at ½):

| densities | full budget `1/200` | margin at `θ*` | positive budget | margin at `θ*` |
|---|---|---|---|---|
| grid `1/400` | `θ* = 289/500 = 0.578` | `⩾ 0.00537` | `23/40 = 0.575` | `⩾ 0.00093` |
| grid `1/800` | `577/1000 = 0.577` | `⩾ 0.00512` | `287/500 = 0.574` | `⩾ 0.00065` |
| exact | `23/40 = 0.575` | `⩾ 0.00562` | `143/250 = 0.572` | `⩾ 0.00109` |

At the level `1/1000` below each endpoint the best float margin misses the target (evidence:
for example `0.00390 < 0.005` at `577/1000` on the `1/400` grid, and `−0.00057` at `287/500`).
The scan at grid `1/400` (evidence) is monotone:

| level | 0.560 | 0.565 | 0.570 | 0.575 | 0.580 | 0.585 | 0.590 | 0.595 | 0.600 | 0.605 |
|---|---|---|---|---|---|---|---|---|---|---|
| margin | −0.0227 | −0.0146 | −0.0067 | 0.0009 | 0.0083 | 0.0154 | 0.0222 | 0.0289 | 0.0353 | 0.0414 |

**2. The Pareto frontier of `(θ_lower, θ_upper)`** (switched sums at ½, grid `1/400`). For every
lower level from `0.580` to `0.620` the least upper level is `0.547`, and for lower levels up to
`0.575` no upper level up to `0.700` reaches the full budget (`0.575` reaches a positive budget,
`⩾ 0.00093`). The value `0.547` is not a margin constraint: it is the admissibility bound
`β ⩽ θ_upper − α` of `frontier.py` at `β = α`, i.e. `θ_upper ⩾ 6/11 + 1/1000`, which the `S₂`
pieces need only when `S₂` is not empty. *(Our analysis.)* So the frontier is degenerate: **only
the lower-sieve level matters**, and the requirement is `θ_lower ⩾ 289/500` (grid `1/400`) or
`577/1000` (grid `1/800`).

**3. Robustness.**
- At `θ* = 289/500`, `α = 3/11 − 1/1000` (with `β = α`): margin `⩾ 0.00713` (grid `1/400`),
  `⩾ 0.01188` (exact). At `10/17`: `⩾ 0.02144` and `⩾ 0.02618`.
- The largest `α = p/q` (`q ⩽ 120`, evidence) with the margin then verified rigorously:

| level (both sieves) | densities | full budget | positive budget |
|---|---|---|---|
| `10/17 ≈ 0.5882` | grid `1/400` | `25/89 ≈ 0.2809` (`⩾ 0.00544`) | `19/67 ≈ 0.2836` (`⩾ 0.00016`) |
| `10/17` | exact | `28/99 ≈ 0.2828` (`⩾ 0.00562`) | `33/116 ≈ 0.2845` (`⩾ 0.00215`) |
| `3/5` | grid `1/400` | `20/69 ≈ 0.2899` (`⩾ 0.00520`) | `26/89 ≈ 0.2921` (`⩾ 0.00036`) |
| `3/5` | exact | `30/103 ≈ 0.2913` (`⩾ 0.00557`) | `32/109 ≈ 0.2936` (`⩾ 0.00034`) |

In every case `β = α` again.

**Conclusion of WS1.** The recommended hypothesis is `H` at **`θ_lower = 289/500`** for the
lower linear sieve on `{2p + 1}` at sifting level `x^{3/11}` (`s = θ/α ≈ 2.116`), with the full
budget on the grid of resolution `1/400` already used in Lean (`577/1000` if a `1/800` grid is
built), and **no hypothesis for the upper sieve**, since `β = α` empties `S₂`. The switched sums
stay at level ½. Against the levels the sources reach **for fixed classes** (§58.1): `4/7 ≈ 0.571`
(BFI I Theorem 10) is **below** `θ*` (the margin there is negative on every grid, as in §58.3);
`7/12 ≈ 0.583` (Maynard II Theorem 1.2) is above `θ*`, but for the **upper** weights only, which
this design does not use; `10/17 ≈ 0.588` and `3/5` are above `θ*`, with room for
`α ≈ 0.281` and `0.290`. So the needed level lies strictly between BFI's `4/7` and the levels of
Maynard and Lichtman, and it is needed for the **lower** linear-sieve weights.

### §59.2 The chain's side conditions at `α = β = 3/11` (WS2)

Every side condition of the general chain (Briefs 97–102: `ChenParamsGen`, `ChenMainTermsGen`,
`ChenSmallTermGen`, `SwitchedDistributionGen`, `SwitchedMassGen`, `SwitchedBVGen`,
`SwitchedSieveGen`, `ChenAssemblyGen`, `ChenNumericsGen`, and the core `ChenWeight`), checked at
`(α, β) = (3/11, 3/11)` with the levels of §59.1 (lower sieve `θ = 289/500 − 1/1000`, switched
sums `499/1000`). The Lean statements read; the classification is **our analysis, not from a
source**. Classes: **A**, an artefact of the parameters chosen, removable by a mechanical
generalisation; **R**, a real limit of the argument at this `α`; **C**, a combinatorial limit in
`ChenWeight.lean`.

| condition | where it is used | at `(3/11, 3/11)` | class |
|---|---|---|---|
| `2 ⩽ θ/α ⩽ 6` with `θ = 499/1000` fixed | `chenMainGen_lower` (the lower sieve on `{2p+1}` at level `x^{0.499}`, `f₀` on `[2, 6]`) | **fails**: `0.499/(3/11) ≈ 1.83 < 2`, so `f(s) = 0` and level ½ gives nothing | **R at level ½**; removed only by `H` and the well-factorable sieve, with `θ` a parameter: at `θ = 0.577`, `s ≈ 2.116` ✓ |
| `α ⩽ 1/6` | `V1_ratio_tendsto_gen` (`V₁(x^{1/6})/V₁(x^α) → 6α`), hence `switched_upper_normalisedGen`, `switchedSumGen_upper`, `dyadicWeightedGen_ge_quant`, `chenCountGen_lower_of` | **fails** (`3/11 > 1/6`) | **A**: the limit `6α` holds for every `α > 0` by Mertens; only the lemma `V1_ratio_tendsto` is stated for `a ⩽ b`. The switched sieve itself sifts at `x^{1/6}` independently of `α` |
| `α < β` (strict) | `chenSmallGen_upper` (Riemann pieces of `S₂`), `dyadicWeightedGen_ge_quant`, `chenCountGen_lower_of` | **fails** at `β = α` | **A**: at `β = α`, `zGen = yGen` and `S2Gen = 0`; a case `β = α` with `S₂ = 0` replaces the pieces |
| `α + β ⩽ 499/1000`; `ChenAdmissible.pieces`: `β ⩽ θ − α` | `chenSmallGen_upper` (each `S₂` piece needs `u = (θ − t)/α ⩾ 1`), `FuG_continuousOn` | **fails** (`6/11 > 0.499`) | **A, vacuous** at `β = α` (no `S₂`); for `β > α` it becomes `β ⩽ θ_upper − α`, a requirement on the upper level |
| `θ ⩽ 6α` (`h6`) | `chenSmallGen_upper`, assembly | holds (`6α ≈ 1.64`) | — |
| `1/10 ⩽ α` | `zGen_facts`, `correction_eventuallyGen`, `switchedDistributionGen_of_siegelWalfisz`, `switched_upperGen` | holds | — |
| `α ⩽ β`, `2/5 ⩽ α + β` | `switchedAlpha_supportGen`, `switchedDistributionGen_proved` (window convolution), `rpow_two_fifths_le_zGen_mul_yGen` | hold (`α + β = 6/11`) | — |
| `1/4 ⩽ β ⩽ 1995/6000` (and `β ⩽ 17/50`) | `switchedWGen_ge_gen`, `box_mem_zero_gen`, `box_mem_one_gen` | hold (`3/11 ≈ 0.273`) | — |
| `α ⩽ 1/5` | `box_mem_zero_gen`, `box_mem_one_gen`, `switchedWGen_ge_gen` (the lower bound `W_j ⩾ c·x/log x` from Brief 75's fixed boxes) | **fails** | **A**. For `j = 1` the box `[x^{1995/6000}, x^{1996/6000}) × [x^{1997/6000}, x^{2002/6000})` still lies in `T₁`: `α ⩽ 1/5` is used only to put the third prime above `x^α`, which holds for `α ⩽ 1/3`. For `j = 0`, `T₀` is empty at `β = α`, so `W₀ = 0`, the lower bound is false, but `T₀ = 0` and the switched bound for `j = 0` is trivial; a case split replaces it |
| `β ⩽ 1/3`, `201/200 ⩽ α + 3β` | `ChenAdmissible`, `NS_lt_zGen_mul_yGen_cubeGen` | hold (`α + 3β = 12/11`) | — |
| grid boxes `a + b ⩽ 7/10` | `switchedWGen_le_gridCol` (the third prime stays above `x^{0.3}`) | hold for the `j = 1` grid at `(3/11, 3/11)` (checked by `frontier.check_boxes` in §59.1) | — |
| switched level `0.499`, sifting at `x^{1/6}`, `u = 2.994` | `linearSieveHyp_switchedGen`, `switched_upperGen` | unchanged; the switched side stays at level ½ | — |
| core: `z ⩽ y`, `N < z·y³`, no `q² | m` for `q ∈ [z, y)` | `chenWeight2_pos_isAlmostPrime` | `z = y` ✓; `4·3/11 = 12/11 > 1` ✓ (eventually, `NS_lt_zGen_mul_yGen_cubeGen`); the square-free condition is vacuous (`[z, y)` empty), and the exceptional set `dyadicExcGen` is empty | **C: none** |
| Iwaniec's range `2 ⩽ z ⩽ D^{1/2}` | the well-factorable sieve of Job 1 | `x^{3/11} ⩽ x^{0.2885}` ✓ | — |

**No real limit at `α = 3/11` other than the level.** The switched sieve's level `x^{1/6}` and the
window convolution's ranges are not binding at `(3/11, 3/11)`: the switched distribution theorem
needs only `1/10 ⩽ α ⩽ β` and `2/5 ⩽ α + β`, and the grid's `a + b ⩽ 7/10` holds. The
combinatorial core applies with `z = y`.

**Conclusion of WS2: the generalisations Job 1 needs** (sizes are our estimates, in Lean lines):
1. *The lower sieve on `{2p + 1}` at a level parameter `θ > 1/2`*, from `H` through the
   well-factorable sieve (Job 1's main piece, §59.6).
2. *`V₁(x^{1/6})/V₁(x^α) → 6α` for `α > 1/6`*: one lemma variant of `V1_ratio_tendsto`,
   30–60 lines, and the `hα6` hypotheses dropped from the switched and assembly statements.
3. *The case `β = α`*: `S2Gen α α = 0`, `T₀ = 0`, and an assembly variant without `α < β`,
   `α + β ⩽ θ`, or the `j = 0` box: 100–200 lines.
4. *The `j = 1` lower bound for `α ⩽ 1/3`*: `box_mem_one_gen` restated with `α ⩽ 1/3`,
   about 40 lines.
5. *The numerics at `(3/11, 3/11)`*: a rigorous `f₀(θ/α)` at `s ≈ 2.116` (the branch
   `log(s − 1)/s`) and the `j = 1` grid at resolution `1/400`, which has 25 columns and 494 cells
   (`frontier.lean_lines` estimate: 350 lines).

### §59.3 `H` as a Lean statement (WS3)

New file `lean/PsiQ2/SophieGermain/LowerBound/WellFactorableHyp.lean`, **definitions only, no
theorems**, importing `AnalyticObligations.lean` (for `msRemainder` and `msLogWeightSum`):
- `WellFactorableHyp.IwaniecCoeff z M a`: `|a m| ⩽ 1` for all `m`, and `a m ≠ 0` only for
  `1 ⩽ m < M`, `m` squarefree, every prime factor odd and `< z` (that is, `m | P(z)`);
- `WellFactorableHyp.bilinearRemainder x M N a b =
  Σ_{m < M} Σ_{n < N, (m, n) = 1} a_m b_n · msRemainder x (mn)`;
- `WellFactorableHyp.splitM x μ = ⌈x^μ⌉₊`, `WellFactorableHyp.splitN x θ ε μ = ⌈x^{θ−ε−μ}⌉₊`;
- the obligation, verbatim:

```lean
def wellFactorableLevel_obligation (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ μ : ℝ, 0 < μ ∧ μ < θ - ε ∧
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ z : ℝ, z ≤ (x : ℝ) ^ ((θ - ε) / 2) →
      ∀ a b : ℕ → ℝ, IwaniecCoeff z (splitM x μ) a → IwaniecCoeff z (splitN x θ ε μ) b →
        |bilinearRemainder x (splitM x μ) (splitN x θ ε μ) a b| ≤
          C * msLogWeightSum x / Real.log x ^ A
```

**Why `r` is `msRemainder`.** Every sieve statement on `{2p + 1}` in the project uses
`sieveRemainder (seqA x) (NChen x) (msLogWeightSum x) gInst S`, and
`ChenMainTerms.sieveRemainder_seqA` proves it equal to `msRemainder x (∏ S)`: the count of
`p ∈ (x, 2x]` with `∏ S | 2p + 1`, minus `msLogWeightSum x · ∏_{q ∈ S} 1/(q − 1)`, which is
`msLogWeightSum x / φ(∏ S)` for squarefree odd `∏ S`. With `(m, n) = 1` and both squarefree with
odd prime factors below `z`, `mn` is exactly such a `∏ S` with `S ⊆ P1Gen`.

**Differences from the brief's wording, and why** (the source governs):
- *The split is chosen by the hypothesis* (`∃ μ`), not "all `M, N` with `MN ⩽ x^{θ−ε}`".
  Theorem 1 lets its user choose `M` and `N`. For every split the hypothesis would include
  `M = 2`, which leaves arbitrary bounded `b_n` at level `x^{θ−ε}`, i.e. the remainders over
  `z`-smooth moduli in absolute value. No opened theorem gives that above ½, even for a fixed
  class, so `H` would be stronger than every analogue cited for it.
- *Support `m | P(z)`, not `(mn, P(z)) = 1`.* Theorem 1 sums over `m, n | P(z)`; the brief's
  "`(mn, P(z)) = 1`" reads as a slip for this.
- *Coprime `m, n`.* Theorem 1's remark allows the constraint `mn | P(z)`, which makes `H` weaker.
- *`z ⩽ x^{(θ−ε)/2}`.* Theorem 1's `z ⩽ D^{1/2}`; also a weakening.
- *One bilinear form.* Theorem 1's `R^ν` has at most `exp(8ε^{−3})` forms (the `l`-sum); `H` for
  one form gives the sum with the constant multiplied by that number, which depends only on `ε`.
- *Error `C·X₁/(log x)^A`* with `X₁ = msLogWeightSum` (`≍ x/log x`), `C` depending on `ε, A`, in
  the style of `LinearSieveHyp`'s Axiom 3.
- *Two levels.* `H` is parameterised by `θ`. §59.1 shows that only the lower sieve needs a level
  above ½ (at `β = α`), so the chain will use `wellFactorableLevel_obligation (289/500)` once;
  a design with `β > α` would use it a second time for the upper sieve.

**Registration.** `wellFactorableLevel_obligation` ends in `_obligation`, so the obligation audit
lists it: `scripts/obligation_audit.lean` now imports the new file, and the baseline gains one
line, `HYP PsiQ2.wellFactorableLevel_obligation | kind=obligation | status=open` (additions only;
no headline changes, since no theorem assumes it). `docs/STATUS.md`'s registry has its row, marked
**open**. `AxiomAudit.lean` covers the four definitions and the obligation. The file builds.

**Docstrings** state what `H` is, its source (Iwaniec 1980, Theorem 1, p. 309), why it is
plausible (the fixed-class analogues BFI I Theorem 10, Maynard II Theorems 1.1–1.2, Lichtman 2023
Proposition 6.6), and that **no proof is known to us for the class `−2̄ (mod q)`**.

### §59.4 The class `−2̄ (mod q)` (WS4; our analysis, not from a source)

Everything in this subsection is **our analysis, not from a source**, apart from the citations of
what BFI I and Maynard II say, which repeat §58.1–§58.2. The algebraic identities were checked
numerically by `tmp/b104/scripts/kloost.py` (scratch, not committed): 12122 cases, odd
`q < 60`, `|m|, |n| ⩽ 6`, `|u| < 40`, no failure. A numerical check is not a proof; each
identity also has the short proof given.

**1. The class.** For odd `q`, `q | 2p + 1` iff `2p ≡ −1 (mod q)` iff `p ≡ −2̄ (mod q)`, and
`−2̄ ≡ (q − 1)/2 (mod q)`, since `2·(q − 1)/2 = q − 1`. Also `2̄ ≡ (q + 1)/2`.

**2. Kloosterman sums.**
- *The phase.* For every integer `u`, `e(2̄u/q) = (−1)^u · e(u/(2q))`, because
  `2̄u/q ≡ (q + 1)u/(2q) = u/2 + u/(2q) (mod 1)`. The right side is `q`-periodic in `u`, since
  replacing `u` by `u + q` multiplies both factors by `−1` (`q` odd).
- *Twisted multiplicativity at `2q`.* For odd `q`, `S(a, b; 2q) = S(a, b; 2)·S(a·2̄, b·2̄; q)`
  with `S(a, b; 2) = e((a + b)/2) = (−1)^{a+b}` (the Chinese remainder theorem on
  `x mod 2q ↔ (x mod 2, x mod q)`; the inverse of `q` mod 2 is 1).
- *Hence*, with `c = 2`: `S(2̄m, n; q) = S(2̄m, 2̄·(2n); q) = (−1)^{m+2n} S(m, 2n; 2q)`, i.e.
  **`S(2̄m, n; q) = (−1)^m · S(m, 2n; 2q)`**. Together with `S(c̄m, n; q) = S(m, c̄n; q)`, a
  Kloosterman sum carrying the class `−2̄` becomes a Kloosterman sum **to modulus `2q` with
  entries `(m, 2n)` independent of `q`, times the fixed character `(−1)^m` mod 2**. Splitting
  `m` by parity, `(−1)^m S(m, 2n; 2q)` is `S(2m′, 2n; 2q)` on even `m = 2m′` and
  `−S(m, 2n; 2q)` on odd `m`: two fixed-coefficient sums, each over a residue class of `m` mod 2.
- *The same works for any fixed dilation* `b` coprime to `q` (the class `−b̄`), with modulus
  `bq` and a character mod `b`.

**3. Where a BFI-type proof uses the fixed class**, as opened (§58.1–§58.2). In BFI I §3
(pp. 214–216) the congruence `mn ≡ a (mod qr)` is detected after Cauchy's inequality in `m`;
Poisson summation in `m` produces phases with `a` in the numerator (displayed in Maynard II's
outline, p. 4), and the resulting sums of Kloosterman sums go to the Deshouillers–Iwaniec bound
(BFI I Lemma 1, p. 210, citing Deshouillers–Iwaniec Theorem 12), whose bound grows with the
numerator (Maynard I p. 2, Maynard III p. 2). With step 2:
- the class `−2̄` enters only through phases `e(−2̄·u/qr)` (for odd `qr`), which become
  `(−1)^u e(−u/(2qr))`: a **fixed numerator** over the modulus `2qr`, times a character mod 2
  in the integer variable `u`;
- equivalently, the congruence `mn ≡ −2̄ (mod qr)` is `(2m)n ≡ −1 (mod qr)`. In the bilinear
  pieces the 2 is absorbed in the coefficient that Cauchy's inequality removes; in a smooth
  variable it becomes the condition `n ≡ 0 (mod 2)`, which Poisson summation handles together
  with the class mod `qr` by the Chinese remainder theorem, at modulus `2qr`;
- in both readings the sums fed to Deshouillers–Iwaniec would have **fixed coefficients**
  (numerator `±1` or `±2`), moduli multiplied by 2 (ranges unchanged up to a factor 2), and one
  extra congruence mod 2 on a summation variable, i.e. a sum over `Γ₀`-type levels multiplied by 2.

Whether that is the form those bounds accept **cannot be checked here**: the
Deshouillers–Iwaniec paper (Invent. Math. 70 (1982)) was not opened, so its Theorem 12's exact
hypotheses (the level, the shape of the coefficient sequences, whether a congruence on the
dual variable is allowed) are not known to us at the page.

**4. The alternative `{2p}` in the class `−1`.** The sequence is `Λ(n/2)·1_{2 | n}`, in the class
`n ≡ −1 (mod q)` for odd `q`. Heath-Brown's identity (BFI I Lemma 5, p. 211) writes `Λ` as a
combination of convolutions `μ ∗ ⋯ ∗ μ ∗ 1 ∗ ⋯ ∗ 1 ∗ log`; for `n = 2k` the 2 must be attached to
one factor of `k`:
- *bilinear (type II) ranges:* attach the 2 to the coefficient removed by Cauchy's inequality
  (`α_m`, used only through `‖α‖`, BFI I pp. 214–215); the form keeps the class `−1` and
  `|α| ⩽ 1` with support on even `m`. **Survives**, as recorded in §58.2;
- *type I ranges (a long smooth variable):* the smooth variable runs over even integers, a
  smooth sum on a progression mod 2; Poisson summation at modulus `2q` (Chinese remainder
  theorem) gives the twisted sums of step 2. **Survives in form**, subject to the
  Deshouillers–Iwaniec point above;
- *the all-smooth special cases* (BFI I §§11–14, "Special case I–IV", which the OCR of §58.1
  renders only partly): the same mechanism applies to each smooth variable, but these cases
  use the most specialised estimates of the paper, and they were not read in a reliable text.
  **Not settled.**

**Conclusion of WS4: not settled.** By our analysis, at the level of Kloosterman sums the class
`−2̄` **does** reduce to fixed-coefficient sums: `S(2̄m, n; q) = (−1)^m S(m, 2n; 2q)`, a fixed
numerator at modulus `2q` with a character mod 2, and the same mechanism carries the dilation
`{2p}` through every piece of Heath-Brown's identity. What is not settled is whether the
Deshouillers–Iwaniec theorems accept the resulting sums (modulus doubled, a congruence mod 2 on
a dual variable), and whether BFI's all-smooth special cases go through unchanged; neither can
be decided from the sources opened. No claim is made that `H` holds or that the reduction works.

### §59.5 Job 2: mathlib coverage and the dependency tree (WS5)

**Coverage at the pinned mathlib** (`lean/lake-manifest.json`, the checkout in
`lean/.lake/packages/mathlib`), by `grep` over `Mathlib/` on 2026-12-25. Present or absent is a
fact about the tree; "usable for" is our analysis.

| topic | in pinned mathlib | where | usable for Job 2? |
|---|---|---|---|
| Kloosterman sums | **absent** (no file mentions them; nor does the project, apart from docstrings) | — | must be built |
| Gauss sums | present | `NumberTheory/GaussSum.lean` (`gaussSum`, `gaussSum_mul_gaussSum_eq_card`, `gaussSum_sq`), `NumberTheory/DirichletCharacter/GaussSum.lean`, `Analysis/Fourier/ZMod.lean` | yes: the `√q` size for primitive characters is there |
| Jacobi sums | present | `NumberTheory/JacobiSum/Basic.lean` | marginal |
| Weil bound / Riemann hypothesis for curves over finite fields | **absent** (no Hasse or Weil bound; `RiemannZeta.lean` only states the classical hypothesis) | — | must be built |
| Deligne's bounds (Weil II) | **absent** | — | out of reach (below) |
| Ramanujan sums `c_q(n)` | **absent** | — | small to build |
| modular forms | present, substantial (42 files) | `NumberTheory/ModularForms/` (slash actions, `CongruenceSubgroup.Gamma0`/`Gamma1`, cusps, `q`-expansions, `Petersson.lean`, cusp-form submodule, level-one dimension formulas, `LFunction.lean`) | holomorphic theory only |
| Hecke operators | abstract only | `NumberTheory/HeckeRing/Defs.lean` (Hecke rings of a Hecke pair, Shimura ch. 3) | not as operators on forms |
| Eisenstein series | holomorphic only | `NumberTheory/ModularForms/EisensteinSeries/` | no real-analytic `E(z, s)`, no continuation |
| Maass forms | **absent** | — | must be built |
| hyperbolic Laplacian, spectral decomposition of `L²(Γ\ℍ)` | **absent**; the Laplacian is Euclidean (`Analysis/InnerProductSpace/Laplacian.lean`); spectral theorems are for matrices and continuous functional calculus | `Analysis/Matrix/Spectrum.lean`, `Analysis/CStarAlgebra/…` | must be built (the unbounded self-adjoint theory too) |
| Bessel functions | `J_a` only, defined via `₀F₁` (2026); the file's TODO lists the second kind, the differential equation, the integrals | `Analysis/SpecialFunctions/Bessel.lean` | the `J`, `K` integral transforms of Kuznetsov's formula must be built |
| Kuznetsov / Petersson trace formulas | **absent** (Petersson's *inner product* only) | — | must be built |
| large sieve | absent in mathlib; **present in the project** (the character large sieve, Briefs 50–62) | `PsiQ2/SophieGermain/LowerBound/…` | yes, for characters; not for Fourier coefficients of Maass forms |
| Selberg sieve | present (upper bound `Λ²` sieve) | `NumberTheory/SelbergSieve.lean` | marginal (the project has its own sieves) |
| Poisson summation | present | `Analysis/Fourier/PoissonSummation.lean` | yes (completion of sums) |
| Dirichlet characters, `L`-functions | present | `NumberTheory/DirichletCharacter/`, `NumberTheory/LSeries/` | already used |

**Dependency tree of Job 2** (proving `H` at `289/500` for `{2p + 1}`, i.e. for the class `−2̄`,
along the BFI I / Maynard II route of §58.2). Sizes are **our estimates in briefs**, with the
uncertainty stated; none is from a source.
1. *Combinatorial decomposition* of `Λ`: Heath-Brown's identity (BFI I Lemma 5, p. 211). The
   project has Vaughan's identity (Brief 63). **1 brief**, low uncertainty.
2. *The bilinear (type II) and type I machinery*: Cauchy's inequality, dispersion, completion by
   Poisson summation to modulus `2qr` (§59.4), the reduction to sums of Kloosterman sums, the
   well-factorable bookkeeping of the Iwaniec weights, BFI's or Maynard's case analysis.
   **6–12 briefs**, medium uncertainty (Maynard II is about 60 pages).
3. *Kloosterman sums and the Weil bound* `|S(m, n; c)| ⩽ τ(c)(m, n, c)^{1/2}c^{1/2}`: Kloosterman
   sums, twisted multiplicativity, prime powers by elementary evaluation, primes by the Riemann
   hypothesis for the curves involved (Stepanov's elementary method is the shortest route we know
   of; no source for it was opened here). **4–8 briefs**, high uncertainty.
4. *The spectral input*: Deshouillers–Iwaniec's bounds for sums of Kloosterman sums, used in
   every opened proof above level ½ (§58.2). They need the Kuznetsov trace formula for
   `Γ₀(q)`, hence Maass forms, the spectral decomposition of `L²(Γ₀(q)\ℍ)` with the continuous
   spectrum (Eisenstein series and their meromorphic continuation), the Bessel transforms, the
   large sieve for Fourier coefficients of cusp forms, and bounds for exceptional eigenvalues.
   The Deshouillers–Iwaniec paper was not opened, so this list is from the secondary descriptions
   in BFI I and Maynard I–III. **25–60 briefs**, very high uncertainty; each item is a large
   piece of analysis that mathlib does not have.
5. *Deligne's bounds* (Maynard III Proposition 5.4 uses correlations of hyper-Kloosterman sums,
   from Deligne, p. 10 of the arXiv text): **out of reach** at any size we can estimate (étale
   cohomology). A route to `289/500` would have to avoid it: BFI I's Theorem 10 (`4/7`) uses
   Deshouillers–Iwaniec but, as far as §58.2 records, not Deligne; Maynard II and Lichtman
   were not checked for this.

**Total for Job 2: roughly 35–80 briefs**, dominated by item 4, with very high uncertainty, and
conditional on the class question of §59.4, which this design leaves not settled. Note that BFI's
`4/7` is itself below the needed `289/500`; the levels above it (`7/12`, `10/17`, `3/5`) come
from Maynard II and Lichtman 2023, whose inputs would have to be checked separately.

**Partial discharges.**
- *Level `½ + δ` without spectral input.* Maynard III (arXiv:2006.08250) Theorems 1.1–1.2 treat
  residue classes uniformly at moduli `x^{1/2+δ}` for a small `δ`, avoiding the spectral theory,
  as Zhang and Polymath did (Maynard III p. 2); its outline says the propositions rely on the
  Weil bound except Proposition 5.4, which relies on Deligne (pp. 6 and 10 of the arXiv text).
  Uniformity in the class would remove the `−2̄` question, but the level is `½ + δ` with a small
  `δ`, far below `289/500`, and the margin at level ½ reaches only `α ≈ 0.135` (§56). **Not a
  partial discharge of `H` at `289/500`.**
- *The Weil bound alone* gives type II estimates with a saving only in restricted ranges (for
  example `Q^{1/2}R² < N`, Maynard III p. 5); we found no opened statement in which Weil alone
  gives a level above ½ for all the pieces of `Λ`. **None identified.**
- So **no partial discharge reaches `θ* = 289/500`**; Job 2 at that level needs the spectral
  input of item 4.

### §59.6 Job 1: roadmap to `chenCount311_lower_of (H)` (WS6)

The target is a count at factor size `X^{3/11}`, conditional on exactly one hypothesis,
`wellFactorableLevel_obligation (289/500)`, with every other input already proved in the project
(as for Brief 102's counts, which have no premises; the switched sums stay at level ½). Sizes are **our
estimates** in Lean lines, from Briefs 77–82 (the Rosser sieve, about 6,000 lines over six briefs)
and 97–102 (the general chain).

| brief | content | size | depends on |
|---|---|---|---|
| 105 | **The interval weights.** Iwaniec's grid `𝒢 = {D^{ε²(1+η)^n}}`, the boxed Rosser weights with admissibility on the interval endpoints, the sandwich and the identity (Lemma 2 in boxed form), and **Lemma 1**: every admissible sequence splits into two with products `⩽ M`, `⩽ N`; hence the remainder is a sum of at most `exp(8ε^{−3})` forms `bilinearRemainder` with `IwaniecCoeff` coefficients | 1,200–2,000 | `RosserWeights.lean` |
| 106 | **The main terms of the boxed weights** (Iwaniec §5): the comparison with the unboxed `G±` by the classes `A`–`D` of moduli, costing `O(ε³ + ε^{−6}K³e^L/log D)`, then `rosserG_upper_le`/`rosserG_lower_ge` give `V(z)(F(s) + E)` and `V(z)(f(s) − E)` for `z ⩽ D` | 1,500–2,500 | 105, `LinearSieveMain.lean` |
| 107 | **The well-factorable linear sieve**: the fundamental-lemma pre-sifting at `u = D^{ε²}` (Iwaniec §4), the Buchstab step extending the lower bound to `z ⩽ D^{1/2}`, a conclusion `WellFactorableSieveConcl` in the form of `LinearSieveConcl` with the bilinear remainder; then the instance for `{2p + 1}`: `chenMainGen_lower` at a level parameter, from `wellFactorableLevel_obligation θ` | 1,500–2,500 | 105, 106, `FundamentalLemma.lean`, `WellFactorableHyp.lean` |
| 108 | **The mechanical generalisations of §59.2**: `V₁(x^{1/6})/V₁(x^α) → 6α` for `α > 1/6`; the case `β = α` (`S₂ = 0`, `T₀ = 0`); the `j = 1` box for `α ⩽ 1/3`; the assembly without `α < β` | 300–600 | the general chain (independent of 105–107) |
| 109 | **Numerics and assembly at `(3/11, 3/11)`**: a rigorous `f₀(θ/α)` at `s ≈ 2.116`, the `j = 1` grid at resolution `1/400` (25 columns, 494 cells), the margin `⩾ 1/200`, the exceptional set (empty at `β = α`), and `chenCount311_lower_of (h : wellFactorableLevel_obligation (289/500))`, with the `ω`-form and a consistency chain | 1,200–2,000 | 107, 108 |

**Total: five briefs (four to seven), about 6,000–9,500 lines.** Order: 105 → 106 → 107 → 109,
with 108 at any point before 109 (it is independent and could run alongside 105).

**Decision points.**
- *After 105:* whether Lemma 1's splitting meets `H`'s shape. `H` lets the hypothesis choose the
  split `μ`, and Lemma 1 works for every `MN = D`, so it should; the coefficients must be
  supported on odd squarefree `m | P(z)` (the project's prime set excludes 2), which
  `IwaniecCoeff` already asks. If the boxed weights' support condition differs from `m < M`
  (Iwaniec's is `⩽ M` on the interval products), `H` would be restated once, before anything
  assumes it.
- *After 106:* the size of the error `E`. Iwaniec's `E ≪ ε + ε^{−8}e^{K+L}(log D)^{−1/3}` is
  `o(1)` but not explicit in the source; the project needs an explicit `ε`-term that fits the
  margin's slack, which at `289/500` on the `1/400` grid is `0.00537 − 0.005 ≈ 0.0004` in
  margin units. If the explicit constant is too large, the options are the `1/800` grid at the
  same level (margin `0.00512` at `577/1000`; at `289/500` it is larger), a smaller budget (a
  smaller `K`), or a higher `θ` in `H`.
- *Before 109:* whether to state the final count with the full budget (constant equal to
  Theorem 41's `K`) or a positive budget (level `23/40` suffices, smaller constant). Recommended:
  the full budget at `289/500`, as §59.1.
- *At any point:* nothing in Job 1 proves `H`. The headline will be conditional, the obligation
  audit will list `wellFactorableLevel_obligation` as its premise, and its docstring must say so.

## §60 Brief 105: Iwaniec's boxed Rosser weights and Lemma 1 (Job 1, part one)

### §60.0 The level used for `H` (WS0, records only)

- **The level used downstream is `θ_H = 29/50 = 0.58`.** Brief 109 will instantiate
  `wellFactorableLevel_obligation (29/50)`.
- **The computed minimum is `θ* = 289/500 = 0.578`** (Brief 104, §59.1): at that level the margin
  at `α = 3/11`, `β = α`, is `⩾ 0.00537` (rigorous by interval computation, grid `1/400`)
  against the full budget `1/200`.
- **Why `29/50`:** at `289/500` the margin clears the budget by only about `0.0004`, and the
  error `E` of Iwaniec's Theorem 1 (`E ≪ ε + ε^{−8}e^{K+L}(log D)^{−1/3}`, §59.0) must also fit in
  that slack once it is made explicit (Brief 106). At `29/50` the grid margin is about `0.0083`
  (the §59.1 scan, evidence; Brief 109 makes it rigorous), leaving about `0.0033` for `E`.
  `29/50` lies between BFI's `4/7 ≈ 0.571` and Maynard II's `7/12 ≈ 0.583`, both fixed-class levels.
- **The obligation is unchanged:** it stays parametric in `θ`, open, and assumed by no theorem.
  `STATUS.md`'s registry row records the choice.

### §60.1 The grid and the boxed weights (WS1, `IwaniecWeights.lean`)

Source: Iwaniec 1980, pp. 310–312, read at the page (local copy, gitignored).

- **The grid.** `η = ε⁹` (`eta`), `D_n = D^{ε²(1+η)^n}` (`gridPt`), so `D_{n+1} = D_n^{1+η}`
  (`gridPt_succ`) and `D_0 = D^{ε²}`. Every `y ⩾ D_0` lies in exactly one box
  `D_n ⩽ y < D_{n+1}`: `boxIdx D ε y` is the least `n` with `y < D_{n+1}` (`Nat.find`),
  with covering (`gridPt_boxIdx_le`, `lt_gridPt_boxIdx_succ`) and disjointness (`boxIdx_unique`).
  Iwaniec's grid begins at `D^{ε²}` (p. 314, `u = D^{ε²}`); primes below it are the small
  primes of the fundamental-lemma factor.
- **Signatures.** A set `T` of large primes (`⩾ D_0`) has the signature
  `sig T = {boxIdx p : p ∈ T}` (a multiset of box indices). The boxed Rosser conditions
  `sigAdm` are Rosser's conditions (`RosserWeights.rosserAdm`) with each prime `p` replaced by
  the left end `D_{boxIdx p}` of its box, read along the signature in decreasing order
  (`admL`); `admW_comp_iff_sigAdm` proves that this reading is the set condition evaluated
  at the box ends.
- **The boxed weights.** `boxLam D θ g k σ = (−1)^{|σ|}` if `σ` satisfies the boxed
  conditions at level `D` (odd step) or `D^{1/θ}` (even step), else `0`, with `θ = 1 + η`
  (Iwaniec's relaxation of the even condition by the factor `1 + η`, p. 311). The weight of a
  set `S` is `boxUpperW`/`boxLowerW`: the boxed coefficient of its large part times Rosser's
  weight at level `D^ε` of its small part (Iwaniec (17)–(18) with Lemma 4, p. 316), the sign
  choosing upper or lower for the small factor.
- **Comparisons.** `rosserUpper_le_boxLam`: on a set of large primes Rosser's upper weight is
  at most the boxed coefficient (`k = 1`); `boxLam_le_rosserLower` is the lower analogue
  (`k = 0`). Both use that `D_{boxIdx p} ⩽ p < D_{boxIdx p}^{1+η}`.
- **The sandwich and the sieve inequalities.** `boxUpper_sandwich`, `boxLower_sandwich`:
  pointwise, `Σ_{S ∣ n} λ⁻_box(S) ⩽ 1_{(n, P) = 1} ⩽ Σ_{S ∣ n} λ⁺_box(S)`. Then
  `siftedSum_le_box` and `siftedSum_ge_box` give the upper and lower sieve inequalities
  with main term `X Σ_S λ_box(S) ∏ δ` and remainder `Σ_S λ_box(S) r_S`, for any sequence.
  All unconditional.
- **Reused, not reproved** (`RosserWeights.lean`, Brief 77; `FundamentalLemma.lean`): `rosserLam`,
  `rosserAdm`, `rosserUpper_sandwich`, `rosserLower_sandwich`, `prod_dvd_iff_of_prime`,
  `sum_mul_sum_rosser`, `siftedSum_eq_sum_mul`, `abs_rosserLam_le`,
  `RosserWeights.filter_lt_insert_self`, and `FundamentalLemma.pos`, `pos_insert_self`,
  `pos_insert_of_mem`.
- **Deviation from the source, recorded.** Iwaniec writes the boxed sums over ordered tuples of
  primes `D_i ⩽ p_i < D_i^{1+η}` and needs the subtracted sums over strictly decreasing
  sequences of box ends so that no squarefree `d` is counted twice (pp. 311–312). Here the
  weights live on sets of primes, as in `RosserWeights.lean`, so every `d` is counted once
  whatever its signature and the strictness condition is not needed; the comparison with
  Rosser's weights is then pointwise on sets (above). This is our completion of the
  bookkeeping, not a change to the weights.

### §60.2 Lemma 1 and the bilinear form (WS2, `IwaniecSplit.lean`)

- **Lemma 1** (p. 312), our list form `lemma1_list`: for a decreasing list `L` of reals
  `⩾ 1` satisfying `c2` at level `MN` (every partial product `m` before `x` has
  `m x² ⩽ MN`), and `0 ⩽ P_M ⩽ M`, `0 ⩽ P_N ⩽ N`, the list splits as `σ_M + σ_N` with
  `P_M ∏σ_M ⩽ M` and `P_N ∏σ_N ⩽ N`. The proof is Iwaniec's greedy argument, by induction
  on the list. `splitPair_spec` applies it to a signature, with the box ends as the list.
- **Lemma 1 as printed** (p. 312): every `ν`-admissible sequence is a union of two disjoint
  `ν`-admissible sequences with products `⩽ M` and `⩽ N`, for `M, N > 1`, `MN = D`. Our form
  assumes `MN ⩾ D` (weaker) and proves the split with the product bounds; it does **not**
  prove that the two parts are themselves `ν`-admissible. The bilinear form needs only the
  product bounds and `|a|, |b| ⩽ 1`, so nothing downstream uses that clause.
- **Our completion (i): the hypothesis of Lemma 1 from Rosser's conditions.** Iwaniec's
  induction uses `D_1 ⋯ D_{r−1} D_r² ⩽ D` for an admissible sequence (p. 312) without proving
  it. We prove it: `c2_of_admL` derives `c2` from
  the boxed Rosser conditions when the first prime has square `⩽ D` (here `z² ⩽ D`), and
  `sigC2_of_sigAdm` lifts it to signatures. A nonzero boxed coefficient therefore satisfies
  Lemma 1's hypothesis at level `D` (`sigC2_of_boxLam_ne_zero`), for both the even level
  `D^{1/(1+η)} ⩽ D` and the odd level `D`.
- **The count** (p. 311). A signature with `c2` has at most `⌊ε⁻²⌋` entries, each at most
  `⌊ε⁻¹¹⌋` (`sigC2_card_le`, `sigC2_mem_le`: from `D_0^{|σ|} ⩽ D` and `D_n ⩽ D`). Hence
  `card_sigSet_le`: at most `(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}` signatures, and `card_sigSet_lt_exp`:
  fewer than `exp(8ε⁻³)` for `0 < ε ⩽ 1`, which is Iwaniec's bound `|𝒟^ν| < exp(8ε⁻³)`.
  Both are bounds depending only on `ε`, uniform in `D`, `P` and `x`.
- **Our completion (ii): the regrouping.** A set `T` with signature `σ` is split into
  `A ∪ B` with `sig A = σ_M`, `sig B = σ_N` in exactly `N_σ = #{μ ⊆ σ : μ = σ_M}` ways
  (counted as sub-multisets; `regroup`, `card_filter_sig_eq_count`). Dividing by
  `N_σ ⩾ 1` (`one_le_normN`) makes the sum over pairs `(A, B)` equal to the sum over `T`.
  Iwaniec leaves this factor implicit.
- **Our completion (iii): the pre-sifting factor.** The small part `d` (primes below
  `D^{ε²}`, Rosser's weight at level `D^ε`, so `d < D^ε` by `rosserUpper_support` and
  `rosserLower_support`) is put into the `m` variable, as on p. 315. The lengths are
  `M' = ⌊D^ε M^{1+η}⌋ + 1` (`lenM`) and `N' = ⌊N^{1+η}⌋ + 1` (`lenN`): the large part of
  `m` is at most `∏ D_{n}^{1+η} ⩽ M^{1+η}` (`prod_large_le`), and `d < D^ε`. This is
  Iwaniec's `R(𝒜, D^ε M^{1+η}, N^{1+η})` (p. 312) with the change `D → D^{1+ε+η}`, which
  Brief 106 must track.
- **The headline**, verbatim:

```lean
theorem boxedRemainder_eq_sum_bilinear (x : ℕ) {z M N : ℝ} (hD : 1 < D) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z)
    (hz : z ^ 2 ≤ D) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N) :
    (∑ S ∈ P.powerset, boxUpperW D ε S *
        sieveRemainder (seqA x) (NChen x) (msLogWeightSum x) gInst S =
      ∑ σ ∈ sigSet D ε P, bilinearRemainder x (lenM D ε M) (lenN ε N)
        (coefA D ε M N P (lamUp D ε) σ) (coefB D ε M N P σ)) ∧
    (∀ σ ∈ sigSet D ε P, IwaniecCoeff z (lenM D ε M) (coefA D ε M N P (lamUp D ε) σ) ∧
      IwaniecCoeff z (lenN ε N) (coefB D ε M N P σ)) ∧
    (sigSet D ε P).card ≤ (⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊
```

  `boxedRemainderLower_eq_sum_bilinear` is the same for `boxLowerW` (with `lamLow`). The
  general form `boxRemainder_eq_sum_bilinear_gen` holds for any remainder function and any
  weight of the boxed shape. All three are unconditional, and none bounds the remainder.
- **The `IwaniecCoeff` check.** The coefficients match `WellFactorableHyp.IwaniecCoeff`
  exactly, with no corrected class needed (`coefA_iwaniecCoeff`, `coefB_iwaniecCoeff`):
  `|a_m| ⩽ 1` (the weights are `±1` times Rosser's weight, divided by `N_σ ⩾ 1`, and the sets
  with a given product are unique since the primes are distinct), and `a_m ≠ 0` only for
  squarefree `1 ⩽ m < M'` with odd prime factors below `z`. `docs/corrections.md` is
  unchanged. The lengths are `lenM`, `lenN`, not the obligation's `splitM x μ = ⌈x^μ⌉`,
  `splitN x θ ε μ = ⌈x^{θ−ε−μ}⌉`; matching them is Brief 106's work (below).

### §60.3 WS3 (optional): not done

The §59.2 mechanical generalisations (the `V₁` ratio for `α > 1/6`, the case `β = α`, the
`j = 1` box for `α ⩽ 1/3`, the assembly without `α < β`) were not attempted in this brief,
so Brief 108 stays in the roadmap of §59.6.

### §60.4 Conclusion

- **In Lean from Iwaniec 1980 §§2–4:** the grid and its boxes; the boxed Rosser weights with
  the `1 + η` relaxation; their comparison with Rosser's weights; the sandwich and the upper
  and lower sieve inequalities for the boxed weights times the fundamental-lemma factor;
  Lemma 1; the count `< exp(8ε⁻³)`; and the remainder of `{2p + 1}` as a sum over at most
  that many signatures of bilinear forms with `IwaniecCoeff` coefficients, with exact lengths.
  **Not in Lean:** the main term (Iwaniec's Theorem 4 and Lemma 4 comparisons
  `Σ λ_box ∏ δ` against `V(z)(F + E)`, with `E ≪ ε + ε^{−8}e^{K+L}(log D)^{−1/3}`), and the
  Buchstab step to `z ⩽ D^{1/2}`; these are Briefs 106–107.
- **Every "our completion" step:** (i) Lemma 1's hypothesis derived from Rosser's conditions
  (`c2_of_admL`, `sigC2_of_sigAdm`); (ii) the regrouping with `N_σ` (`regroup`); (iii) the
  pre-sifting factor placed in `m` with the lengths `lenM`, `lenN` (`prod_lt_lenM`,
  `prod_lt_lenN`); and, in WS1, the set formulation, which makes Iwaniec's strictly decreasing
  sequences unnecessary (§60.1).
- **The `IwaniecCoeff` check:** passed, no corrected class (§60.2).
- **What Brief 106 needs:** (a) the main-term comparison (Iwaniec's Theorem 4, Lemma 4 and
  (19)); (b) the change of level: to feed the remainder into
  `wellFactorableLevel_obligation θ`, choose `D`, `M`, `N` with `M N ⩾ D`,
  `lenM D ε M ⩽ splitM x μ` and `lenN ε N ⩽ splitN x θ ε' μ` (an `IwaniecCoeff` coefficient
  for a shorter length is one for a longer length), which forces
  `D^{(1+ε)(1+η)} ⪅ x^{θ−ε'}`, Iwaniec's `D → D^{1+ε+η}`; and (c) `z ⩽ x^{(θ−ε')/2}` from
  `z² ⩽ D`. The count of signatures is a constant depending on `ε` only, so it is absorbed
  into the obligation's `C` for each fixed `ε`.
- **Honesty.** Nothing here is a count of Sophie Germain primes or of almost-primes, nothing
  bounds a remainder, and `wellFactorableLevel_obligation` stays open and assumed by no
  theorem. `H`, `3/11` and any count remain unclaimed. Formalising Iwaniec's combinatorics
  is not new mathematics.

## §61 Brief 106: a survey of OpenAI's `openai/math` Lean release (records only)

Brief 106 is a read-only side survey, recorded in `docs/openai_math_survey.md` (a brief working
document): OpenAI's public repository `openai/math` at commit `25d68c0` was cloned into the
gitignored `tmp/`, its Lean statements were read (nothing imported, built or run), and they were
matched against the eight open inputs of `OBLIGATIONS_baseline.txt` and the Job 2 nodes of §59.5.
The one declaration that implies an open input is `Ostmann.publishedAdditiveLargeSieve`, which,
re-indexed, gives `largeSieve_obligation` (the `N + Q²` form, which no consumer of ours needs);
for Job 2 the release has only an elementary `N^{3/4}` Kloosterman bound, Hasse's bound for
elliptic curves and holomorphic weight-2 newforms: no Weil bound for Kloosterman sums, no
Kuznetsov formula, no Deshouillers–Iwaniec bound, so the Job 2 costing of §59.5 (roughly 35–80
briefs) is unchanged. The release's results are OpenAI's unrefereed claims; nothing here
discharges an obligation. **Roadmap shift:** this survey took the number 106, so the §59.6
roadmap items keep their content and move up by one: the main terms of the boxed weights are
now Brief 107, the well-factorable linear sieve Brief 108, the mechanical generalisations of
§59.2 Brief 109, and the numerics and assembly at `(3/11, 3/11)` Brief 110 (the Brief 105
scoring file's "For Brief 106" item is Brief 107).

## §62 Brief 107: the main terms of Iwaniec's boxed weights

**Conclusion (Brief 107).** The main terms of the boxed weights are compared with Rosser's,
unconditionally: for `1 < D`, `0 < ε ⩽ 1/3`, `0 ⩽ ε₁ ⩽ 1/150`, a set `P` of primes below `z` with
`D^{ε²} ⩽ z` and the project's dimension hypothesis with parameter `ε₁`,
`Σ_S λ⁺_box(S)∏δ ⩽ V(z)·(F(s) + E)` and `Σ_S λ⁻_box(S)∏δ ⩾ V(z)·(f(s) − E)` (`boxUpperMain_le`
for `1 ⩽ s`, `boxLowerMain_ge` for `2 ⩽ s`, `s = log D/log z`), with the explicit error
`E = 8ε + 1440·c·ε² + ε₁(29600 + 16ε⁻⁶ + 118400ε⁻⁴)`, `c` the decay constant of Brief 76
(`boxMainErr`); `boxMainError_small` makes `E` smaller than any `η₀ > 0`. Compared with the
source's `E ≪ ε + ε⁻⁸e^{K+L}(log D)^{−1/3}` the dimension error `ε₁` is kept as a parameter, and
there is no `K, L`: the weights live on sets of primes, so Iwaniec's classes A and B (non-squarefree
and two primes in one box) do not occur. The `(1+η)` relaxation of the even step enters only as
the width of one Rosser-admissibility shell `[D^{1/θ}, D^θ)`, `θ = 1 + η`, `η = ε⁹`; its
logarithmic width over `3 log u` is at most `ε⁷` (`shellRho_le`), and it contributes the `8ε`
term. Combined with Brief 105 (`IwaniecSieve.lean`): `iwaniecSieve_upper` and
`iwaniecSieve_lower` bound the sifted sum of `{2p + 1}` above by `X·V(z)(F(s) + E)` plus, and
below by `X·V(z)(f(s) − E)` plus, a sum over at most `(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}` bilinear remainders
with `IwaniecCoeff` coefficients at the lengths `lenM`, `lenN`. Everything is unconditional; the
dimension hypothesis is a premise of the statements. No remainder is bounded
(`wellFactorableLevel_obligation` stays open and is assumed by no theorem), no count is claimed,
and nothing here is evidence toward the Sophie Germain conjecture. **What Brief 108 needs:** the
dimension hypothesis for `δ(p) = 1/(p−1)` with `ε₁ ≪ 1/(ε² log D)` from Mertens; the matching of
`lenM`, `lenN` with the obligation's `⌈x^μ⌉`, `⌈x^{θ−ε−μ}⌉` (this forces
`D^{(1+ε)(1+η)} ≲ x^{θ−ε}`); and the bound of the sum of bilinear remainders by the hypothesis `H`.

### §62.0 The plan of the comparison (WS0, records only; written before any Lean)

**Source.** Iwaniec 1980, §5 (pp. 316–320), read at the page image on 2026-12-26 from the
gitignored copy in `tmp/sources/` (PyMuPDF rendering, since `pdftoppm` is not installed here).
Page numbers are the printed ones. The brief's "(19)" is the printed definition of the sums
`H_{(D₁,…,D_r)}` (p. 315); the comparison itself is Lemma 4 (p. 316, (20)–(22)), the main terms
`Λ^±` (25)–(26), the goal (27)–(28), the reduction (29), the classes A–D (30) and their estimates
(31)–(33), and the conclusion on p. 320.

**What the source does.** (i) Lemma 4: the pre-sifting weights `φ^±` at level `D^ε` on the primes
below `u = D^{ε²}` satisfy `Σ φ^±_d ω(d)/d = V(u){1 + O(e^{−1/ε} + …)}` (22), the fundamental
lemma, which is how Brief 76/105 take them. (ii) The main term `Λ⁺` is `Σ φ⁺ ω(d)/d` minus/plus
the boxed sums (25); replacing `φ⁻` by `φ⁺` in the negative terms costs at most
`(Σφ⁺ω/d − Σφ⁻ω/d)·Σ_{q|P(z,u)} ω(q)/q` (p. 317). (iii) What remains is the large-prime sum `L⁺`,
compared with Rosser's own main term `M⁺(D, 𝒫̃, z)` at level `D`: a modulus `q` that contributes to
one and not to the other lies in one of four classes (p. 318): **A** `q` not squarefree; **B** `q`
has two prime factors in one box `[B_n, B_{n+1})`; **C** `q = p₁⋯p_{2r+1}` with
`D^{1/(1+η)} ⩽ p₁⋯p_{2l}p_{2l+1}³ < D` for some `l`; **D** `q = p₁⋯p_{2r}` with
`D ⩽ p₁⋯p_{2l}p_{2l+1}³ < D^{1+η}` for some `l`. (iv) The estimates: A `≪ ε⁻⁴Ke^L(log D)⁻¹`
(31); B `≪ ε⁶ + ε⁻⁵K³(log D)⁻¹` (32); `C ∪ D` is covered by the factorisations `q = m·p·n` with
`D^{1/(1+η)} ⩽ m p³ < D^{1+η}` and bounded by
`(Σ_m ω(m)/m)(Σ_p ω(p)/p)(Σ_n ω(n)/n)`, the middle sum over the window
`m₁ ⩽ p³ < m₂` with `m₁ = max{u³, D^{1/(1+η)}/m}`, `m₂ = min{z³, D^{1+η}/m}`, which the
dimension condition (1) turns into `log(V(m₁^{1/3})/V(m₂^{1/3})) < ε⁷ + K/log u`; the total is
`≪ ε³ + ε⁻⁶K³(log D)⁻¹` (33). (v) Conclusion: `Λ⁺ ⩽ V(z){F(s) + E(ε, D, K, L)}`,
`E ≪ ε + ε⁻⁸e^{K+L}(log D)^{−1/3}` (the form recorded in §59.0).

**What changes in the formalisation (each a consequence of Brief 105's design, not a new
argument).**

- *Classes A and B do not occur.* The weights live on **sets** of primes (§60.1), so every `q`
  is squarefree (A) and is counted once however its primes sit in the boxes (B). `boxLam` is a
  function of the signature, and `rosserUpper_le_boxLam`, `boxLam_le_rosserLower` are pointwise
  on every set of large primes. Only C and D remain, and in the form below they are one class.
- *The boundary set is defined by Rosser's own admissibility at two levels.*
  For `θ = 1 + η` and `k ∈ {0, 1}` let `Bdry_k(T)` be: `rosserAdm (D^θ) k 1 T` and not
  `rosserAdm (D^{1/θ}) k 1 T`. Brief 105 proved `rosserAdm Dl ⇒ sigAdm Dl` and
  `sigAdm (Dl^{1/θ}) ⇒ rosserAdm Dl` (`sigAdm_of_rosserAdm`, `rosserAdm_of_sigAdm`); with
  these, pointwise on sets `T` of large primes, **`c⁺(sig T) ⩽ λ⁺_D(T) + 1_{Bdry₁}(T)`** and
  **`c⁻(sig T) ⩾ λ⁻_D(T) − 1_{Bdry₀}(T)`**, where `λ^±_D` are Rosser's weights at level `D`
  (`rosserUpper D`, `rosserLower D`). *This is where the `(1 + η)` relaxation of Brief 105's even
  step enters*: the permissive terms use level `D` on the endpoints, which gives Rosser's
  condition only at level `D^{1+η}`; the strict terms use `D^{1/(1+η)}`; the relaxation is
  exactly the width `D^{1/θ}` to `D^θ` of the shell. It enters nowhere else.
- *The shell.* `T ∈ Bdry_k` forces a tested `q ∈ T` with
  `D^{1/θ} ⩽ (∏_{r ∈ T, r > q} r)·q³ < D^θ`; the source's classes C and D are the two halves
  `[D^{1/θ}, D)` and `[D, D^θ)` of this shell.
- *The comparison with `V`.* The source normalises by `V(z)` through Lemma 4 and a ratio
  `V(u)/V(z)`; here `Vb P δ z = Vb P_small δ u · Vb P_large δ z` exactly (`P` splits at `u`),
  and the large-prime main term is bounded by the project's `rosserG_upper_le` and
  `rosserG_lower_ge` applied to `P_large` (the dimension hypothesis transfers to `P_large` and to
  `P_small`, with the same constant).

**Where `η = ε⁹` and the grid enter.** Only through the width of the shell: its logarithmic width
over `3 log u = 3ε² log D` is `ρ = (θ − 1/θ)/(3ε²) ⩽ 2η/(3ε²) = (2/3)ε⁷`, the source's `ε⁷` in the
display before (33). The number of boxes and the signatures do not enter the main term at all
(they enter the remainder, §60: at most `exp(8ε⁻³)` signatures).

**The error form to be proved.** The project's dimension hypothesis is
`hdim_{ε₁}: V(u') ⩽ (1 + ε₁)(log v/log u')V(v)` for `1 < u' ⩽ v`, `0 ⩽ ε₁ ⩽ 1/150`
(`LinearSieveMain.rosserG_upper_le`). **Deviation from the brief's target `(log D)^{−c}`:** the
statements keep `ε₁` as an explicit parameter instead of converting it to `(log D)^{−c}`. The
two small quantities are then independent, and the error is
`E(ε, ε₁) = 29600·ε₁ + C₁ε + C₂ε⁻⁶ε₁` with explicit `C₁`, `C₂` (fixed when the proof is
written). The conversion is a statement about the density, recorded where it is used (Brief 108):
for `δ(p) = 1/(p − 1)`, Mertens gives `hdim_{ε₁}` on `[D^{ε²}, ∞)` with `ε₁ ≪ 1/(ε² log D)`. This
satisfies the downstream need: for every `η₀ > 0` there are `ε` and `ε₁₀` with
`E(ε, ε₁) ⩽ η₀` for all `ε₁ ⩽ ε₁₀` (`boxMainError_small`). No hypothesis beyond `hdim` is needed:
Iwaniec's (2) (the bound `L` on prime powers) concerns non-squarefree moduli, which sets of
primes exclude, so class A has no counterpart.

**The proof, in the order of the Lean.** (1) the pointwise comparison above; (2) the mass of
`Bdry_k` over the large primes `P_large` is at most `Π_L²·(ε₁ + ρ + ε₁ρ)` with
`Π_L = ∏_{p ∈ P_large}(1 + δ p) ⩽ 1/Vb P_large δ z`: the factorisation `T = M ∪ {q} ∪ N` with
the window sum `Σ_{q: lo ⩽ m q³ < hi} δ(q) ⩽ V(a)/V(b) − 1` by `sum_delta_Vb`; (3) the sum over
`S ⊆ P` splits over `P_large × P_small`, the small part giving
`Σ_U φ^±(U)∏δ = V_small(1 + O(e^{−1/ε} + ε₁))` by `rosserG_upper_le`, `rosserG_lower_ge` at
`s = 1/ε`, `abs_FF_sub_one_le_exp`, `abs_ff_sub_one_le_exp`, and
`c·Σφ^{sgn c} ⩽ c·V_small + |c|·V_small·e`; (4) combine.

### §62.1 The pointwise comparison and the shell (WS1, `IwaniecMain.lean`)

For a set `T` of primes `⩾ u = D^{ε²}`, the boxed coefficient `c^±(T)` satisfies
`c⁺(T) ⩽ λ⁺_D(T) + 1_{Bdry₁}(T)` and `c⁻(T) ⩾ λ⁻_D(T) − 1_{Bdry₀}(T)` (`boxLam_upper_le`,
`boxLam_lower_ge`), where `Bdry_k = {T : rosserAdm (D^θ) k 1 T ∧ ¬ rosserAdm (D^{1/θ}) k 1 T}`
(`Bdry`). This is Iwaniec's classes C and D in one: a set counted by the boxed weights and not by
Rosser's has a tested prime `q` with `D^{1/θ} ⩽ m·q³ < D^θ`, `m` the product of the larger primes
(`Bdry_shell`). The shell mass over the large primes is at most `Π_L²·w` with
`Π_L = ∏_{p ⩾ u}(1 + δ p)` and `w = (1+ε₁)(1+ρ) − 1` (`shell_mass_le`); the proof factorises
`T = M ∪ {q} ∪ N` (`split_at`, `prod_split_at`), bounds the window sum over `q` by
`V(a)/V(b) − 1` through `sum_delta_Vb` and the dimension hypothesis (`shell_window_sum_le`), and
sums with `∏(1+δ) = Σ_{T}∏δ`. The dimension hypothesis passes to the primes below and above `u`
with the same `ε₁` (`hdim_small`, `hdim_large`), and `V(z)` factors as `V_large·V_small`
(`Vb_factor`). The large part satisfies `V_large ⩾ ε²/2` and `Π_L ⩽ 2/ε²` (`large_lower`,
`pi_le`), from the dimension hypothesis between `u` and `z`.

### §62.2 The main terms (WS2, `IwaniecMain.lean`)

The small primes (below `u`, at level `D^ε`, so `s = 1/ε ⩾ 3`) give
`G^±_small = V_small(1 ± e)`, `e = 3cε·e^{−1/ε} + 29600ε₁` (`small_bounds`, from
`rosserG_upper_le`, `rosserG_lower_ge`, `abs_FF_sub_one_le_exp`, `abs_ff_sub_one_le_exp`). The sum
over `S ⊆ P` splits over `(T, U) ∈ P_large × P_small` (`sum_powerset_union`), and the sign trick
`c·Σφ^{sgn c} ⩽ c·V + |c|·V·e` (`sign_bound_upper`, `sign_bound_lower`) gives the abstract bounds
`boxUpperMain_abstract`, `boxLowerMain_abstract`. The comparison with `V(z)·F(s)` uses
`G⁺_large ⩽ V_large(F(s) + 29600ε₁)` (`rosserG_upper_le` on the large primes) and
`V_small ⩽ K·V(z)`, `K = 2/ε²`; the total error is `29600ε₁ + K³w + K²e`, bounded by `boxMainErr`
using `w ⩽ 2ε₁ + ε⁷` (`shellW_le`, `shellRho_le`) and `e^{−1/ε} ⩽ 120ε⁵` (`exp_neg_inv_le`,
`err_le`). The statements need `D^{ε²} ⩽ z` (so that the large primes are in range) and
`ε ⩽ 1/3`; `ε₁ ⩽ 1/150` is the existing range of `rosserG_upper_le`.
**Where the `(1+η)` relaxation enters:** only as the shell width, `ρ = (θ − 1/θ)/(3ε²) ⩽ ε⁷`
(`shellRho_le`). **Our completion** (the source leaves these to the reader): the merged shell
instead of two classes; the choice of the tested prime and the injectivity of
`T ↦ (M, q, N)`; the window sum bounded as `V(a)/V(b) − 1` without logarithms; the lower bound
`V_large ⩾ ε²/2` from the dimension hypothesis; and the explicit constants.

### §62.3 The sieve inequalities for `{2p + 1}` (WS3, `IwaniecSieve.lean`)

`iwaniecSieve_upper` and `iwaniecSieve_lower` combine `siftedSum_le_box`, `siftedSum_ge_box`
(Brief 105), `boxUpperMain_le`, `boxLowerMain_ge` and `boxedRemainder_eq_sum_bilinear`,
`boxedRemainderLower_eq_sum_bilinear` for `a = seqA x` on `[1, 4x+1]`, `δ = gInst`,
`X = msLogWeightSum x`, `P` a set of odd primes below `z` with `z² ⩽ D`; the dimension
hypothesis for `gInst` on `P` is an explicit premise, and `s ⩾ 2` follows from `z² ⩽ D`. They
bound no remainder: the sum of bilinear remainders is left as it is, and the open
`wellFactorableLevel_obligation` is neither used nor discharged. **On the Buchstab extension:**
at `(3/11, θ_H = 29/50)` the parameters satisfy `s ≈ 2.127 ⩾ 2` and `z² ⩽ D`, so the lower
statement is in range and no extension to `z ⩽ D^{1/2}` is needed here; the numerical value of
`f(s)` at that point and its use belong to Brief 110.

## §63 Brief 108: Iwaniec's sieve applied to `{2p + 1}`, with the remainders bounded by `H`

**Conclusion (Brief 108).** With the open `wellFactorableLevel_obligation θ` as an explicit premise
`hH`, `chenMainGenWF_lower` proves, for `θ' < θ`, `0 < α ⩽ 1`, `2 ⩽ θ'/α ⩽ 6` and every `η > 0`,
that eventually `X₁·V₁(x^α)·(2e^γ f₀(θ'/α) − η) ⩽ S1Gen α x`: the shape of `chenMainGen_lower` with
the level `499/1000` replaced by `θ'`. The instance `chenMain311WF_lower` (`α = 3/11`,
`θ' = 577/1000 ∈ (6/11, 29/50)`, `θ'/α = 6347/3000`) assumes `H` at `29/50`. The proof applies
Brief 107's boxed lower sieve at level `D = x^{θ'}` to the pre-sifted sequence `a' = smallSeq`
(primes below `w` removed, `ε₁ ≈ 6C/log w`, hence the dimension hypothesis only on the primes
`⩾ w`), and writes the remainder of `a'` as a sum, over the signatures `σ` and the subsets
`T ⊆ Q₀` of the removed primes, of bilinear forms in which the factor `∏T` is absorbed into the
`m` variable, so the coefficients stay `IwaniecCoeff` at the length `(∏Q₀)·lenM`: no corrected
obligation was needed. The lengths are matched to `H`'s `⌈x^μ⌉`, `⌈x^{θ−ε_H−μ}⌉` by an explicit
exponent split (`exists_split_exponents`, §63.2), and the number of forms is the constant
`(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}·2^{⌈w⌉}`, so with `A = 2` the total remainder is `o(X₁·V₁)`. Everything
except the two endpoints is unconditional; `H` is not proved, `wellFactorableLevel_obligation`
stays open, no count of Sophie Germain primes is claimed, and nothing here is evidence toward the
Sophie Germain conjecture. **What this brief does not do:** the upper-sieve terms with the same
pre-sifting, the Chen weights and the assembly at `α = 3/11`; these belong to the later briefs of
the roadmap of §61.

### §63.0 The plan (WS0, records only; written before any Lean)

**Sources read for this plan** (all in the repository): `IwaniecSieve.lean`, `IwaniecMain.lean`,
`IwaniecSplit.lean` (the coefficient construction, `lenM`, `lenN`, and the generic
`boxRemainder_eq_sum_bilinear_gen`, which holds for **any** remainder function `R : ℕ → ℝ`),
`WellFactorableHyp.lean` (`IwaniecCoeff`, `bilinearRemainder`, `wellFactorableLevel_obligation`),
`LinearSieveProof.lean` (E1 and E2), `ChenMainTermsGen.lean`. No external source is cited.

**1. The form of the dimension hypothesis.** `boxLowerMain_ge` takes `hdim` for the sifting set
it is applied to, for all `1 < u ⩽ v`, with parameter `ε₁ ⩽ 1/150`; the reviewer's note (Brief 107
scoring) is right that for `δ = 1/(p − 1)` this fails with small `ε₁` if small primes are in the
set, since `Vb(u)/Vb(v) = (log v/log u)(1 + O(1/log u))`. So the boxed sieve is applied to
`P_large = {p ∈ P1Gen α x : w ⩽ p}`, and the hypothesis is `hdim_of_axiom2` (E2) with
`C = dimConst`, `ε = ε₁`, `log w = 1 + 6C/ε₁`, `hax2 = axiom2_inst`. Hence `ε₁` is the free
parameter, `w = wε₁ := exp(1 + 6·dimConst/ε₁)`, and `ε₁ ≈ 6C/log w`, as in `wOf`.

**2. Removing the primes below `w`.** The route is the project's own (E1 of `LinearSieveProof`),
which is the route the brief expects, so nothing is rebuilt: `smallSeq a Q₀` is `a'`,
`siftedSum_smallSeq` gives `S(a', P_large) = S(a, Q₀ ∪ P_large)`,
`sieveRemainder_smallSeq` gives the Axiom 1 identity `r'_{T₀} = Σ_{T ⊆ Q₀} (−1)^{|T|} r_{T₀ ∪ T}` for
`X' = X·sieveV δ Q₀`, with `Q₀ = {p ∈ P1Gen α x : p < w}`. For `T₀` a set of primes of `P_large`
(all `⩾ w`, so disjoint from `Q₀`) this is `r'(d) = R'(d) := Σ_{T ⊆ Q₀} (−1)^{|T|}
msRemainder x (d·∏T)` at `d = ∏T₀` (`sieveRemainder_seqA`). Then
`boxRemainder_eq_sum_bilinear_gen` with `R = R'` writes the boxed remainder as
`Σ_σ Σ_m Σ_n coefA·coefB·R'(mn)`. **Absorbing `∏T` into `m`:** fix `σ` and `T ⊆ Q₀`, `t = ∏T`
(squarefree, odd primes `< w`). The variable `n` is a product of primes of `P_large` (so coprime
to `t`) and so is `m`; the sequence `ã_k = (−1)^{|T|}·a_{k/t}` for `t ∣ k` and `0` otherwise has
support in squarefree `k < t·lenM` with odd prime factors below `z` (`t` and `m` are coprime,
`w < z`), `|ã| ⩽ 1`, and `Coprime(tm, n) ↔ Coprime(m, n)`. So it is `IwaniecCoeff z (P(w)·lenM)`
with `P(w) = ∏ Q₀ ⩾ t`, **inside the support condition of `IwaniecCoeff`, so no corrected
obligation is needed**; `H` is applied once per pair `(σ, T)`, at most
`(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}·2^{|Q₀|}` of them, a constant of `(ε, w)`.

**3. The lengths.** `H` fixes `M_H = ⌈x^μ⌉`, `N_H = ⌈x^{θ − ε_H − μ}⌉` with `μ = μ(ε_H)`. The
split of the sieve is `M = x^{μ₁}`, `N = x^{ν₁}` at level `D = x^{θ'}` (so `s = θ'/α` exactly, with
no continuity step), with `μ₁ + ν₁ = θ'` (so `D = MN`) and the strict exponent inequalities
`(1+η)μ₁ + θ'ε < μ`, `(1+η)ν₁ < θ − ε_H − μ` (with `η = ε⁹`); then
`P(w)·lenM ⩽ M_H` and `lenN ⩽ N_H` for large `x`. Their sum is
`θ'(1+η) + θ'ε + ε_H < θ`, possible for small `ε`, `ε_H`, since `θ' < θ`. Shorter supports still
satisfy `IwaniecCoeff` at the longer lengths, and the sums over the longer ranges agree because
the coefficients vanish there.

**4. Order of constants.** `θ' < θ`, `α` with `2 ⩽ θ'/α`, and `η` are given. Then:
`ε_H` from `θ − θ'`; `μ = μ(ε_H)` from `H`; `ε` from `boxMainError_small` capped by `μ`, `θ − θ'`
and `α`; `e10` from `boxMainError_small`; `ε₁ = min(e10, 1/150)`; `w = exp(1 + 6C/ε₁)`; the
exponents `μ₁, ν₁`; `A = 2`, then `(C_H, x₀)` from `H`; `K = (⌊ε⁻¹¹⌋+2)^{⌊ε⁻²⌋}·2^{|Q₀|}` (a
function of `ε`, `w`, and of the set `Q₀`, whose size is at most `w`); finally `x`.

**5. The remainder against the main term.** `X₁·V₁(x^α) ⩾ vConst·X₁/log x` (`V1_zChenGen_ge`),
so with `A = 2` the remainder `⩽ K·C_H·X₁/(log x)²` is at most `η₁·X₁·V₁(x^α)` for large `x`.

**Honesty frame.** `wellFactorableLevel_obligation θ` is open. Every theorem that uses it has it as
an explicit premise; the unconditional lemmas have no premise. Nothing here is a count, and nothing
is evidence for `H` or the Sophie Germain conjecture.

### §63.1 The pre-sifted boxed sieve (WS1, `IwaniecInstance.lean`)

`shiftCoef t s a k = s·a(k/t)` for `t ∣ k`, else `0`, and `shiftCoef_iwaniecCoeff`: for `t`
squarefree with odd prime factors below `z`, coprime to the support, `shiftCoef t s a` is an
`IwaniecCoeff` at any length `M' ⩾ t·Lm`. `bilinear_shift` identifies the bilinear form of
`shiftCoef` over the longer ranges with `s` times the form against `R(t·m·n)`, using that `n` is
coprime to `t` on the support of the second coefficient. `remainder_presift` is the Axiom 1
identity for `a' = smallSeq (seqA x) Q₀`, from Brief 82's `sieveRemainder_smallSeq`.
`presift_remainder_eq` applies the generic `boxRemainder_eq_sum_bilinear_gen` with the remainder
function `R'(d) = Σ_T (−1)^{|T|} msRemainder x (d·∏T)`: the boxed lower remainder of `a'` over
`P_large` equals `Σ_σ Σ_{T⊆Q₀} bilinearRemainder x ((∏Q₀)·lenM) lenN (shiftCoef (∏T) ((−1)^{|T|})
(coefA … σ)) (coefB … σ)`, with `IwaniecCoeff` coefficients and `|sigSet| ⩽ (⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}`.
`hdim_large_inst` (named to avoid a clash with Brief 107's `hdim_large`) gives the dimension
hypothesis on `P_large` from `hdim_of_axiom2` and `axiom2_inst`. `presift_sieve_lower` combines
these with `siftedSum_ge_box` and `boxLowerMain_ge`. All unconditional; no remainder is bounded.

### §63.2 The lengths and the remainder (WS2–WS3, `IwaniecInstance.lean`)

Order of constants: `ε_H = (θ − θ')/2`; `μ` from `H` at `ε_H` and `(C, x₀)` from `H` with `A = 2`;
`ν = θ − ε_H − μ`; `κ = min(μ, ε_H)/4`, `κ' = min(ν, ε_H)/4`; `ε ⩽ min(min(μ, ε_H)/(4θ'), α/θ')`
and `e₁₀` from `boxMainError_small_cap` (a cap on `ε` added to `boxMainError_small`, same proof);
`ε₁ = e₁₀` and `w = exp(1 + 6·dimConst/ε₁)`; then `m₁ = min(θ', (μ − κ − θ'ε)/(1+η))`,
`n₁ = θ' − m₁` with `η = ε⁹`, so `θ'ε + m₁(1+η) ⩽ μ − κ` and `n₁(1+η) ⩽ ν − κ'`
(`exists_split_exponents`; the slack condition is `κ + κ' + θ'(ε + η) ⩽ μ + ν − θ' = ε_H`).
With `D = x^{θ'}`, `M = x^{m₁}`, `N = x^{n₁}` (so `D = MN`), `lenM ⩽ x^{θ'ε + m₁(1+η)} + 1` and
`lenN ⩽ x^{n₁(1+η)} + 1`; `∏Q₀ ⩽ ⌈w⌉^{⌈w⌉}`, and `eventually_lengths` gives, for large `x`,
`⌈w⌉^{⌈w⌉}·lenM ⩽ ⌈x^μ⌉` and `lenN ⩽ ⌈x^ν⌉`. `iwaniecCoeff_mono` and `bilinearRemainder_extend`
move the forms to `H`'s lengths. `presift_remainder_le` bounds the total by
`(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}·2^{|Q₀|}·B`, `B` the bound of `H` at this `x` (taken as a hypothesis there; `H`
is not assumed in the file), and `eventually_rem_small` shows `K·C·X₁/(log x)² ⩽ η₁·X₁·V₁(x^α)`
from `V1_zChenGen_ge`. The requirement `z ⩽ x^{(θ−ε_H)/2}` holds as `2α ⩽ θ' ⩽ θ − ε_H`.

### §63.3 The endpoints (WS4, `ChenMainTermsWF.lean`)

`wf_pointwise` is the unconditional inequality at one `x` given the bounds of `H` at that `x`.
`chenMainGenWF_lower (hH : wellFactorableLevel_obligation θ)` and `chenMain311WF_lower
(hH : wellFactorableLevel_obligation (29/50))` are the two endpoints (statements in the audit
baseline: `premises=[wellFactorableLevel_obligation]`). Differences from `chenMainGen_lower`: the
extra hypothesis `α ⩽ 1` (for `V1_zChenGen_ge`; it is implied there by the level `499/1000`), the
level `θ'` free below `θ`, and the premise `hH` in place of the two proved obligations.


## §64 Brief 109: the mechanical generalisations, so that the Chen assembly runs on the diagonal `β = α` with the lower sieve at a level parameter

**Conclusion (Brief 109).** The Chen assembly now runs on the diagonal `β = α` with the `S₁`
lower bound an input at a level parameter `θ₁`, so Brief 108's `chenMainGenWF_lower` (under the
open `H`) can feed it at `(α, θ₁) = (3/11, 579/1000)`. The five conditions of notes §59.2 were
handled as follows. (1) `α ⩽ 1/6`: `V1_ratio_tendsto_all`, the Mertens limit `6α` for every
`α > 0`, by inverting `V₁(x^α)/V₁(x^{1/6}) → (1/6)/α` for `α > 1/6`
(`SwitchedSieveGenL.lean`). (2) `α < β`: on the diagonal `S2Gen α α x = 0` by definition
(`ChenDiagonal.lean`). (3) `α + β ⩽ 499/1000` and `β ⩽ θ − α`: only the `S₂` bound needed them;
on the diagonal it is absent, and `T₀ = 0` since `chenTriplesSmall z z` is empty. (4) `α ⩽ 1/5` in
the boxes: for `j = 1` the box serves `α ⩽ 2002/6000` and `β ⩽ 1995/6000`
(`box_mem_one_genL`, `switchedWGen_one_geL`); the recorded restriction `α ⩽ 1995/6000` on the
diagonal is a property of this box, not of the problem. (5) the level: `hS1`, the conclusion shape
of `chenMainGen_lower`, enters as a hypothesis in `ChenAssemblyL.lean`
(`dyadicWeightedGen_ge_abstract`, `chenCountGenL_lower_of`, `chenCountDiagL_lower_of`); the
`S₂` and switched upper bounds stay at `499/1000`. The exceptional set on the diagonal is
**empty**, not merely small (`dyadicExcGen_diag`). Consistency is proved as theorems:
`switchedSumGen_upper_viaL`, `chenCountGen_lower_of_viaL` (the statement of `chenCountGen_lower_of`
from the level-parameter assembly at `θ₁ = 499/1000`), `chenCount8_lower_of_viaL`, and
`chenMarginDiagL_level` (`δ₁(α, α) = 0`, so the diagonal margin at `499/1000` is
`2·chenMarginGen α α (1/1000)`). The last theorem, `chenCount311_lower_of_margin`, takes the
open `wellFactorableLevel_obligation (29/50)` and an explicit margin premise
`c ⩽ chenMarginDiagL (3/11) (579/1000) D₁` with a density `D₁` for the `j = 1` mass; neither is
established here, so **no count at `X^{3/11}` is claimed**, conditional or not, and nothing here
is evidence toward the Sophie Germain conjecture. **What Brief 110 must supply:** the rigorous
lower bound for `f₀(6369/3000)`, the `j = 1` grid sum `D₁` at resolution `1/400` with the
density bound `hmass`, and the margin inequality; then the final count.

### §64.0 The plan (WS0, records only; written before any Lean)

**Sources read** (all in the repository): `ChenAssemblyGen.lean` (the whole chain of Brief 102,
including `chenCountGen_lower_of` and its consistency section), `SwitchedSieveGen.lean`,
`ChenSmallTermGen.lean` (`S2Gen`, `chenSmallGen_upper`, `chenMainSmallGen_combined`,
`two_chenMarginGen_eq`), `ChenMarginGeneral.lean`, `ChenMainTermsGen.lean` (`chenMainGen_lower`),
`ChenMainTermsWF.lean` (`chenMainGenWF_lower`), `ChenWeight.lean` (`chenTriplesSmall`,
`chenTriplesLarge`), and notes §59.2. No frozen file is edited; all new Lean goes in new files.

**The five conditions and what replaces each.**

1. *`α ⩽ 1/6` in `V1_ratio_tendsto_gen`* (used by `switched_upper_normalisedGen`, hence by
   `switchedSumGen_upper`). `V1_ratio_tendsto` (Mertens, `MertensPowerRange.lean`) needs `a ⩽ b`
   for `V₁(x^b)/V₁(x^a) → a/b`. For `α > 1/6` apply it with `a = 1/6`, `b = α` and invert the
   limit (non-zero). **New general version** `V1_ratio_tendsto_all` for every `0 < α`; the proof
   of `switched_upper_normalisedGen` is repeated verbatim with it (`switched_upper_normalisedGenL`).
   *Consistency:* for `α ⩽ 1/6` the statement of `V1_ratio_tendsto_gen` is a corollary.
2. *`α < β` strict.* It enters `chenSmallGen_upper` / `chenMainSmallGen_combined` (the `S₂`
   integral) and `dyadicWeightedGen_ge_quant`. At `β = α` the range `[zChenGen α x, x^β)` of
   `S2Gen` is empty (`primesRange a a`), so `S2Gen α α x = 0` and the integral
   `∫_α^α` is `0`: **a `β = α` special version** (`ChenDiagonal.lean`), by definition, no sieve.
   The counting lemma `dyadicWeightedGen_sub_exc_le` already takes `α ⩽ β`.
3. *`α + β ⩽ 499/1000` and `β ⩽ θ − α`.* These are the side conditions of the `S₂` upper bound
   only. At `β = α` there is no `S₂` bound, so they disappear. For `j = 0`: `chenTriplesSmall`
   requires `z ⩽ p₁ < y ⩽ p₂` with `z = ⌈x^α⌉`, `y = ⌈x^β⌉`, which is empty at `β = α`, so
   `T₀ = 0` (**special version**, from the definition).
4. *`α ⩽ 1/5` in `box_mem_zero_gen`, `box_mem_one_gen`, `switchedWGen_ge_gen`.* At `β = α` only
   `j = 1` is used. The `j = 1` box `[x^{1995/6000}, x^{1996/6000}) × [x^{1997/6000}, x^{2002/6000})`
   lies in the `T₂` triples of `(α, β)` when `β ⩽ 1995/6000` (the condition `x^β ⩽ p₁`) and
   `α ⩽ 2002/6000` (the condition `x^α ⩽ p₃`, `p₃ ⩾ x^{1 − 3998/6000}`). **New general version**
   `box_mem_one_genL`, `switchedWGen_geL` with exactly these two bounds. *Recorded restriction:*
   this box serves `α = β ⩽ 1995/6000 = 0.3325`, slightly below `1/3`; the brief's `α ⩽ 1/3`
   would need a box that depends on `α`. This is a property of the chosen box, not of the
   problem; `3/11 ≈ 0.2727` is well inside. The `j = 0` box still needs `α ⩽ 1/5` (its `p₁`
   range sits below `x^{1/4}`), so the `β > α` assembly keeps `α ⩽ 1/5`, which suffices for the
   consistency check at `(1/8, 3/10)`.
5. *The level `499/1000`.* `chenMainSmallGen_combined` derives the `S₁` lower bound at level
   `499/1000` internally. The new assembly takes the `S₁` lower bound **as an input** at a level
   parameter `θ₁` (below). The `S₂` upper bound (for `β > α`) and the switched upper bound keep
   the library's level `499/1000` (the switched sieve is at `(x^{1/6})^{2.994}`); only the `S₁`
   level moves. This is what Brief 108 supplies.

**The shape of the new assembly's inputs (decision).** Option (a), as the brief recommends: the
`S₁` lower bound enters as the abstract hypothesis

`hS1 : ∀ η > 0, ∀ᶠ x in atTop, X₁(x)·V₁(x^α)·(2e^γ·f₀(θ₁/α) − η) ⩽ S1Gen α x`,

exactly the conclusion shape of `chenMainGen_lower` (at `θ₁ = 499/1000`) and of
`chenMainGenWF_lower` (at any `θ' < θ`, under `H`). It is dischargeable by either. Option (b)
(`H` itself as the premise) was rejected: it would tie the whole assembly to `H` and make the
consistency check against Brief 102 (which uses no `H`) impossible. The only place `H` appears is
the last theorem, `chenCount311_lower_of_margin`, where `hH` is an explicit premise and `H` stays
open.

**The abstract core.** One arithmetic lemma carries the budget in all versions: given `hS1`, an
`S₂` upper bound `S2Gen ⩽ X₁V₁(2e^γ I + η)`, a switched upper bound
`½T₀ + T₁ ⩽ X₁V₁·2e^γ(B + η)`, and `c + 2B ⩽ 2f − I`, eventually
`vConst·2e^γ·c/4·x/(log x)² ⩽ dyadicWeightedGen α β x` (the budget split `c/8, c/8, c/16` of
Brief 102, in the same units). The `β > α` and diagonal assemblies are instances (`I` is the
`S₂` integral, resp. `0`); `ChenAssemblyL.lean` states both.

**Consistency checks (as theorems).**

* WS1: the existing `switchedSumGen_upper` (`α ⩽ 1/6`) re-derived from the `α ⩽ 1/5` version.
* WS3: at `β = α` and `θ₁ = 499/1000`, `2·chenMarginGen α α (1/1000)` equals the diagonal margin
  with `D₁ = δ₂(α)` (`chenDelta1Gen α α = 0` since the interval is empty).
* WS4: `chenCountGen_lower_of`'s statement derived from the level-parameter `β > α` assembly at
  `θ₁ = 499/1000` with `hS1` from `chenMainGen_lower`; hence `chenCount8_lower_of`'s statement
  again. No level-`1/2` diagonal instance exists to rederive: `α = β = 1/8` is not admissible
  (`4α = 1/2 < 201/200`), so the `β > α` consistency is the check.

**What Brief 110 must supply.** The rigorous value of `f₀(579/1000 · 11/3)` (a lower bound), the
`j = 1` grid sum `D₁` at resolution `1/400` and the density bound for `W₁`, and the margin
inequality `c ⩽ chenMarginDiagL (3/11) (579/1000) D₁`. The reviewer's Brief 108 note: at `θ' =
577/1000` the grid margin at `3/11` is below budget at `1/400`; `579/1000` is the level to use,
which `chenMainGenWF_lower` allows (`579/1000 < 29/50`, ratio `6369/3000 ∈ [2, 6]`).

## §65 Brief 110: the j = 1 density grid at (3/11, 3/11), the margin at level 579/1000, and the count with every prime factor at least X^{3/11}, conditional on H

**Conclusion (Brief 110).** `chenCount311_lower_of` states, **conditional on `H =
wellFactorableLevel_obligation (29/50)`**, that for all large `X` the number of primes
`p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at least `X^{3/11}` is at
least `vConst · (2e^γ)/1600 · X/(log X)²`, the constant `K` of Theorem 41. **`H` is open**: it is
a well-factorable distribution hypothesis for `2p + 1` (the weights of Brief 104 at level `θ_H =
29/50`), it is not proved in this project, and no proof of it is known to us for the residue class
`−2̄ mod q` (the known theorems of this type are for fixed residues `a` with `(a, q) = 1`
uniformly in `q`, not this shape). Without `H` the exponent `3/11` is not reached by anything in
the library; the unconditional exponent remains `13/96` (`chenCount1396_lower`). The result is
therefore not unconditional, not a count of Sophie Germain primes, and not evidence toward the
Sophie Germain conjecture. The literature attributes the exponent `3/11` to Friedlander–Iwaniec
(opened and read at the page in Brief 103); this is a conditional formal derivation along this
project's own route and says nothing about their method.

**What Brief 110 discharged.** The two numerical premises of Brief 109's
`chenCount311_lower_of_margin`, with no new hypothesis and no `sorry`: (1) the mass bound,
`switchedMass311_le` (conditional on `siegelWalfisz_obligation`) and `switchedMass311_le_proved`
(no premises), `∀ η > 0, eventually switchedWGen (3/11) (3/11) 1 x ⩽ (D₁³¹¹ + η)·2x/log x`, with
`D₁³¹¹ = 8484/100000`; (2) the margin, `chenMargin311_ge`, `1/100 ⩽ chenMarginDiagL (3/11)
(579/1000) D₁³¹¹`, no premises. The only open premise of the final theorem is `H`.

**Level choice.** The level used for `H` is `θ_H = 29/50 = 0.58`; Brief 104 computed the minimal
level `289/500 = 0.578` (the smallest `θ` for which the margin at `α = 3/11` is positive with the
grid at resolution `1/400`), and `29/50` leaves room for the error term `E` of Iwaniec's lower
sieve (§62). The lower sieve is applied at `θ' = 579/1000 < 29/50`, the level the reviewer's
Brief 108 note fixed (at `577/1000` the grid margin is below budget at `1/400`).

### §65.0 The grid and the margin (WS1–WS3)

**The grid** (`SwitchedGrid311.lean`). Only `j = 1` matters on the diagonal (`T₀ = 0`, Brief
109). With the frozen cover threshold `201/200` (`four_mul_add_three_lt_of`; the default `Tc` of
`tools/chen_exponent/frontier.py`) a triple of `T₂` has `x^{3/11} ⩽ p₁ ⩽ p₂` and `p₁p₂² ⩽ 4x +
3 < x^{201/200}`, so `p₁ < x^{201/600}`, and `p₂ < x^{(201/200 − a)/2}` for `p₁ ⩾ x^a`.
Resolution `1/400`: columns `aᵢ = max(3/11, (109 + i)/400)`, `i < 25` (`a₀ = 3/11`, `a₂₅ =
201/600`); column `i` has rows `min(max(aᵢ, (109 + i + k)/400), (201/200 − aᵢ)/2)`, `k ⩽ Kᵢ`, `Kᵢ
= (76 − 3i)/2`, starting at the column's own `aᵢ` since `p₂ ⩾ p₁`, the last row ending exactly at
the cover bound. **25 columns, 494 cells**; every box has `a_{i+1} + b_{i,k+1} ⩽ 0.67125 ⩽ 7/10`.
The grid sum is proved by one `norm_num` lemma per column: exact value `0.0848328879…` (the sum
of column upper bounds at nine decimals is `0.084832903`), Lean bound `8484/100000`.
**Evidence:** `tools/chen_exponent/run_grid311.py` computes the sum of the per-column formulas in
exact rational arithmetic and asserts that it equals `frontier.py`'s `grid_sum_exact` on the same
`(25, 494)` grid (equal as rationals), that the last row of each column reaches `(201/200 −
aᵢ)/2`, and that the box maximum is `0.67125`. For comparison the exact density is
`δ₂(3/11) = 0.076201`; the grid sum is about `11%` above it, against the `19%` the margin
tolerates (`D₁ ⩽ 0.090827` for `c = 1/100`, the reviewer's interval computation).

**The mass bound** (`switchedMass311_le`, `switchedMass311_le_proved`). `switchedWGen_le_gridCol`
at `(3/11, 3/11)`, `j = 1`, with this grid; its side conditions are discharged explicitly
(`0 < aᵢ ⩽ aᵢ₊₁`, `0 < bᵢₖ ⩽ bᵢ,ₖ₊₁`, `aᵢ₊₁ + bᵢ,ₖ₊₁ ⩽ 7/10`, and the cover `cover311`).

**The margin** (`ChenMargin311.lean`). `s = θ₁/α = 6369/3000 = 2.123 ∈ [2, 4]`, so `f₀(s) =
log(s − 1)/s = log(3369/3000)/s`; `log(1.123) ⩾ 0.116` by `two_mul_le_log_of` (true value
`0.1160037…`). `6·(499/1000) = 2.994 ⩽ 3`, so `F₀(2.994) = 1/2.994` exactly. Then `2f₀(s) ⩾
0.109279`, the switched part `2·6α·F₀·D₁³¹¹ ⩽ 0.092738`, and the excess is `⩾ 0.016541` against
the budget `1/100` (doubled units): **slack about `0.0065`**. The brief's decision point (a margin
below `1/100`) does not apply; `α`, `θ_H` and `θ₁` were not changed.

### §65.1 The count (WS4)

`chenCount311_lower_of hH` is `chenCount311_lower_of_margin` (Brief 109) at `c = 1/100` (so
`c/(1/100) = 1`) with `D₁ = D₁³¹¹`, `switchedMass311_le_proved` and `chenMargin311_ge`;
`chenCount311_lower_of_omega` unfolds `IsAlmostPrime 2 (2p + 1)` to `2p + 1 ≠ 0 ∧
(2p + 1).primeFactorsList.length ⩽ 2`. `chenCount311` names the count (`chenCount311_eq` by
`rfl`). **Unconditional** (no `H`): `chenCount311_le_chenCount1396` for `X ⩾ 1` (a prime factor at
least `X^{3/11}` is at least `X^{13/96}`) and the chain down to `chenCount`; these only compare
counts and give no lower bound at `3/11`. `SanityChen311.lean` pins `chenCount311 10 = 3`.

### §65.2 Where the project stands (the five Job 1 briefs)

Job 1, the chain from `H` to the `3/11` count, is complete: Brief 105 (Iwaniec's boxed Rosser
weights, Lemma 1; 1,671 lines), Brief 107 (the main terms; 1,429), Brief 108 (the instance for
`2p + 1` and the remainder bound by `H`; 877), Brief 109 (the mechanical generalisations; 734)
and Brief 110 (this brief; 569), 5,280 lines in all (Brief 106 was the survey of the `openai/math`
release and no Lean). **Job 2, proving `H`**, is untouched: it needs the Kuznetsov–Deshouillers–
Iwaniec theory and well-factorable distribution theorems, none in mathlib, and is costed at
roughly 35–80 briefs with very high uncertainty (§59.5); no partial discharge reaches `289/500`.
Brief 110 does not start it.

## §66 Brief 111: freezing Job 1 and opening the research programme on `H`

**Conclusion.** Three answers, each with its source, and none a proof of `H`. **(1) Fixed class (§66.1): `H` as encoded is stronger than what the opened fixed-class theorems give.** `H` asks for arbitrary coefficients at one split with total level `0.5795`; the strongest opened single-split statements, BFI I Theorem 8 (p. 208) and Maynard I Theorem 1.1 (p. 3), reach `29/56 ≈ 0.518` and `11/21 ≈ 0.524`. The well-factorable theorems (`4/7`, `7/12`, `3/5`, `66/107`) are about a different class of weights and their proofs choose the split per piece. A separate defect, that the encoded `H` is false for every `θ` because `ε` is unrestricted, has the candidate correction C1 (`ε < θ`), consumed unchanged by the library at `ε = 1/2000`; the strength defect has candidates C2a and C2b, neither adopted. Whether a published theorem covers the sieve's own lower-bound weights at `0.5795` is **not settled**. **(2) The class `−2̄` (§66.2): not settled.** The Deshouillers–Iwaniec paper was opened (GDZ scan); Theorem 12 (p. 237) accepts arbitrary coefficients, and by our analysis the sign, the doubled modulus and the coefficient `2n` fit it, with the numerator kept small by `S(2̄m, n; q) = (−1)^m S(m, 2n; 2q)`; the even values of the smooth variable `d` do not fit as printed. The level obstruction of (1) comes first. **(3) Job 2 costing (§66.3):** about `40–100` briefs, dominated by the spectral input, very high uncertainty; the Maynard II and Lichtman 2309.08522 routes need no Deligne; the suggested first node is a records brief fixing the exact hypothesis, not Lean. The decision is Alby's. Job 1 (Briefs 105–110) is frozen; the `X^{3/11}` count stays conditional on `H`.

*Everything in this section is a records result. No Lean declaration was added or changed, `H` is not proved, nothing here is evidence toward the Sophie Germain conjecture, and nothing is called new. "Shown in [source, page]" means the statement was opened at that page in this brief; "our analysis" means it is ours and is not from a source; "not settled" means neither.*

### §66.1 Question 1: does a fixed-class theorem give `H`? (WS2)

**0. What `H` is, as encoded.** `wellFactorableLevel_obligation θ` (`WellFactorableHyp.lean`, line 104)
fixes `ε`, lets the hypothesis choose **one** split exponent `μ`, and then asks, for every
`z ⩽ x^{(θ−ε)/2}` and **all** coefficient sequences `a, b` of the class `IwaniecCoeff` (`|a_m| ⩽ 1`,
supported on squarefree `m < M = ⌈x^μ⌉` whose prime factors are odd and `< z`; likewise `b` on
`n < N = ⌈x^{θ−ε−μ}⌉`), for the bound
`|Σ_{m<M} Σ_{n<N, (m,n)=1} a_m b_n r(mn)| ⩽ C·X/(log x)^A`, with `r(d)` the remainder of the
count of primes `p ∈ (x, 2x]` with `d | 2p + 1` (unweighted count minus `(1/φ(d))·X`, `X` the
log-weighted total). The coefficients sit on the **moduli** `m, n`, not on the integers being
counted; the modulus `mn` is a convolution of two arbitrary sequences at **one** split.
Our analysis of the shape: it is a "bilinear in the moduli, one split, arbitrary coefficients"
statement.

**`H_fixed(a)`** (the brief's definition): the same statement with `d | 2p + 1` replaced by
`p ≡ a (mod d)` for one fixed integer `a`, `(d, a) = 1`, the same coefficient class, split,
lengths and error. (Our analysis: `H` itself is **not** `H_fixed(a)` for any `a`, because
`d | 2p + 1` is the class `−2̄ (mod d)`, which depends on `d`; §66.2 treats that.)

**1. The statements, as opened** (page = printed page).

| Source, statement | Weights on the moduli | Level | Class | Error |
|---|---|---|---|---|
| BFI I, Acta Math. 156, **Theorem 8** (p. 208) | arbitrary `γ_{q₁}, δ_{q₂} ≪ τ(·)^B`, `q₁ ⩽ x^{θ₁}`, `q₂ ⩽ x^{θ₂}`; **one split, arbitrary coefficients** | `θ₁ < 1/3`, `θ₂ < 1/5`, `5θ₁ + 2θ₂ < 2`, `θ₁ + θ₂ < 29/56` | fixed `a ≠ 0`, `(q₁q₂, a) = 1` | `≪ x·𝓛^{−A}`, for `ψ` (the text of `ψ(x; q₁q₂, a) − x/φ(q₁q₂)`) |
| BFI I **Theorem 9** (p. 208) | absolute values over `q ⩽ Q` inside a sum over `r ⩽ R`; `R < x^{1/10−ε}`, `QR < x𝓛^{−B}` | `QR` up to `x·𝓛^{−B}` for `R < x^{1/10−ε}` | fixed `a ≠ 0` | `≪ x𝓛^{−A}` |
| BFI I **Theorem 10** (p. 209) | `λ(q)` **well factorable of level `Q`** (definition p. 208: for **every** `Q₁Q₂ = Q` there are `λ₁, λ₂`, `|λ_i| ⩽ 1`, supported on `[1, Q_i]`, with `λ = λ₁ ∗ λ₂`) | `Q = x^{4/7−ε}` | fixed `a ≠ 0` | `≪ x𝓛^{−A}` for `ψ` |
| Maynard I, arXiv 2006.06572, **Theorem 1.1** (p. 3) | absolute values over all `q₁ ⩽ Q₁`, `q₂ ⩽ Q₂`, `(q_i, a) = 1` (so any `1`-bounded coefficients at **one split**) | `Q₁Q₂² < x^{1−100ε}`, `Q₁¹²Q₂⁷ < x^{4−100ε}`, `Q₁²⁰Q₂¹⁹ < x^{10−100ε}` | fixed `a ∈ ℤ` | `≪_{a,ε,A} x/(log x)^A` for `π` |
| Maynard II, arXiv 2006.07088, **Theorem 1.1** (p. 2) | **triply well factorable** of level `Q`: for every `Q = Q₁Q₂Q₃` a factorisation (Definition 2) | `Q ⩽ x^{3/5−ε}` | fixed `a ∈ ℤ` (stated for `a ∈ ℤ`; "fixed positive integer", p. 6) | `≪ x/(log x)^A` |
| Maynard II **Theorem 1.2** (p. 3) | the well-factorable **upper-bound** linear-sieve weights `λ⁺` of level `D` | `D ⩽ x^{7/12−ε}` | fixed `a ∈ ℤ` | `≪ x/(log x)^A` |
| Maynard II **Proposition 8.2** (p. 19) | arbitrary `1`-bounded `λ^{(1)}, λ^{(2)}, λ^{(3)}` at **one given triple** `(Q₁, Q₂, Q₃)`, with `Q₁ ≲ N/x` and three further conditions in `N, Q_i` (the display is partly cut in the cached text) | ranges, not a single level | fixed `a` | `≪ x/(log x)^A` |
| Lichtman, arXiv 2309.08522, **Corollary 1.5** (p. 3) and **Theorem 1.7** (p. 4) | triply well factorable of level `x^ν` | `ν < 66/107 ≈ 0.617` (Cor. 1.5); (1.6) uniform in `0 < |a| < x^δ`, (1.7) in `|a| < x^{1+δ}` at the lower level `(5−δ)/8 − ε` | fixed nonzero `a` (uniform in `|a| < x^δ`) | `≪ x/(log x)^A` |
| Lichtman 2309.08522 §7 / **Proposition 6.6** (p. 28, as recorded in §58.1; footnote 7, p. 6, read now) | Iwaniec's **modified** linear-sieve weights `λ̃_q`, "not triply well-factorable, but … well-factorable" (p. 6, fn. 7) | `7/12 ≈ 0.583` up to `66/107`, "depending on the anatomy" of `q` (p. 6) | fixed `a` (used with `a = −2` in the application) | as above |

(Maynard I Theorem 1.1 is stated with absolute values, which dominate any bilinear form with
`1`-bounded coefficients; BFI I Theorem 8 is stated with explicit arbitrary coefficients. Both
are **single-split, arbitrary-coefficient** statements, the shape of `H`.)

**2. Does any of them imply `H_fixed(a)`?** The level `H` needs is the effective level
`θ − ε = 29/50 − 1/2000 = 0.5795` (the library instantiates `H` at `ε_H = 1/2000`,
`ChenMainTermsWF.lean:193`; the sieve level is `θ' = 579/1000`).

- *Single-split theorems.* The largest total `θ₁ + θ₂` Theorem 8 allows is **`29/56 ≈ 0.5179`**
  (the stated constraint). The largest total `μ + ν` with `Q₁ = x^μ`, `Q₂ = x^ν` allowed by
  Maynard I Theorem 1.1 is **`11/21 ≈ 0.5238`** at `(μ, ν) = (1/21, 10/21)` (a linear
  programme over (1.3)–(1.5); it agrees with the source's "moduli `q < x^{11/21}`", p. 3).
  Both are **below `0.5795`**. So, **neither implies `H_fixed(a)`, at any `μ`**; their
  hypotheses on the levels fail for the level `H` asks for. (Shown in BFI I p. 208 and
  Maynard I p. 3; the arithmetic is ours.)
- *Well-factorable theorems* (BFI I Theorem 10, `4/7 ≈ 0.5714`; Maynard II Theorem 1.1, `3/5`;
  Lichtman Corollary 1.5, `66/107`). Their hypothesis is a property of the sequence `λ` (a
  factorisation at **every** split). `H` is a statement about **every** convolution
  `a ∗ b` at **one** split, a different class. Our analysis: `H_fixed(a)` at a level `L`
  *implies* the conclusion of Theorem 10 at that level for those `λ`, at the chosen split
  (take `λ₁, λ₂` for that split); the converse fails, since a convolution of two sequences
  supported on primes of size `Q₁` and `Q₂` has no factorisation at a split with `Q₁' < Q₁`
  (a number with two prime factors of sizes `Q₁, Q₂` factors only as `1·q`, `p₁·p₂`, `q·1`).
  So a well-factorable theorem **does not directly give** `H_fixed(a)`. Its **proof** works
  piece by piece with a split chosen for each piece: in BFI I §17 (p. 249) the proof of
  Theorem 10 applies Theorems 1 and 2 with `R = x^{−ε}N` and `Q ⩽ x^{4/7−4ε}N^{−1}` (as read from the
  scan), so the split depends on the piece's size `N` ((17.1)–(17.2), p. 249); in Maynard II §8 (the proof of Proposition 5.1, after Proposition 8.2, pp. 19–21) the split is
  `Q₁ ≈ N`, `Q₂ ≈ Q/x^{2/5}`, `Q₃ = x^{2/5}/N`, up to powers of `x^ε` (the exponents are
  partly garbled in the cached text), again a function of `N`.
  A **single** split `(M, N)` therefore uses the proof only for the pieces whose size fits that
  split. Whether the remaining pieces (those with the other sizes) can be given a bound at
  the same split is **not settled** by these sources.
- *The sieve's own weights.* Iwaniec 1980 Theorem 1 (p. 309, read in Brief 104, §59.0) has
  remainders `Σ_l Σ_m Σ_n a^ν_{m,l} b^ν_{n,l} r(𝒜, mn)` with coefficients **depending on
  `M, N, ε`**, bounded by `1`, and with `M, N` free subject to `MN = D`. So the sieve needs the
  distribution bound for **its own** coefficients at a split it may choose, not for arbitrary
  ones. Maynard II (p. 3) and Lichtman 2309.08522 (p. 6, fn. 7) state that Iwaniec's
  (modified) weights are well factorable; levels `7/12` (Maynard II Theorem 1.2, upper weights)
  and `7/12 … 66/107` (Lichtman Proposition 6.6) reach `0.5795`. Whether they cover the
  **lower**-bound weights the project's count needs, with the same coefficient structure
  (squarefree, odd primes `< z`) and for the class `−2̄`, is **not settled** here.

**3. The smaller differences.**
- *Weighted total `X`.* `H` bounds by `C·X/(log x)^A` with `X = Σ_{n∈[x,2x)} 1/log(n+1)`, the
  log-weighted total; the opened statements bound by `x/(log x)^A` for `ψ` or `π`. `X ≍ x/log x`,
  so the two differ by one power of `log x` and the saving `(log x)^{−A}`, `A` arbitrary,
  absorbs it for every `A`; **does not matter** (our analysis).
- *Count vs. `ψ`.* `H` counts primes (unweighted); BFI I Theorems 8–10 are for `ψ`. Partial
  summation moves between them with a change of `A`; **does not matter** (standard; not
  checked in a source here).
- *Coprimality `(m, n) = 1`.* In `H` the sum is restricted to `(m, n) = 1`; Theorem 8 has
  `(q₁q₂, a) = 1` instead and no condition between `q₁` and `q₂`. A coprimality condition is
  removed by Möbius inversion at a cost of a divisor-function loss, **if** the coefficient
  class is stable under it; for `IwaniecCoeff` it is, in the squarefree case, since
  `1_{(m,n)=1} = Σ_{e | (m,n)} μ(e)` and `e` is a divisor of squarefree `m` and `n`. Our
  analysis; the loss is `τ`-power and absorbed by the `(log x)^{−A}`.
- *Squarefreeness and support below `z`.* These are **restrictions** of the coefficient
  class, so they only make `H` weaker than "arbitrary coefficients" and never matter for
  the implication direction `source ⇒ H_fixed`.
- *`(d, a) = 1`.* For `H_fixed(a)` with `a ≠ 0` the sources assume `(q, a) = 1`; if
  `d` has a prime factor dividing `a`, the class is empty or the condition fails; for `H` itself
  `(d, 2) = 1` is automatic since the prime factors of `m, n` are odd.

**4. Candidate corrections (candidate correction, not adopted).** Two independent defects.

*C1 — the quantifier defect (finding F6, `docs/corrections.md`, Brief 111).* As encoded `H`
is false for every `θ`, because `ε` ranges over all positive reals, and for `ε ⩾ θ` no `μ`
with `0 < μ < θ − ε` exists. The statement Iwaniec's theorem needs only has `0 < ε < 1/3`
(Theorem 1, p. 309). Candidate, Lean-ready:
`∀ ε : ℝ, 0 < ε → ε < θ → ∃ μ : ℝ, 0 < μ ∧ μ < θ − ε ∧ …` (everything else as now).
*Consumption.* `ChenMainTermsWF.lean:193–195` does `obtain ⟨μ, hμ0, hμθ, hHA⟩ := hH εH hεH0`
with `εH = (θ − θ')/2 = 1/2000`; with C1 the call is `hH εH hεH0 hεHθ` with
`hεHθ : εH < θ`, which `norm_num` proves from `θ = 29/50`. **Nothing else in
`IwaniecInstance.lean` or `ChenMainTermsWF.lean` mentions `ε` of `H` (our reading of the two
files); consumption goes through with that one added argument.**

*C2 — the strength defect (this question).* `H` asks for arbitrary coefficients at one
split at level `0.5795`. The opened single-split theorems stop at `0.518` and `0.524`
(item 2). Two candidate restatements:
- **C2a (the sieve's own coefficients, at the chosen split).** Replace "for all `a, b` of class
  `IwaniecCoeff`" by "for the coefficient sequences `a^ν_{m,l}, b^ν_{n,l}` that Iwaniec's
  Theorem 1 produces" (a named predicate on the sieve's weights). *Consumption:* this needs
  the weights of `IwaniecWeights.lean`/`IwaniecSplit.lean` to be exhibited as such
  coefficient sequences; the library's `iwaniecSieve_lower` consumes `bilinearRemainder`
  with `IwaniecCoeff` hypotheses (Brief 105, 107), so the step "the actual weights are
  `IwaniecCoeff` at the split" is what a C2a would be applied to. **That is what the library
  already proves for the boxed weights, but whether it yields a statement a published theorem
  covers is not settled** (Lichtman's `λ̃^±` are Iwaniec's *modified* weights, a variant; the
  match with the project's boxed weights has not been checked).
- **C2b (a well-factorable form).** Replace by "for every `λ` well factorable of level
  `x^{θ−ε}`" (BFI I definition p. 208). *Consumption does **not** go through as written*: the
  library needs the remainder for the sieve's weights as a bilinear form at one `(M, N)`, and
  would need an additional lemma that the boxed weights are well factorable of that level, which
  is not in the library and not proved here.
The levels in the table show C2 is the only direction in which a published statement
(`7/12`, `66/107`, for Iwaniec-type weights, fixed class) could be matched to `0.5795`; nothing
is claimed beyond that.

**Conclusion of WS2: `H` as encoded is stronger than what the opened fixed-class theorems
give.** For the single-split, arbitrary-coefficient form that `H` states, the strongest opened
statements (BFI I Theorem 8, Maynard I Theorem 1.1) reach total levels `29/56` and `11/21`,
below `0.5795`; the well-factorable theorems reach `4/7`, `7/12`, `3/5`, `66/107` but are
statements about a different class of weights, and their proofs choose the split per piece.
Candidate corrections: C1 (a one-line repair of a separate defect, consumed unchanged) and C2a/C2b
(not adopted; C2a would need the match of the project's weights with the weights a published
theorem covers, C2b would need a new lemma). **Not settled:** whether a fixed-class theorem
covers the sieve's own lower-bound weights at level `0.5795`.

### §66.2 Question 2: the class `−2̄ (mod q)` (WS3)

**0. The Deshouillers–Iwaniec paper was opened.** J.-M. Deshouillers and H. Iwaniec, *Kloosterman
sums and Fourier coefficients of cusp forms*, Invent. Math. 70 (1982/83), 219–288. Attempts, in order:
(1) EuDML `eudml.org/doc/142900` (a guessed id): a different paper; (2) EuDML full-text search for
the title: no result in the returned page; (3) `link.springer.com/article/10.1007/BF01390728`:
HTTP 503; (4) the Göttingen Digitalisation Centre (GDZ) volume `PPN356556735_0070`: the IIIF
manifest `manifests.sub.uni-goettingen.de/iiif/presentation/PPN356556735_0070/manifest` is served,
lists the paper as range `LOG_0018` and its section 1 as `LOG_0020`, and the per-section PDF
`gdz.p.sub.uni-goettingen.de/download/pdf/PPN356556735_0070/LOG_0020.pdf` downloaded (17 pages, an
image scan, no text layer, rendered and read). It is in the gitignored `tmp/b111/` and is not
committed. **Section 1 (pp. 223–239) was read; sections 2–9 (the proofs) were not.**

**1. The Deshouillers–Iwaniec statements, as opened.**
- *Theorem 2* (p. 230), the large sieve inequalities for Fourier coefficients of cusp forms and
  Eisenstein series: each of three expressions is majorised, up to a constant depending on `ε`,
  by `(K² + μ(𝔞)N^{1+ε})‖a_N‖₂²` (`μ(𝔞)` as in their (1.1)).
- *Theorem 10* (p. 236): `C, M, N, R, S > 0`, a `C^∞` weight `g(c, m, n, r, s)` supported in
  `[C, 2C] × (0, ∞)⁴` with `|∂^{ν₁+…+ν₅} g| ≪ c^{−ν₁}m^{−ν₂}n^{−ν₃}r^{−ν₄}s^{−ν₅}` ((1.53)), arbitrary
  complex `a_m`, `b_{n,r,s}`, and
  `ℒ^±(C,M,N,R,S) = Σ_{r∼R, s∼S, (r,s)=1} Σ_{0<n⩽N} Σ_{m⩽M} a_m b_{n,r,s} Σ_{(c,s)=1} g(c,m,n,r,s) S(m r̄, ±n; sc)`;
  then `ℒ^± ≪_ε (CMNRS)^ε L(C,M,N,R,S)‖a_M‖₂‖b_{N,R,S}‖₂` with
  `L² = SR (S²RC² + MN + SMC²)(S²RC² + MN + SNC²)/(S²RC² + MN) + S²C³√((SR + N)RM)` ((1.56)).
- *Theorem 12* (p. 237): `C, D, N, R, S > 0`, arbitrary complex `b_{n,r,s}`, a weight `g(c, d, n, r, s)`
  supported in `[C, 2C] × [D, 2D] × (0, ∞)³` satisfying (1.53), and
  `𝒦(C,D,N,R,S) = Σ_{R<r⩽2R, S<s⩽2S, (r,s)=1} Σ_{0<n⩽N} b_{n,r,s} Σ_{c} Σ_{d, (rd, sc)=1} g(c,d,n,r,s) e(n·\overline{rd}/(sc))`
  (`\overline{rd}` a solution of `rd·\overline{rd} ≡ 1 (mod sc)`). Then
  **`𝒦 ≪ (CDNRS)^ε K(C,D,N,R,S)‖b_{N,R,S}‖₂`, `K² = CS(RS + N)(C + DR) + C²DS√((RS + N)R) + D²NRS^{−1}`**,
  the implied constant depending on `ε` alone. This is BFI I's Lemma 1 (p. 210), which cites it
  as `[2, Theorem 12]` and prints the same `𝒦`, `K` (shown in BFI I p. 210).
- *The dependence on the class is through `N` only.* Both theorems bound over **all** `n ⩽ N`
  with **arbitrary** coefficients, and `N` enters `K²` linearly (in `CS(RS + N)(C + DR)` and in
  `D²NRS^{−1}`) and under a square root.

**2. Where the class `a` enters a BFI-type proof, as opened.**
- BFI I p. 207 (stated): "the parameter `a` is now forced to be (more or less) fixed". Maynard I
  p. 2: the Deshouillers–Iwaniec estimates "require us to only consider the situation when `a` is
  fixed (or a small power of `x`)".
- BFI I §3 (pp. 214–216): the congruence `mn ≡ a (mod qr)` after Cauchy's inequality;
  Poisson summation in `m` (Lemma 2, pp. 210–211, phases `e(−ah/q)`); Linnik's dispersion
  `𝒮 = 𝒮₁ − 2𝒮₂ + 𝒮₃`.
- BFI I §8 (pp. 223–224): the sum is arranged as `ℳ(C, D, K, H, Q) = Σ_c Σ_d Σ_k Σ_h Σ_q a(h,q)
  e(a h k \overline{·}/…)`, and **Lemma 6 (p. 224)** applies Lemma 1 to
  `𝒦(C, D, |a|HKQ, Q², 1)` with coefficients `B_{nr}` summed over `a k (h₁q₂ − h₂q₁) = n`
  (read from the text of p. 224; the display is cut in the scan's OCR). So the **numerator `a`
  makes the `n`-range `N = |a|HKQ`** (shown in BFI I p. 224), and (8.4) is stated "the constant
  implied in `≪` depending on `ε` and `a` only".
- *The smooth ranges* (BFI I §§11–14, "Special cases"): not read in a reliable text (the OCR
  of those pages is garbled); **not settled** here.

**3. The class `−2̄` against Theorem 12, step by step** (all of this is **our analysis**; the
identities are those of §59.4, checked there numerically and by short proofs; each "fits" below
is a claim that the transformed sum has the printed shape of Theorem 12, not that the bound
then gives the needed saving).
- *Why the identity is needed.* For the class `a = −2̄ (mod qr)` the representative integer
  is of size `≈ qr/2`, so `N = |a|HKQ` becomes `≈ qr·HKQ`; since `N` enters `K²` linearly, the
  gain over the fixed-class case is lost by a factor `≈ qr ≈ x^{0.58}`. **Without the
  identity the class does not fit** (follows from the display of `N` above and `K²`).
- *The phase.* For odd `m = sc` and an integer `u`, `e(2̄u/m) = (−1)^u e(u/(2m))` (§59.4). Put
  `u = n·v` with `v` the odd representative of `\overline{rd} (mod m)`. When `rd` is odd, `v` is
  also the inverse of `rd` modulo `2m` (it is odd and congruent modulo `m`), so
  `e(2̄ n \overline{rd}/(sc)) = (−1)^n e(n·\overline{rd}/(2sc))`.
- **Step A, the sign `(−1)^n`.** It is a function of `n`, absorbed into `b_{n,r,s}`; `‖b‖₂` is
  unchanged; Theorem 12 allows arbitrary complex `b_{n,r,s}` (p. 237). **Fits, by our
  analysis** (the arbitrariness of `b` is shown in DI p. 237).
- **Step B, the modulus `2sc` and the coefficient.** `2sc = s′c` with `s′ = 2s`: a change
  of the range `S ↦ 2S` with `b` supported on even `s′`, and the numerator stays `n` (the
  identity turned the factor `2̄` into the modulus, not into the numerator). The bound
  `K` is polynomial in `S`, so the loss is a constant. For the form `S(2̄m, n; q) =
  (−1)^m S(m, 2n; 2q)` the coefficient `2n` is likewise absorbed by `b`. **Fits, by our
  analysis.**
- **Step C, the parity of the smooth variable `d`.** In Theorem 12 the condition
  `(rd, s′c) = 1` with `s′` even forces `rd` odd, so **only odd `d` occur** in the form
  above. In the sum from the proof, `d` ranges over a smooth interval with both parities. For
  even `d` the phase is `e(2̄ n \overline{rd}/(sc))` with `rd` even and the inverse of `rd` mod
  `2sc` does not exist, so the identity above does not give the printed shape; writing
  `d = 2^k d′` repeats the problem with `2̄^{k+1}`. A parity restriction on `d` cannot be
  imposed through `g`, because `1_{d even} g = ½(1 + (−1)^d)g` and `(−1)^d = e(d/2)` violates
  the derivative bounds (1.53). **Does not fit as printed; not settled** whether the 2-adic
  splitting `d = 2^k d′` closes it with a loss polynomial in `2^k` and a trivial bound for large `k`
  (our expectation, not shown).
- **Step D, the ranges.** With Steps A–C the `K`-bound used is the same function of
  `(C, D, N, R, S)` up to constants, with `N` as for a fixed class. **Fits, by our analysis,
  conditional on Step C.**
- **Theorem 10/11** (p. 236), used when the weight depends on `m` as `S(m r̄, ±n; sc)`: the
  identity turns `S(2̄m, n; q)` into `(−1)^m S(m, 2n; 2q)`; `(−1)^m` goes into `a_m`, `2n` into
  `n`, and `2q` is a modulus `s′c` with `s′` even, as in Step B. **Fits, by our analysis,
  with the same parity caveat on the variable that carries the inverse.**

**4. The `{2p}` alternative** (our analysis). Count `n = 2p` in the **fixed** class `n ≡ −1
(mod q)`, with `Λ(n/2)1_{2|n}`. A fixed class is what BFI I, Maynard I–II and Lichtman
2309.08522 treat (the last also uniformly for `|a| < x^δ`, Theorem 1.7 (1.6), p. 4). The
sequence is not `Λ` but `Λ(·/2)` restricted to even integers; Heath–Brown's identity (BFI I
Lemma 5, p. 211) gives `Λ(n/2)` as convolutions with the factor 2 attached to one of the
variables:
- *bilinear (type II) pieces:* the 2 goes to the coefficient removed by Cauchy's inequality
  (`α_m`, `|α| ⩽ 1`, supported on even `m`); the class stays `−1`. **Fits, by our analysis**
  (as in §58.2, §59.4).
- *type I and smooth pieces:* the smooth variable runs over even integers, a smooth sum on a
  progression mod 2; Poisson summation at modulus `2q` by the Chinese remainder theorem. **The
  same parity issue as Step C, in a different position; not settled.**
- *all-smooth special cases* (BFI I §§11–14): **not settled** (item 2).
The `{2p}` route does not need the identity (the class is fixed), but it replaces a question
about Kloosterman sums with a question about the decomposition of `1_P(n/2)`.

**Conclusion of WS3: not settled; the obstruction, if there is one, is at Step C.** By our
analysis, the class `−2̄` **fits** Deshouillers–Iwaniec Theorem 12 (p. 237) at the level of the
coefficients, the modulus and the ranges (Steps A, B, D): a sign into `b`, a doubled modulus
into `s′`, the numerator kept small by the identity. It **does not fit as printed** for the even
values of the smooth variable `d` (Step C), where the printed `(rd, s′c) = 1` and smooth
weights exclude the terms the proof produces. Whether the 2-adic splitting closes Step C, and
whether BFI's all-smooth special cases carry over, is not settled by the sources opened. Even if
it closes, §66.1 shows the level obstruction (`0.5795` against `29/56`, `11/21` for single-split
bilinear statements) is separate and comes first; the class question is secondary to it.

### §66.3 Job 2 scoping: the dependency tree, updated (WS4; no porting)

*Scoping only. Nothing below is a plan to start; the decision which node to build, if any, is
Alby's. Sizes are **our estimates**, with the band stated; none is from a source.*

**What the sources, as now opened, fix** (updating §59.5):
- *The spectral input is Deshouillers–Iwaniec Theorem 12 (p. 237), as printed in §66.2.1.* Maynard II
  quotes it as Lemma 6.12 ("This is [5, Theorem 12] (correcting a minor typo in the last term of
  `J²`)", §6); BFI I quotes it as Lemma 1 (p. 210). One statement, one bounded-shape sum.
- *Deligne.* §59.5 item 5 recorded "Maynard II and Lichtman were not checked". Now: the cached
  text of Maynard II (arXiv 2006.07088) and of Lichtman 2309.08522 contains **no** occurrence of
  "Deligne"; Maynard II's inputs are DI Theorem 12 (Lemma 6.12), the Weil bound (Proposition 5.2,
  p. 4: "following quickly from the Weil bound"), the fundamental lemma and Heath-Brown's
  identity; Lichtman uses the exceptional-eigenvalue exponent `7/64` of Kim–Sarnak (Def. 1.6,
  p. 4; the number is from the source text). Maynard I does use Deligne (its §20, Lemma 20.1, "Deligne bound", for the triple divisor
  function in progressions; "we rely crucially on Deligne's results"). So **a route through BFI I / Maynard II / Lichtman 2309.08522
  needs no Deligne** (shown by the absence in those two texts), which removes the node §59.5
  called "out of reach" for that route.
- *Which theorem a route would target.* §66.1: if the route is "fixed-class theorem for the
  sieve's own weights", the candidates are Maynard II Theorem 1.2 (`7/12`, upper weights) and
  Lichtman Proposition 6.6 (`7/12` to `66/107`, modified weights); both rest on DI Theorem 12
  plus the Weil bound.

**Mathlib at the pinned version** (`fc4f59e577fe`, rechecked by `grep` and `ls` over
`Mathlib/` for this brief; it agrees with §59.5):
- no file mentions Kloosterman sums; none is named for the Weil or Hasse bound, Kuznetsov,
  Maass or a trace formula (a loose search for those words matched only `maAss` in
  `Algebra/Free.lean`, a false hit);
- present: `NumberTheory/ModularForms/` (40 files: slash actions, `Gamma0`/`Gamma1`, cusps,
  `q`-expansions, `Petersson.lean`, holomorphic Eisenstein series in `EisensteinSeries/`),
  `Analysis/Fourier/PoissonSummation.lean`, `Analysis/SpecialFunctions/Bessel.lean`
  (the `J` Bessel function only), `NumberTheory/GaussSum.lean`, Dirichlet characters and
  `L`-series;
- absent: non-holomorphic Eisenstein series and their continuation, Maass forms, the
  hyperbolic Laplacian and the spectral decomposition of `L²(Γ₀(q)\ℍ)`, the `K`-Bessel function
  and the Kuznetsov/Bessel transforms, Kloosterman sums, the Weil bound.

**The tree.** Each node: the precise statement, what mathlib has, what is missing, size.

| node | statement needed (source, page) | mathlib | missing | size (band) |
|---|---|---|---|---|
| N1 | Heath-Brown's identity: `Λ` as a combination of `μ^{*j} ∗ 1^{*j} ∗ log`, BFI I Lemma 5 (p. 211); Maynard II Lemma 5.3 (p. 8, `k = 3`) | none | the identity; the project has Vaughan (Brief 63) | 1 (1–2) |
| N2 | the reduction to `𝒦`-sums: Cauchy's inequality in `m`, Poisson summation (BFI I Lemma 2, pp. 210–211), the divisor-in-progression estimate (Lemma 3, p. 211), Linnik's dispersion `𝒮₁ − 2𝒮₂ + 𝒮₃` (§3, pp. 214–216), Lemma 6 (p. 224), then the well-factorable bookkeeping of Maynard II Proposition 8.2 and the combinatorics of §15–§17 / Maynard II §5 | Poisson summation; character sums | the whole chain; the coprimality and squarefree bookkeeping | 6–12 (medium uncertainty) |
| N3 | the Weil bound `|S(m, n; c)| ⩽ τ(c)(m, n, c)^{1/2}c^{1/2}` and its use for the divisor function in progressions (Maynard II Proposition 5.2, from Selberg–Hooley; BFI I Lemma 3, p. 211, via Theorem 2 of [19]) | Gauss sums only | Kloosterman sums, twisted multiplicativity, the Riemann hypothesis for the curves (Stepanov is the shortest route we know; not opened) | 4–8 (high) |
| N4 | **DI Theorem 12** (p. 237) via Theorems 10/11 (p. 236) and 2 (p. 230): the large sieve for Fourier coefficients, the weighted large sieve (their §8), the Kuznetsov trace formulas for `Γ₀(q)` (their §4), Eisenstein and Poincaré series (§3), exceptional eigenvalues (§6), and the two sums of Kloosterman sums (§§7, 9) | holomorphic modular forms only | Maass forms, the spectral theory with continuous spectrum, `K`/`J` Bessel transforms, the trace formula | 25–60 (very high) |
| N5 | the main combinatorics of one route: BFI I §15–17 (pp. 247–249), Maynard II §8–9, or Lichtman §§3–6 | none | the case analysis (many pages) | 4–10 (high) |
| N6 | the match of the sieve's weights with the theorem's weights (Iwaniec's boxed vs. modified weights; §66.1 item 2, C2a) | `IwaniecWeights.lean` etc. (the project) | a statement relating them; or the hypothesis restated | 2–6 (high; a restatement of `H` is a records decision first) |
| N7 | the class `−2̄` (§66.2): the 2-adic splitting of the smooth variable or the `{2p}` decomposition | none | not settled | 1–4 (very high) |

**Total, as an estimate: roughly 40–100 briefs** (§59.5's `35–80` plus N6, N7 and the wider N5
band), dominated by N4, with very high uncertainty. The band widens at the top rather than the
bottom because two nodes that §59.5 treated as settled (the level-`0.5795` match, the class)
are now recorded as unsettled. A route through **Maynard I only** (no `7/12` or `66/107`) cannot
reach `0.5795` for the single-split form (`11/21`, §66.1), and it uses Deligne.

**The first node one would build** (a suggestion; the decision is Alby's). Not N4. The
questions §66.1 and §66.2 leave open are **statements, not proofs**: (a) a published theorem
that gives a bilinear (or well-factorable) remainder bound for the sieve's own lower-bound
weights at level `0.5795` in the class needed, and (b) the right restatement of `H`. Both are
reading-and-records work: open Iwaniec's "Rosser's sieve" (Acta Arith. 36) / the Friedlander–
Iwaniec weights, and Lichtman 2309.08522 §7.2 (not read in this brief), and write the exact
hypothesis a sieve with those weights consumes. Size: about one records brief, no Lean. Only
after (a) and (b) is settled would the first Lean node be N1 (about one brief, low
uncertainty) followed by N3 (Kloosterman sums and the Weil bound), whose statement does not
depend on the class question.


## §67 Brief 112: the repair of `H` by additions, the `3/11` count from the corrected hypothesis, the level-`1/2` witness, and the hypothesis audit

**Conclusion first.** `wellFactorableLevel_obligation θ` is false for every `θ` (take
`ε = |θ| + 1`): `wellFactorableLevel_obligation_false`. The corrected hypothesis
`wellFactorableLevelBounded_obligation θ` is the old body with `ε < θ` added after `0 < ε`
(candidate C1 of §66.1; C2a and C2b are not adopted). Nothing in the library was edited: the old
declarations stay, as records of the defect. The `3/11` count is re-derived from the corrected
hypothesis as `chenCount311_lower_of_bounded` (and `_omega`), **conditional on
`wellFactorableLevelBounded_obligation (29/50)`, which is open**: not proved here, and no proof is
known to us for the class `−2̄ mod q`. The corrected hypothesis is true at every level `θ ≤ 1/2`
(`wellFactorableLevelBounded_of_le_half`, from the proved Siegel–Walfisz theorem), so it is
satisfiable; this says nothing at `29/50`. The audit of every other open hypothesis
(`docs/hypothesis_audit.md`) found no further refutation, and verifies none of them.

**67.1 The repair (WS0, WS1).** `WellFactorableHypBounded.lean` (59 lines) holds the refutation
theorem and the corrected definition. `ChenCount311Bounded.lean` (187 lines) re-derives the chain
`chenMainGenWFB → chenMain311WFB → chenCount311_lower_of_margin_bounded →
chenCount311_lower_of_bounded[_omega]`. The proofs are the old proofs with exactly one change: the
single use of the hypothesis, `hH εH hεH0` at `εH = (θ − θ')/2`, becomes `hH εH hεH0 hεHθ` with
`hεHθ : εH < θ` by `linarith`. Every lemma that does not mention the hypothesis is reused by
name. The conclusions of the new headlines are definitionally those of `chenCount311_lower_of` and
`chenCount311_lower_of_omega`: checked by `rfl` in a scratch file, not a library theorem. At
`θ = 29/50`, `εH = 1/2000 < 29/50`, so the added argument is available at every use.

**67.2 The witness (WS2).** `WellFactorableHalf.lean` (169 lines) proves
`wellFactorableLevelBounded_of_le_half : θ ≤ 1/2 → wellFactorableLevelBounded_obligation θ`, with
no other assumption. With `μ = (θ − ε)/2` and the lengths `⌈x^μ⌉`, `⌈x^{θ−ε−μ}⌉`: for coefficients
of class `IwaniecCoeff` (supported on squarefree odd integers) the bilinear remainder equals
`msBilinearRemSum`; `msBilinearRemSum_regroup` writes it as a sum `Σ_{d ⩽ D} c_d·r(d)` with
`|c_d| ⩽ τ(d)` and `D = ⌊2x^{1/2−ε/2}⌋ ⩾ MN`; and
`divisorWeighted_remainder_le_of_siegelWalfisz` (Brief 71) bounds that by `x/(log x)^{A+1}`, at most
`2·X₁/(log x)^A`. This is Bombieri–Vinogradov-strength input, ineffective (Siegel's theorem). It
is a **satisfiability witness**: the level the `3/11` count needs is `29/50 > 1/2`. There is no
premise-free `_half` corollary, because the obligation audit would then read the hypothesis as
`proved`; the side condition `θ ≤ 1/2` keeps the machine status `reduced`, which records only the
side condition.

**67.3 What the corrected hypothesis is.** At one split with arbitrary coefficients, it is a
bilinear-in-the-moduli statement of total level `θ − ε`. It is true at `1/2` (67.2). It would
follow from an Elliott–Halberstam-type bound for `{2p + 1}`, in the sense that such a bound at
level `θ` controls the remainders for all coefficients at that level (**our analysis, not a
source**). It is stronger than the opened single-split fixed-class theorems (BFI I Theorem 8,
`29/56`; Maynard I Theorem 1.1, `11/21`; §66.1), and open at `29/50`.

**67.4 The audit (WS3).** `docs/hypothesis_audit.md` has one row for every open hypothesis and
every headline premise, with the quantifier prefix, the refutation attempt, a witness where cheap
and a verdict. The only refuted hypothesis is `wellFactorableLevel_obligation`. The scratch
check of `Thm9Statement` (`tmp/b112_thm9.py`: every non-cyclic abelian group of order at most 80
and every dihedral group `D_n`, `3 ≤ n ≤ 40`) found no counterexample and equality at `Z₂ × Z₂`
and `Z₃ × Z₃`. `RestrictionAwareSmallConductorInput` is a family in `c`, false at `c ≡ 1`, and
must be read at a named `c`. `tools/check_records.py` now fails if an open hypothesis or a
headline premise has no row.

**67.5 What is unchanged.** `H`, corrected, is open at `29/50`. The `3/11` count is conditional
and not unconditional; the unconditional exponent is `13/96`. The frozen declarations of Briefs
104 to 110 are untouched, and the paper is for the reviewer (the paper's Hypothesis (WF<sub>θ</sub>)
and Theorem 42 still name the old declarations, so the fidelity catalogue's quoted wording now
differs from the Lean until the paper is revised). Nothing here is evidence toward the Sophie
Germain conjecture.

## §68 Brief 113: `H` restated for well-factorable weights (`H₂`), the `3/11` count from `H₂`, and the fidelity of `H₂`

**Conclusion first.** `wellFactorableWeights_obligation θ` (`H₂`, candidate C2b of §66.1) asks for
the bound on the single sum `Σ_{d < ⌈x^{θ−ε}⌉} λ(d)·r(𝒜_x, d)` for every weight `λ` that factors as
`λ(d) = Σ_{mn = d} a_m b_n` at every split `μ ∈ [τ, θ−ε−τ]`, with `a`, `b` of class `IwaniecCoeff`
at the lengths `⌈x^μ⌉`, `⌈x^{θ−ε−μ}⌉`. `H₁` (`wellFactorableLevelBounded_obligation`) implies `H₂`
(`wellFactorableWeights_of_bounded`), so `H₂` is no stronger; `H₂` holds for `θ ≤ 1/2`
(`wellFactorableWeights_of_le_half`, side condition kept). The `3/11` count is re-derived from
`H₂` as `chenCount311_lower_of_wf` (and `_omega`), **conditional on
`wellFactorableWeights_obligation (29/50)`, which is open**. It is **not** covered by a published
theorem: for a fixed class, BFI I Theorem 10 (p. 209) reaches level `4/7 ≈ 0.5714`, the argument
needs `0.5795` at `θ = 29/50` (about `0.578` at its computed minimum, §59.1), and the class here is
`−2̄ (mod d)`, which depends on the modulus. So `H₂` is the right *shape* of target (weights that
factor at every split, as in BFI), not a known theorem. Theorem 42 now rests on the weakest of the
project's three forms of the hypothesis, which is open and above the published fixed-class level.
No count is claimed at `X^{3/11}`; the unconditional exponent is `13/96`.

**68.1 The class and the hypothesis (WS1, WS2).** `WellFactorableWeights.lean` (138 lines).
`factoredWeight M N a b d = Σ_{m<M} Σ_{n<N, (m,n)=1} [mn = d] a_m b_n`. `WellFactorableAt x t τ z λ`:
for every `μ ∈ [τ, t−τ]` there are `a`, `b` with `IwaniecCoeff z ⌈x^μ⌉ a`,
`IwaniecCoeff z ⌈x^{t−μ}⌉ b` and `λ = factoredWeight ⌈x^μ⌉ ⌈x^{t−μ}⌉ a b`. The sum is over
`d < ⌈x^t⌉` because every product `mn` of the two ranges is below `x^t` (`mul_lt_ceil`:
`m < ⌈x^μ⌉ ⇒ m < x^μ`), so `sum_factored_eq_bilinear` identifies the sum with
`bilinearRemainder x ⌈x^μ⌉ ⌈x^{t−μ}⌉ a b` at any one split. **The margin `τ`** is chosen by the
hypothesis, after `ε`, as `H₁` chooses `μ`. It is needed: the sieve's own pieces carry the
pre-sifting factor `D^ε` and the primes below `w` in the `m` variable (`lenM`, `∏Q₀`), so they
factor only when `μ` is not too small. `H₁ ⇒ H₂`: take `τ = min(μ, θ−ε−μ)` for `H₁`'s `μ`;
a well-factorable weight factors at `μ`, and its sum is the bilinear remainder `H₁` bounds.

**Clause by clause against BFI I (WS4; p. 208 Definition and Theorem 8, p. 209 Theorem 10, opened
in the Brief 103 copy: the page image of p. 208 and the text of p. 209).**

| Clause | BFI I | `H₂` | Relation |
|---|---|---|---|
| Weights | `λ(q)` "well factorable" of "level" `Q` (p. 208 Definition) | `λ(d)` with `WellFactorableAt` | same idea |
| Factorisation | for **any** `Q₁, Q₂ ⩾ 1`, `Q₁Q₂ = Q`: `λ = λ₁ ∗ λ₂`, `λᵢ` supported in `[1, Qᵢ]` | for every `μ ∈ [τ, t−τ]` only, `λ = a ⋆ b` (coprime pairs) at `⌈x^μ⌉`, `⌈x^{t−μ}⌉` | **BFI's class is smaller in this clause** (all splits): `H₂` is stated for a larger class |
| Sizes | `|λᵢ| ⩽ 1` | `|a_m|, |b_n| ⩽ 1` | same |
| Supports | `[1, Qᵢ]` (real `Qᵢ`) | `1 ⩽ m < ⌈x^μ⌉`, i.e. `m < x^μ`, strictly inside | contained in BFI's |
| Extra support conditions | none | squarefree, odd, prime factors `< z`, `(m, n) = 1` | **`H₂`'s class is smaller in this clause** |
| Total level | `Q = x^{4/7−ε}` (Theorem 10) | `x^{θ−ε}`, `θ = 29/50` | `29/50 > 4/7`: **above** |
| Class of the sum | fixed `a ≠ 0`, `(q, a) = 1` | `d \| 2p + 1`, i.e. the class `−2̄ (mod d)`, depending on `d` | **different** (§66.2) |
| Remainder | `ψ(x; q, a) − x/φ(q)` | `msRemainder x d`: the count of `p ∈ (x, 2x]` with `d \| 2p + 1` minus `msLogWeightSum x/φ(d)` | prime count with the log-weighted total, against `ψ`; partial summation relates them (our analysis; not checked in Lean) |
| Error | `≪ x·𝓛^{−A}` | `C·msLogWeightSum x/(log x)^A`, and `msLogWeightSum x ≍ x/log x` | saving of every power of `log x` in both; the exponent `A` shifts by one (our analysis) |
| Constant | depends on `ε`, `a`, `A` | depends on `ε`, `A` (through `τ`, `C`) | `a` is absent: the class varies with `d` |

Two of the clauses go in opposite directions (all splits against a window; arbitrary supports
against Iwaniec's), so `H₂` is **not** implied by a theorem for BFI's class, even before the level
gap. **What `H₂_fixed(a)` at `29/50` would need beyond Theorem 10:** the level `0.5795` against
`4/7 ≈ 0.5714`, a gap of about `0.0081`, for a fixed class. Whether any opened source covers the
sieve's *lower* linear-sieve weights at that level: Maynard II Theorem 1.2 (p. 3) is for the
upper-bound weights `λ⁺` at `7/12`; Lichtman 2309.08522 Proposition 6.6 (p. 28) is for Iwaniec's
modified weights between `7/12` and `66/107` depending on the anatomy of `q`
(pages as opened in Brief 111 and recorded in §66.1; not reopened here). Neither is stated for
the lower weights of Iwaniec's boxed sieve, and each is for a fixed class. **Not settled.**

**68.2 The sieve's pieces are well factorable (WS3).** `WellFactorableWeightsChain.lean`
(365 lines). `sigForm D ε PL σ R` is the right-hand side of Brief 105's `bilinear_sigma_eq`:
the sum over the sets of primes in the box with signature `σ`, of the lower weight times `R(∏box)`;
it does not depend on the split `(M, N)`. `pieceWeight σ T d = (−1)^{|T|}·sigForm σ (e ↦ [∏T·e = d])`.
`piece_factor`: for every `M', N'` with `(∏Q₀)·lenM ⩽ M'`, `lenN ⩽ N'`, `factoredWeight M' N'
(shiftCoef (∏T) (−1)^{|T|} a_σ) b_σ = pieceWeight σ T` (from `bilinear_sigma_eq` at `R` the indicator
of `d`, and `bilinear_shift`). `piece_wf`: so `pieceWeight σ T` is `WellFactorableAt x t τ z` once
the lengths fit at every `μ ∈ [τ, t−τ]`. `eventually_len_le_uniform` and
`eventually_lengths_window` give that fit **uniformly in `μ`**: the threshold depends only on the
slack `κ`, because `exists_split_exponents` is applied per `μ` and its two inequalities do not
involve `μ`. `presift_remainder_le_wf` bounds the presifted lower remainder (the sum over `σ` and
`T ⊆ Q₀` of bilinear forms) by `(⌊ε⁻¹¹⌋+2)^{⌊ε⁻²⌋}·2^{|Q₀|}·B` from the instance of `H₂`. No new
combinatorics: Brief 105's per-signature split is re-read as a statement about weights.
`wfw_pointwise` is `wf_pointwise` of Brief 108 with that one step replaced. The remaining
declarations mention the hypothesis only in `ChenCount311WF.lean` (180 lines):
`chenMainGenWFW_lower`, `chenMain311WFW_lower`, `chenCount311_lower_of_margin_wf`,
`chenCount311_lower_of_wf`, `chenCount311_lower_of_wf_omega`. Their conclusions are those of
`chenCount311_lower_of_bounded[_omega]`, checked by `rfl` in a scratch file
(`tmp/b113_same.lean`), not a library theorem. **The one honest remark:** because the margin `τ`
comes from `H₂`, the sieve parameter `ε` is chosen after `τ`, with `θ'ε ⩽ min(τ, εH)/4`; the
exponents `m₁, n₁` of the sieve itself are taken at `μ = τ`, and the pieces are re-factored at every
other `μ`.

**68.3 Our analysis (labelled): what `H₂` at `θ = 4/7` would give.** By the interval computation of
`tools/chen_exponent` (`frontier.py`'s `alpha_max_lv`, the model of §59.1: both sieves at level `4/7`,
the switched sums at `1/2`, the margin evaluated at `θ = L − 1/1000`, `β = α` optimal; the script
is `tmp/b113_level47.py`, run in this brief): the largest exponent between `13/96` and `3/11`
with the margin **rigorous by interval computation** is `α = 27/101 ≈ 0.2673` (full budget, grid
`1/400`), `17/63 ≈ 0.2698` (full budget, exact densities), `10/37 ≈ 0.2703` and `31/114 ≈ 0.2719`
(positive budget, grid `1/400` and exact). The search over `α` is floating point (evidence); the
margins at the reported points are rigorous. This is **not** checked in Lean (the library
instantiates the chain at `α = 3/11`, `θ' = 579/1000`), and it needs `H₂` at `4/7` for the class
`−2̄ (mod d)`, which is not a published theorem either. It says only that the `3/11` target is not
sharp for the model at that level: the model's best exponent at level `4/7` is about `0.005` to `0.002` below `3/11`. It is not evidence toward the Sophie Germain conjecture.

**68.4 What is unchanged.** `H₂` is open at `29/50`. The old declarations (`H` as encoded, `H₁`,
and their chains) are untouched and stay listed: `chenCount311_lower_of_bounded` is valid under a
**stronger** premise than `chenCount311_lower_of_wf`; `chenCount311_lower_of` is superseded and
vacuous (§66, §67). The paper's Hypothesis (WF<sub>θ</sub>) and Theorem 42 name the `H₁` declarations
until the reviewer revises the paper (v60); the fidelity map now points at `H₂` and the new
headline, so the catalogue's quoted wording differs from the Lean until then. Nothing here is
evidence toward the Sophie Germain conjecture, and nothing is called new.

## §69 Brief 114: can the `3/11` argument need a lower-sieve level of `4/7` or less? (computation only)

**Conclusion (our analysis, not in Lean; everything below is interval or floating-point computation).**
**Yes, but only for a positive margin and only by numerics, not by any change of weighting; and the
full budget stays out of reach at `4/7`.** (i) *No structural lever helps.* At `α = 3/11` the diagonal
weighting `β = α` (the library's, with `ν = 1`) is optimal: a separate upper-sieve level, free
weight coefficients, and a higher switched level change nothing or cost more (§69.3). A higher switched
level `φ` does lower the needed level by about `0.0004` to `0.0005` per `0.01` of `φ`, but it is a
further unproved hypothesis (§69.3, lever 3). No opened source gives another weighting (lever 4).
(ii) *The `4/7` obstruction of §68.3 is a numerical one in the library's grid, not in the argument.*
With the exact switched density the margin at `(α, θ) = (3/11, 4/7)` is **positive: `⩾ 0.000229`
(rigorous by interval computation, `n = 3200`), `⩾ 0.000236` at `n = 6400`**, against the full budget
`0.005`. §68.3's "exact" rows (`17/63`, `31/114`) came from a coarse `n = 100` enclosure inside the `α`
search and are **not** the exact frontier; the exact positive frontier at level `4/7` is about
`α ≈ 0.27285`, above `3/11` (§69.1, §69.5). (iii) The formal grid of Brief 110 (resolution `1/400`, cover
threshold `201/200`) misses by `0.0045`; a grid of resolution `1/6400` with cover threshold `1 + 10⁻⁵`
gives margin **`⩾ 0.0000934` (rigorous) at level exactly `4/7`**. So in the model the argument can be made
to need level `4/7`, at positive margin about `2%` of the budget, with a Lean cost that is very large
(§69.4). (iv) The full budget `0.005` needs level `⩾ 0.5746` even with the exact density. None of this
proves `H₂`; `H₂` at `4/7` for the class `−2̄ (mod d)` is not a published theorem (§68.2). It is not
evidence toward the Sophie Germain conjecture, and nothing here is called new.

**Conventions.** The model is §59.1's: lower sieve and upper sieve at level `L`, switched sums at level
`φ = 1/2` unless stated, margin evaluated at `θ = L − 1/1000`, `β = α = 3/11` unless stated, units of
`chenMarginGen` (**full budget** `1/200`, i.e. `c = 1/100` in the doubled units of
`chenMarginDiagL`; **positive** means margin `> 0`). The shape of the assembly's hypothesis
(`c ⩽ chenMarginDiagL …`, `ChenMarginLevel.lean`) takes `c` as a parameter and the count's constant
(`1/1600` at `c = 1/100`) looks proportional to it, so a positive margin would give a count with a
smaller constant; that proportionality was not re-derived in Lean here. Scripts: `tmp/b114/` (gitignored;
`margin.py` wraps `tools/chen_exponent/frontier.py`, so a positive result models what the library's
assembly consumes). Labels: **RIG** = rigorous by interval computation (a lower bound); **EV** =
floating point or a search.

**69.1 Reproduction (WS1).** All reproduce.
- Brief 110 point `(3/11, θ' = 579/1000)`, formal grid `1/400`: `D₁ = 0.0848328880` (notes `0.0848328879`),
  25 columns and 494 cells; doubled margin **`0.016552`** with the exact grid sum and `0.016545`
  with the Lean bound `D₁ = 8484/100000` (notes `0.016545`), against the doubled budget `0.01`.
- Minimal common level at `α = 3/11`, switched `1/2`, full budget: grid `1/400` `289/500 = 0.578`;
  grid `1/800` `577/1000`; exact `23/40`. Positive: `23/40`, `287/500`, `143/250` (same three).
- The four rows of §68.3 at level `4/7`: `27/101` (RIG margin `⩾ 0.0051131`), `10/37` (`⩾ 2.71571e-5`),
  `17/63` (`⩾ 0.00568088`), `31/114` (`⩾ 0.001757`). The two exact rows are reproduced exactly by the
  search's coarse enclosure (`n = 100` inside `best_beta_lv`); see §69.5.

**69.2 Where the deficit is (WS2).** At `α = β = 3/11`, `L = 4/7` (`θ₁ = 0.570429`, `θ₃ = 0.499`),
`S₂ = 0` and `δ₁ = 0` (diagonal), so the margin is `f₀(θ₁/α) − (α/θ₃)·D₁`:

| term | exact density | formal grid `1/400`, `Tc = 201/200` |
|---|---|---|
| `f₀(θ₁/α) = f₀(2.09157)` | `0.0418912` | `0.0418912` |
| `(α/θ₃)·D₁`, `α/θ₃ = 0.54655` | `0.04166` (`δ₂ ∈ [0.076175, 0.076228]`) | `0.0463652` (`D₁ = 0.0848329`) |
| margin | **`+0.00023`** (RIG `⩾ 0.000229`) | **`−0.00447`** (RIG) |
| shortfall to full budget `0.005` | `0.00477` | `0.00947` |

Derivatives (densities held fixed): `∂M/∂θ₁ = f₀'(s)/α = +1.5326`; `∂M/∂θ₃ = +(α/θ₃²)D₁ = +0.0835`
(exact) or `+0.0929` (grid); `∂M/∂D₁ = −0.54655`. Reduction in one term alone to reach the full
budget: main term up by `0.00477` (exact; `11.4%` of it, or `θ₁` up by `0.0031`) or switched term down
by `11.4%`; for the formal grid `0.00947` (switched term down `20.4%`, to `D₁ = 0.0675`). The grid's own
excess over the exact density is `D₁ − δ₂ ≈ 0.0086`, i.e. `0.0047` of margin: moving the cover
threshold from `201/200` to `1 + 10⁻⁵` at resolution `1/400` removes `0.00435` of `D₁`, raising the
resolution from `1/400` to `1/6400` at that threshold removes a further `0.0040`, leaving about `0.0003`
above the exact density. The exact density's margin is `0.0047` short of the full budget, which is
what level `4/7` costs: it is the main term `f₀`, not the grid, that cannot reach the full budget.

**69.3 The levers (WS3).** Minimal lower-sieve level `L` for `α = 3/11` and largest `α` at `L = 4/7`,
switched sums at `1/2` unless stated. EV unless marked.

| # | lever | level for `3/11` (positive / full) | `α` at `4/7` | library consumes it? |
|---|---|---|---|---|
| 0 | baseline `β = α`, exact density (EV; RIG at the level) | `0.5713` / `0.5746` | `≈ 0.27285` positive, `≈ 0.27023` full | n/a: a density, not a grid |
| 1 | `β > α` with an `S₂` term | **unchanged** (`0.572` / `0.575`, step `1/1000`) | no gain | yes: it is the existing assembly at `β = α` |
| 2 | other weights `(λ, μ, ν)`, `ν ⩾ 1` forced | **unchanged** | no gain | the assembly uses Chen's `(1/2, 1/2, 1)`; I did not check free coefficients in Lean |
| 3 | switched level `φ > 1/2` | `0.5713 → 0.5669` positive and `0.5746 → 0.5701` full as `φ` goes `0.50 → 0.60` | crosses `4/7` near `φ ≈ 0.56` to `0.57` | no: a further unproved hypothesis |
| 4 | a weighting from the literature | none found | — | — |
| 5 | grid resolution and cover threshold (not in the brief's list) | positive `0.5714` at `1/6400`, `1 + 10⁻⁵` (RIG margin `⩾ 5.0e-5`); full `0.5747` | positive at `3/11` | needs new Lean (§69.4) |

*Lever 1.* With upper-sieve level `θ₂ = 1/2` no `β > α` is admissible (`β ⩽ θ₂ − α = 0.2263 < α`),
so the upper sieve is unused, as in Brief 110. At hypothetical upper levels the margin falls along `β`:
at `L = 0.575`, `θ₂ = 2/3`: `+0.00565` at `β = α`, `−0.00026` at `β = 0.2828`; at `θ₂ = 1` it is flat to
`β = 0.2828` and then falls (`+0.00534` at `0.2929`, `+0.00114` at `1/3`). The weight `(1, 0, 1)` is worse
than Chen's at every tested `β > α`. *Lever 3* (model of `frontier.py`'s three-level margin: only the
coefficient `α/θ₃` changes; the grid and cover are kept): minimal level at `φ = 0.50, 0.52, 0.54, 0.56,
0.58, 0.60`: exact positive `0.5713, 0.5703, 0.5693, 0.5684, 0.5676, 0.5669`; exact full `0.5746, 0.5736,
0.5726, 0.5717, 0.5708, 0.5701`; formal grid `1/400` positive `0.5744, 0.5732, 0.5722, 0.5712, 0.5702,
0.5694`, full `0.5778, 0.5766, 0.5755, 0.5744, 0.5735, 0.5726`. A switched level above `1/2` is a Bombieri–Vinogradov-type statement for primes beyond `1/2`,
of BFI type, and **is a further unproved hypothesis**; it does not lower what must be assumed overall,
and the trade is not cheap. *Lever 4.* **Opened this brief:** Matomäki–Zuniga-Alterman, "Weighted sieves
with switching", arXiv:2405.19063v3 (abstract and the HTML text, about 54 000 characters, searched for
`3/11`, `large prime factors` and `P_2`: no hit). It treats pairs `(p, P₃)` at distribution level
`0.267`, not `P₂` with large factors. Earlier opened sources (§56.2, §57 tables: Li, Bordignon–Johnston–
Starichkova, Tao, Baxter, Matomäki–Shao, Halberstam) give no weight above `x^{1/8}` at level `1/2`; the
only pointers to `3/11` (Green–Tao's attribution to Iwaniec's 1996 Rutgers notes; Tao's comment on
*Opera de Cribro* §25.6) lead to sources **not opened**. Nothing here is a weighting the library
could consume.

**69.4 What a Lean brief would need (outline only; no Lean written, unverified).** Level `4/7` at
positive margin by lever 5 needs: (a) a cover lemma at threshold `1 + 10⁻⁵` (a copy of
`four_mul_add_three_lt_of_tc`, which is at `2001/2000`); (b) a bound `D₁ ⩽ 0.07650` for the `T₂` grid:
at `1/6400`, `1 + 10⁻⁵` the grid has about `400` columns and `1.2 × 10⁵` cells (Brief 110: `25` and
`494`), so a per-column `norm_num` proof is a very large file; the alternative is a comparison of the
box sum with the exact integral with an explicit `O(1/R)` error, a new analytic lemma of its own
(at `1/3200` the grid sum is `0.07674`, still above the needed `0.07665`; at `1/6400` it is `0.07648`);
(c) the density bound `hmass` for that grid (the per-column theorem `switchedWGen_le_gridCol` is generic
in the grid); (d) a restatement of Theorem 42 at `H₂(4/7 + δ)` with a margin of about `10⁻⁴`, a much
smaller count constant. The margin is thin: it depends on the convention `θ = L − 1/1000` (a smaller loss
raises it by `1.53` per unit of `θ₁`). The gain is not in the hypothesis class: `H₂` at `4/7` for the class
`−2̄ (mod d)` is still not a published theorem (§68.2), so this lowers the level `H₂` must reach by
`0.0086` (from `29/50 = 0.58` to `0.5714`), and no more.

**69.5 Not checked in Lean; one correction.** Everything above is computation. The `α` and level
searches are floating point; the margins at the reported points are rigorous. **Correction to §68.3:**
its "exact" rows came from `best_beta_lv`'s `n = 100` enclosure (a valid but loose lower bound), so
`17/63` and `31/114` understate the exact-density frontier and "the model's best exponent at level
`4/7` is about `0.005` to `0.002` below `3/11`" does not hold for the exact density
(RIG margins at `β = α`, level `4/7`: `3/11` `⩾ 0.000229`, `17/63` `⩾ 0.00570`, `27/100` `⩾ 0.00540`,
`10/37` `⩾ 0.00490`, `14/51` `⩾ −0.00331`). It does hold for the formal grid `1/400` at `Tc = 201/200`.
Logged in `docs/corrections.md`. Nothing in the library, a fingerprint or the obligation baseline
changed in this brief; the paper is untouched.

## §70 Brief 115: how far can the unconditional exponent be pushed at level `1/2` by trading the count's constant for exponent? (computation and scoping only)

**Conclusion (our analysis, not in Lean; every number below is interval or floating-point computation, labelled RIG or EV).**
**Within the model of §59.1, a smaller constant buys a real gain over `13/96 ≈ 0.1354`, and the exact-density frontier at level `1/2` lies between `0.1416` (the full constant `K`) and `0.1513` (a positive constant, however small); but the gain a formal grid can reach is much smaller than the frontier, and every gain costs a smaller constant, stated as such.**
(i) *Constants.* The count's constant is `K_c = (c / (1/200)) · K`, where `K = vConst · 2e^γ/1600` is Theorem 41's constant and `c` the margin in `chenMarginGen` units (read off the statement of `chenCountGen_lower_of`, `ChenAssemblyGen.lean`); Theorem 41 itself has `c = 1/200` exactly and the grid margin `⩾ 0.0050739` (`K_c/K = 1.0148` in the reproduction below). Nothing here keeps `K`: each exponent below comes with its own `K_c/K`, always smaller than `1` once `α` exceeds the frontier at the full budget.
(ii) *Exact densities (route I's ceiling), EV.* With the exact switched densities, level `1/2` (`θ = 499/1000`) and the cover threshold `1 + 10⁻⁵`, the largest `α` with margin `⩾ c` is `0.14156` (`c = 1/200`, `K_c = K`), `0.14654` (`c = 1/400`, `0.5 K`), `0.14942` (`1/1000`, `0.2 K`), `0.15083` (`1/4000`, `0.05 K`), `0.15111` (`1/10000`, `0.02 K`) and `0.15130` (positive margin). RIG: the 4-decimal values `0.1415`, `0.1464`, `0.1493`, `0.1508`, `0.1510` and `0.1512` have margin enclosures above their `c` at `n = 64000`. The upper side is EV only (§70.2). At the frozen assembly's numerology `201/200 ⩽ α + 3β` the same frontier is `0.14090`, `0.14582`, `0.14866`, `0.15006`, `0.15033`, `0.15052` (EV).
(iii) *Formal grids (route G), RIG at the reported fractions.* The existing lemmas (frozen assembly, cover threshold `2001/2000`, grid `1/400`, `77` columns, `2803` cells, the size of Theorem 41's) reach **`α = 1/7` at `K_c = 0.2575 K`**, and `9/62 ≈ 0.14516` at `0.0244 K`. A grid of `65` columns and `1919` cells (`R = 1/330`, threshold `1 + 10⁻⁵`, which needs a cover lemma instance at that threshold) reaches `1/7` at `0.2026 K`. About `10⁴` cells (`R = 1/750`, `142` columns) reach `13/88 ≈ 0.14773` at `0.0309 K`, or `7/48 ≈ 0.14583` at `0.216 K`. About `4 × 10⁴` cells (`R = 1/1600`, `297` columns) reach `7/47 ≈ 0.14894` at `0.0089 K`. At the full constant the best reached is `13/94 ≈ 0.1383` (`1.0032 K`, `10038` cells), a gain of `0.0029` over `13/96`.
(iv) *Route I.* The grid sum exceeds the exact-density margin's integral by about `0.95/R` to `1.0/R` (measured at three points, EV), so a lemma bounding the grid sum by the integral plus `C/R` with `C ≈ 1` closes the gap to the exact frontier only if the exact integrals are themselves certified; that needs a second-order quadrature lemma as well, and a cost of roughly 5 to 8 briefs (§70.4). The decision to formalise any of this is Alby's. **Nothing here proves an exponent**; Theorem 41 (`13/96`, unconditional) is unchanged, and so are the library, every fingerprint and the obligation baseline.

**70.1 Reproduction (WS1).** Scripts under the gitignored `tmp/b115/`; the model is `chenMarginGen` of §59.1 (both sieves at `θ = 499/1000`, Chen's weight `(1/2, 1/2, 1)`).
(a) Theorem 41's point `α = 13/96`, `β = 29/100`, grid `1/400`, threshold `2001/2000`: `D₀ = 0.53951448`, `D₁ = 0.04159843` (the Lean bounds `0.53951460`, `0.04159850`), margin `⩾ 0.0050739272` (RIG), against the budget `0.005`. The grid has `80` columns and `2887` cells (`62` columns, `2635` cells for `T₁`; `18`, `252` for `T₂`). **The brief's "25 columns and 494 cells at `13/96`" are Brief 110's `3/11` figures, not Theorem 41's.**
(b) Exact densities at `α = 3/20`, `β = 57/200`: enclosures `[0.000219, 0.000342]` (`n = 1000`), `[0.0002653, 0.0002960]` (`n = 4000`), `[0.0002768, 0.0002845]` (`n = 16000`); so the "`⩾ 0.000265`" of §56 reproduces, and the value is near `0.00028`.
(c) The upper bound at `α = 0.158` for Chen's coefficients, `⩽ −0.0000466` at the coarse enclosure (`nb 40`, `n 200`), reproduces; at `(nb 80, n 800)` it is `−0.00144`, so the earlier figure was loose, not wrong.
(d) The §56.1 scan, full and positive budgets at `2001/2000`: grid `1/400`: `13/96` (`⩾ 0.00507393`, `1.0148 K`) and `9/62` (`⩾ 0.000121779`, `0.0244 K`); grid `1/1600`: `5/36 ≈ 0.1389` (`⩾ 0.00510893`, `1.0218 K`) and `11/74` (`⩾ 0.0000186954`, `0.0037 K`). All four reproduce.

**70.2 The exact-density frontier at level `1/2` (WS2).** Best `β` is at its numerology lower end in every case (e.g. `α = 0.15`: `β = 0.28333`, margin `+0.000693`, against `+0.00028` at the fixed `β = 57/200`). RIG enclosures at the largest fraction `p/q` (`q ⩽ 200`) with margin above `c`, `β` rounded up to `1/1000`, cover `1 + 10⁻⁵`, shown converged by `n = 1000, 4000, 16000, 64000`:

| Budget `c` (`K_c/K`) | `α` | `β` | Enclosure at `n = 64000` |
|---|---|---|---|
| `1/200` (`1.0`) | `25/177 = 0.14124` | `287/1000` | `[0.005009739, 0.005011777]` |
| `1/400` (`0.5`) | `25/171 = 0.14620` | `57/200` | `[0.002584208, 0.002586188]` |
| `1/1000` (`0.2`) | `27/181 = 0.14917` | `71/250` | `[0.001036265, 0.00103821]` |
| `1/4000` (`0.05`) | `17/113 = 0.15044` | `71/250` | `[0.0002552649, 0.0002571899]` |
| `1/10000` (`0.02`) | `21/139 = 0.15108` | `283/1000` | `[0.0001113006, 0.0001132283]` |
| positive (`0`) | `13/86 = 0.15116` | `283/1000` | `[5.953767e-5, 6.146413e-5]` |

Convergence: the lower bounds move by about `3 × 10⁻⁶` between `n = 16000` and `64000` and the enclosure width is about `2 × 10⁻⁶`; the values are stable to the digits shown. At 4 decimals, the largest `α` with a RIG margin above `c` (β from the numerology lower end rounded up to `10⁻⁴`) is `0.1415`, `0.1464`, `0.1493`, `0.1508`, `0.1510`, `0.1512`, and the next 4-decimal point is below `c` in each case (`0.1416: 0.00497 < 0.005`; `0.1465: 0.00250 < 0.0025`; `0.1494: 0.000994 < 0.001`; `0.1509: 0.000197 < 0.00025`; `0.1511`: the enclosure `[9.84 × 10⁻⁵, 1.003 × 10⁻⁴]` straddles `0.0001`; `0.1513: −2.5 × 10⁻⁵`). **The upper side is EV.** I ran the rigorous all-`β` upper bound `Msup` at `θ = 0.499` (`nb 120`, `n 1600`) at six points; each exceeds its budget (for example `0.00133` at `α = 0.15` against `0.001`, `0.000538` at `0.1515` against `0.00025`, `3.7 × 10⁻⁶` at `0.1525` against `0`), so it rules nothing out and brackets nothing. The frontier is therefore stated as the EV value with RIG-positive 4-decimal points below it. The positive-margin threshold lies in `(0.150, 0.158)` in §56.2; EV now puts it at about `0.1513`.

**70.3 Route G: the grid frontier (WS3).** The grid code reproduces the Lean grid sums exactly (checked at Theorem 41's point: `D₀`, `D₁`, `80` columns, `2887` cells) and is a vectorised float version of `frontier.grid_cells`. Columns and rows follow §56.2: `T₁` from `α` to `β`, `T₂` from `β` to `Tc/3`, box weight `(a₁/a₀ − 1)(b₁/b₀ − 1)/(1 − a₁ − b₁)`. EV `α*` for frozen-assembly numerology (`201/200 ⩽ α + 3β`), by grid resolution `1/R` and cover threshold `Tc`; the columns and cells are at the positive-margin point (exact for `R = 400` and `800`, from the frozen-numerology runs; for `R ⩾ 1600` read from the numerology-matched runs, which differ by about `1 %`):

| `R` | `Tc` | `α*` positive | `α*` at `0.2 K` | `α*` at `K` | columns | cells |
|---|---|---|---|---|---|---|
| `400` | `2001/2000` | `0.14537` | `0.14336` | `0.13556` | `77` | `2803` |
| `400` | `1 + 10⁻⁵` | `0.14579` | `0.14410` | `0.13602` | `77` | `2802` |
| `800` | `2001/2000` | `0.14770` | `0.14569` | `0.13771` | `150` | `10753` |
| `800` | `1 + 10⁻⁵` | `0.14811` | `0.14610` | `0.13847` | `150` | `10752` |
| `1600` | `2001/2000` | `0.14868` | `0.14667` | `0.13909` | about `297` | about `42300` |
| `1600` | `1 + 10⁻⁴` | `0.14901` | `0.14738` | `0.13944` | `298` | `42110` |
| `3200` | `1 + 10⁻⁴` | `0.14949` | `0.14787` | `0.13996` | about `590` | about `168000` |
| `6400` | `1 + 10⁻⁵` | `0.15020` | `0.14819` | `0.14030` | about `1175` | about `667000` |

(`R = 201/200` is worse everywhere: `0.14079` at `1/400`, `0.14529` at `1/6400`. If an assembly lemma used the grid's own threshold as the numerology, the values would rise by about `0.0006` to `0.0008`; `0.14644` at `1/400`, `1 + 10⁻⁵`. That is a new statement beside the frozen `chenCountGen_lower_of`, not an edit of it.)

RIG at fractions (interval grid sums, frozen numerology, `K_c/K = 200 × margin`); the margin is the interval lower bound:

| Grid | Cells (columns) | `α` | `β` | RIG margin | `K_c/K` |
|---|---|---|---|---|---|
| `1/400`, `2001/2000` | `2802 (78)` | `1/7` | `36/125` | `⩾ 0.00128764` | `0.2575` |
| `1/400`, `2001/2000` | `2803 (77)` | `9/62` | `287/1000` | `⩾ 0.000121779` | `0.0244` |
| `1/330`, `1 + 10⁻⁵` | `1919 (65)` | `1/7` | `36/125` | `⩾ 0.00101298` | `0.2026` |
| `1/330`, `1 + 10⁻⁵` | `1968 (65)` | `10/69` | `287/1000` | `⩾ 2.62522e-6` | `0.0005` |
| `1/750`, `1 + 10⁻⁵` | `9504 (142)` | `7/48` | `287/1000` | `⩾ 0.00108112` | `0.2162` |
| `1/750`, `1 + 10⁻⁵` | `9504 (142)` | `13/88` | `143/500` | `⩾ 0.000154445` | `0.0309` |
| `1/750`, `1 + 10⁻⁵` | `10038 (149)` | `13/94` | `289/1000` | `⩾ 0.00501614` | `1.0032` |
| `1/800`, `1 + 10⁻⁴` | `10752 (150)` | `13/88` | `143/500` | `⩾ 0.000188638` | `0.0377` |
| `1/1600`, `1 + 10⁻⁴` | `42562 (300)` | `14/95` | `143/500` | `⩾ 0.0010074` | `0.2015` |
| `1/1600`, `1 + 10⁻⁴` | `41884 (297)` | `7/47` | `143/500` | `⩾ 4.43006e-5` | `0.0089` |
| `1/1600`, `1 + 10⁻⁴` | `44350 (313)` | `11/79` | `289/1000` | `⩾ 0.00511313` | `1.0226` |

The largest fraction (denominator `⩽ 100`) with a positive RIG margin is `10/69`, `9/62`, `13/88` and `7/47` for `R = 330, 400, 750/800, 1600`. Practical frontier: within `2000` cells, `1/7` at `0.20 K`; within `10⁴` cells, `13/88` at `0.03 K` or `7/48` at `0.22 K`, and `13/94` at the full constant. The Lean cost of a grid file is measured: `SwitchedGrid1396.lean` is `830` lines for `80` columns (`255` `norm_num`), roughly `250 + 7 × columns`, so about `1250` lines at `142` columns and `2400` at `297`; it compiles in `51 s` with `18 s` of that the imports (`SwitchedGrid311`, `25` columns: `32 s`), so a few hundred columns elaborate in minutes. These line counts are estimates, not measurements, beyond the three files timed.

**70.4 Route I: the lemma, scoped (WS4).** No Lean was written. *The comparison.* Each grid box has weight `(a₁/a₀ − 1)(b₁/b₀ − 1)/(1 − a₁ − b₁)`, which dominates `∬ da db / (a b (1 − a − b))` over the box (upper corner in the factor `1/(1 − a − b)`, and `a₁/a₀ − 1 = ∫ da/a₀ ⩾ ∫ da/a`); the exact densities `δ₁`, `δ₂` of §59.1 are the corresponding integrals with the inner `b` integral done in closed form (a logarithm). So the grid sum is an upper Riemann sum, and the lemma wanted is *grid sum `⩽` exact integral `+ C/R` uniformly in `(α, β)` in the used range*. *Measured `C`.* The margin deficit (exact minus grid, EV, cover `1 + 10⁻⁵`) times `R` is between `0.93` and `1.05` at the three points tried (`α = 1/7`, `0.14`, `0.15`; `R = 330` to `12800`; for example `0.0028770` at `R = 330`, `0.0005914` at `1600` and `0.0000783` at `12800` for `α = 1/7`, `β = 0.288`), so `C ≈ 1`; a proved constant would be larger. *Mathlib at the pinned revision `fc4f59e5`* (names read from `Mathlib/Analysis/SumIntegralComparisons.lean` and `Mathlib/MeasureTheory/Integral/IntervalIntegral/`): `AntitoneOn.integral_le_sum`, `AntitoneOn.sum_le_integral`, `MonotoneOn.integral_le_sum`, `MonotoneOn.sum_le_integral` and their `_Ico` forms (step `1`, so a rescaling of the variable is needed for step `1/R`); `intervalIntegral.sum_integral_adjacent_intervals`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `integral_inv_of_pos`, `integral_log`; and for the two-variable step `MeasureTheory.integral_prod`, `MeasureTheory.integral_integral_swap`. *What is missing.* The integrand's two factors are not both monotone in the same direction, so the lemma is not a direct instance of the monotone-sum comparison; it needs a column-by-column argument (the `b`-sum in closed form, then a monotone or convex comparison in `a`), and the cover boundary `a + b ⩽ 7/10` cuts the last row of each column. *A bound on the exact integral still has to be certified.* The `δ` integrals have no closed form that I found, and the lemma only moves the grid sum to the integral; to use a coarse `R`, a second-order quadrature lemma (error `O(1/R²)`) is needed as well. *Size (estimate, a band):* the first-order lemma `2` to `3` briefs, the second-order lemma and a certified integral `3` to `5` more, an instance at the chosen `(α, c)` `1` more: **roughly `5` to `8` briefs**, against `1` to `2` for the grid route at about `10⁴` cells. *Exponent route (I) reaches:* the exact frontier of §70.2 less what the remaining `C'/R` costs; with a certified integral to `10⁻⁵`, the 4-decimal points `0.1415` (`1.0 K`), `0.1464` (`0.5 K`), `0.1493` (`0.2 K`), `0.1508` (`0.05 K`), `0.1512` (positive), with a new assembly numerology (otherwise subtract about `0.0006`).

**70.5 The options (WS5).** `13/96 ≈ 0.13542` is today's unconditional exponent. Gains are over it. Margins are RIG at the fraction shown (Python interval computation, not Lean); the frontier values for route I are EV with RIG 4-decimal points.

| Route | `α` | `K_c/K` | Gain over `13/96` | Lean cost (estimate) | Rigour |
|---|---|---|---|---|---|
| G, `1/400`, `2001/2000`, existing lemmas | `1/7 = 0.14286` | `0.2575` | `+0.0074` | `1` brief, grid file of Theorem 41's size | RIG margin |
| G, `1/330`, cover `1 + 10⁻⁵` (about `1900` cells) | `1/7` | `0.2026` | `+0.0074` | `1` brief, new cover instance | RIG margin |
| G, `1/750` (about `9500` cells) | `7/48 = 0.14583` | `0.2162` | `+0.0104` | `1` to `2` briefs (about `1250` lines of grid) | RIG margin |
| G, `1/750` | `13/88 = 0.14773` | `0.0309` | `+0.0123` | `1` to `2` briefs | RIG margin |
| G, `1/750` (full constant) | `13/94 = 0.13830` | `1.0032` | `+0.0029` | `1` to `2` briefs | RIG margin |
| G, `1/1600` (about `4 × 10⁴` cells) | `7/47 = 0.14894` | `0.0089` | `+0.0135` | `2` to `3` briefs (about `2400` lines of grid) | RIG margin |
| I, certified exact density | `0.1415` | `1.0` | `+0.0061` | about `5` to `8` briefs | EV frontier, RIG 4-decimal point |
| I | `0.1493` | `0.2` | `+0.0139` | about `5` to `8` briefs | same |
| I | `0.1512` | positive (about `0.007`) | `+0.0158` | about `5` to `8` briefs | same |

Each entry is a *formal derivation of a smaller-constant count along the project's route*, not a count of Sophie Germain primes; it counts primes `p` for which `2p + 1` has at most two prime factors, each at least `X^α`, which is not a statement about Sophie Germain primes, and nothing here is evidence toward the conjecture. `K_c` is smaller than `K` in every row but the two near the frontier. The decision whether to formalise any row is Alby's; I have not started one.

**70.6 Not checked in Lean.** Everything above is computation in Python (float and interval); scripts are in the gitignored `tmp/b115/`. The EV searches (`α*` by bisection over grids and exact densities) are floating point; the margins at the reported fractions are rigorous by interval computation. Nothing in the library, a fingerprint or the obligation baseline changed; the paper is untouched.


## §71 Brief 116: `chenCount1394_lower` (`X^{13/94}` at Theorem 41's constant) and `chenCount748_lower` (`X^{7/48}` at `(21/100)·K`)

**71.0 Conclusion.** Two unconditional counts, proved in Lean by new files only, following Brief 115's route-G rows (§70.3): finer per-column grids and the cover threshold `1 + 10⁻⁵`. **(A)** `chenCount1394_lower` is Theorem 41 with `13/96` replaced by `13/94` and **the same constant** `K = vConst·2e^γ/1600`. **(C)** `chenCount748_lower` has exponent `7/48` and the **smaller** constant `(21/100)·K`; it is not a count at constant `K`. (A) improves Theorem 41's exponent at the same constant, while (C) trades constant for exponent. Both have no hypothesis, only the standard three axioms, and an ineffective threshold `X₀` (Siegel–Walfisz). They are Chen's argument at other parameters, not new. Theorem 41, `chenCount1396_lower` and every frozen file are unchanged, and the `3/11` result stays conditional on `H₂` (§68). Nothing here concerns `2p + 1` prime.

**71.1 WS0: the cover lemma and the generator.**
- `ChenCover5.lean` (47 lines, new) is `ChenNumericsGen.four_mul_add_three_lt_of_tc` and its eventual form at threshold `100001/100000` instead of `2001/2000` (the existing statements are hard-coded at `2001/2000`; the proof is copied with the numerals changed). It needed no more than a copied instance.
- **The generator.** `tools/chen_exponent/grids116.py` writes the grid file, the count file and the chain file, and the margin file through the Brief 102 generator `grids102.emit_margin`. No Lean grid is hand-typed. Brief 102's generator emitted only the margin files and per-column lemmas, so the grid file's structure (definitions, structural lemmas, covers, the density bounds) comes from a template in `grids116.py`; the 13/96 file was hand-written, and this is the first time it is generated.
- **Grid definition.** For `(α, β, R, T_c)`: `n₀ = ⌊αR⌋`, `m₀ = ⌊βR⌋`, `T₁` columns `a_i = min(max(α, (n₀+i)/R), β)`, rows `b_{i,k} = min(max(β, (m₀+k)/R), (T_c − a_i)/2)`; `T₂` columns `a2_i = min(max(β, (m₀+i)/R), T_c/3)`, rows `min(max(a2_i, (m₀+i+k)/R), (T_c − a2_i)/2)`. The row and column counts come from the cover (the last row reaches `T_c`), with one zero-weight slack row. `β` is not required to be a multiple of `1/R` (for 13/94 the aligned `β = 217/750` gives only `0.0099132 < 0.01` in doubled units).
- **Reproduction at Theorem 41's parameters.** Regenerating at `(13/96, 29/100, R = 400, T_c = 2001/2000)` gives `80` columns and `2,887` cells, as in the frozen `SwitchedGrid1396.lean`; the `80` column bounds are identical, as are `D₀ = 2697573/5000000` and `D₁ = 83197/2000000`, and the file compiles (60 s). The diff against the frozen file is therefore the proofs of the two grid sums (the generator joins block sums of 25 columns with `Finset.sum_range_add`; the frozen file used one `linarith` over all columns, which hit the recursion depth limit at 114 columns), not the content. The frozen file is not changed.

**71.2 WS1: (A), `X^{13/94}` at constant `K`.** `α = 13/94`, `β = 289/1000`, grid `1/750`, `T_c = 100001/100000`, budget `1/100` in doubled units (the same as Theorem 41, so the same constant). `149` columns and `10,039` cells (`114` in `T₁`, `35` in `T₂`); `D₀ = 41553/80000`, `D₁ = 209283/5000000`. The grid margin is `0.0100322` in doubled units, against the needed `0.01`. The exact margin of the formula (`ChenMargin1394`, with the `δ` step tables at `80` and `20` steps; `40` and `10` steps give `0.0041 < 0.005`) is `0.0051848` against the needed `1/200`. Files: `ChenMargin1394` (981 lines, 21 s), `SwitchedGrid1394` (1,286 lines, 180 s), `ChenCount1394` (110), `ChenChain1394` (85). Headline `chenCount1394_lower`, with `_omega`, `_named`, the conditional-form `_lower_of` and the chain `chenCount1394_le_chenCount1396`. The side condition `α + 3β ⩾ 201/200` forces `β ⩾ 0.288901`, so `289/1000` is the smallest `1/1000` value.

**71.3 WS2: (C), `X^{7/48}` at `(21/100)·K`.** `α = 7/48`, `β = 287/1000`, grid `1/750`, `T_c = 100001/100000`, budget `c = 21/10000` in doubled units, so `ρ = c/(1/100) = 21/100`. `143` columns and `9,505` cells; `D₀ = 2413753/5000000`, `D₁ = 228577/5000000`. The proved grid margin is `0.0021622` in doubled units, a ratio of `0.2162` to Theorem 41's budget; `ρ = 21/100` is below it, with slack about `6.2 × 10⁻⁵`. The exact formula margin is `0.0012409` against the needed `21/20000`. Files: `ChenMargin748` (981 lines), `SwitchedGrid748` (1,250 lines, 165 s), `ChenCount748` (110), `ChenChain748` (85). The constant is written in the statement as the literal `21/100` times `vConst·(2e^γ)/1600`. The chain `chenCount748_le_chenCount1394` shows the smaller count is dominated by the `13/94` count, and `chenCount1394_lower_of_748` records the `13/94` count with the smaller constant.

**71.4 Cost.** `SwitchedGrid1394` and `SwitchedGrid748` build in about 3 minutes each (the cost model of §70.3, about `250 + 7` lines per column, gave about 1,250 lines for 150 columns; the 10-minute and 3,000-line stop rules were not reached). The new Lean is `4,935` lines in nine files plus the sanity file and the audit file.

**71.5 Checks.** `lean/PsiQ2/SanityChen116.lean` pins `chenCount1394 10 = 3` and `chenCount748 10 = 3` (11, 17 and 19 are counted; 13 is not, since `27 = 3³`), by `rw` and `filter_congr`, not `native_decide`. `#print axioms` for every new declaration (`AxiomAudit.lean`) shows only `propext`, `Classical.choice` and `Quot.sound`. The obligation baseline gains `26` headlines (additions only): every one has `premises = []` except the two `_lower_of` forms, whose premises are the proved `linearSieve_obligation` and `siegelWalfisz_obligation`. `FINGERPRINT_brief116.txt` has `7,663` entries; the `7,014` earlier ones are unchanged.

**71.6 What is and is not claimed.** (A) is a larger exponent at Theorem 41's constant; (C) is a still larger exponent at a smaller constant, `(21/100)·K ≈ 7.6 × 10⁻⁹`. The unconditional exponent at this constant is `13/94`, not `7/48`. The literature's `t^{3/11}` is not reached, and no exponent above `7/48` is claimed. Each count is the formal derivation of a bound along this project's route, not a count of Sophie Germain primes, and not evidence toward the Sophie Germain conjecture; the Brun survivor lower bound is not affected. The paper is untouched: it still states Theorem 41 at `13/96`, and the reviewer decides whether to state (A) and (C).

## §72 Brief 117: fidelity for Theorem 41 at `13/94`, the low-memory build, and the release candidate at Brief 116 (records and tooling only)

**72.0 Conclusion.** No Lean file, fingerprint entry or baseline line changed. Paper v62 states Theorem 41 at `X^{13/94}` with constant `K` and mentions the `X^{7/48}` count with constant `21K/100` in the remark after it. The fidelity map now sends Theorem 41 to `chenCount1394_lower` and `chenCount1394_lower_omega` (*statement*) with `siegelWalfisz_proved` for the "Hypothesis (SW) holds" clause, and keeps `chenCount1396_lower`, `chenCount1394_le_chenCount1396`, `chenCount748_lower` and `chenCount748_le_chenCount1394` as *supporting*. `docs/fidelity_audit.md` §8 checks the theorem clause by clause, and every occurrence of `13/96`, `13/94` and `7/48` in v62 (abstract, statement, proof sketch, both remarks, §10) against the Lean: all exact; the paper is not edited.

**72.1 The `7/48` sentence.** "the count with every prime factor at least `X^{7/48}`, with constant `21K/100` in place of `K`" matches `chenCount748_lower` exactly (factor size `X^{7/48}`, constant `21/100 * (vConst * (2e^γ)/1600)`, no premises). It is not a numbered item, so it has a line in the audit and no fidelity row.

**72.2 Building on a small machine.** Each of the two Brief 116 grid files, `SwitchedGrid1394` and `SwitchedGrid748`, reached a peak working set of about `6.1` and `6.0` GB when compiled alone (Windows `PeakWorkingSet64`, sampled every 0.3 s). That figure includes about `3.2` GB of mapped mathlib `.olean` files that every module in the library loads (the median over the modules of a clean build was `3.2` GB, and a small module `ChenCount1394` showed `3.2` GB). Others in the same sample: `SwitchedGrid8b` `4.4` GB, `SwitchedGrid1396` `4.0`–`4.2` GB, `GeneralQ/ICCertificates` `3.7`–`4.1` GB, `SwitchedGrid311` `3.5` GB. Only the two Brief 116 files exceed the baseline by more than about 2 GB, so `tools/build_lowmem.sh` lists exactly those two. The reviewer's `4.5` GB figure for them is a different measurement (another platform and metric); the order of magnitude agrees. At the pinned version (Lake 5.0.0, Lean v4.36.0) `lake build --help` shows no option limiting the number of concurrent module builds, so the script builds the two heavy modules one at a time and then runs an ordinary `lake build`. Timings on a Ryzen 5 7600 (6 cores / 12 threads, 31 GB, Windows 11), unconstrained: `SwitchedGrid1394` `149` s and `SwitchedGrid748` `142` s alone, the rest of the library `1,006` s, about `40` minutes for a complete build of the project's own modules from an empty project build directory. That clean build was run in two segments because the session was interrupted at `18,628/18,867` jobs; the second segment is the `1,006` s one. Mathlib's cache was not touched. On a small machine the last step will take longer in proportion to the core count; I did not measure a constrained machine.

**72.3 The release candidate.** `docs/RELEASE_CANDIDATE.md` is refreshed to the state at Brief 116: unconditional Theorem 41 at `13/94` and the `7/48` count at `(21/100)·K`; conditional Theorem 42 at `3/11` on `wellFactorableWeights_obligation (29/50)` (`H₂`, open), with `H₁` and the refuted `H` listed as superseded; the open obligations; the build commands including the script; the tags. In the endpoint map `chenCount1396_lower` is now marked as superseded by `chenCount1394_lower` (implied by it through `chenCount1394_le_chenCount1396`; still proved, unchanged).

## §73 Brief 118: reproducibility and release audit (records and tooling only)

**73.0 Conclusion.** No Lean file, fingerprint entry or baseline line changed. A genuinely clean clone of tag `brief-117` builds with `tools/build_lowmem.sh` and passes `bash PsiQ2/check.sh` with `CHECK_EXIT:0` (WS1). Lean's own thread and memory settings do not lower the peak working set of the heavy grid module by more than about `1.5%`; the mapped mathlib `.olean` files dominate it (WS2). The release candidate's headlines have no premise where they are described as unconditional, and every place the `3/11` count is described states that it is conditional or, since Brief 112, vacuous as stated; four wording gaps in the records were fixed and none was found in the paper (WS3, `docs/release_audit.md`).

**73.1 The clean build (WS1).** A new clone of `origin` at tag `brief-117` (`33889bc`) under the gitignored `tmp/b118/clean`, with no `.lake` reused. Machine as in §72.2 (Ryzen 5 7600, 12 threads, 31 GB, Windows 11). Elan was the repository's portable one (`.tools/elan-home`), put on `PATH` by hand; a fresh clone does not have it, so a system elan is a prerequisite the test did not exercise.

| phase | wall time |
|---|---|
| `git clone` | 35 s |
| `lake exe cache get` (fetches the mathlib git source, then unpacks 9,116 cached files; no `.olean` download was needed because the machine-wide cache already held them) | 333 s |
| `build_lowmem.sh`: `SwitchedGrid1394` alone, with all its dependencies | 948 s |
| `SwitchedGrid748` alone | 171 s |
| the rest | 1,105 s |
| `build_lowmem.sh` total | 2,224 s (about 37 min) |
| `bash PsiQ2/check.sh` | 505 s, `CHECK_EXIT:0` |

Peak working set (the metric of §72.2: Windows `PeakWorkingSet64` sampled every 0.3 s per `lean.exe` process; it includes about `3.2` GB of mapped mathlib `.olean` files): `SwitchedGrid1394` 6,820 MB and `SwitchedGrid748` 6,703 MB in the lake build, against 6,140 and 5,969 MB when each was compiled alone in §72.2; then `SwitchedGrid8b` 4,416, `SwitchedGrid1396` 4,211, `GeneralQ/ICCertificates` 4,134. The higher figures for the grid modules are measured through `lake build`, not through `lake env lean`. Disk: the finished `lean/.lake` is `9.3` GB (`2.2` GB project build products, `7.1` GB mathlib and the other packages); the clone's own tree is `933` MB. The clone is left in place at `tmp/b118/clean`. The README was missing the first-time cache step in its small-machine block and the real timings and footprint: both added.

**73.2 Memory-ceiling settings (WS2).** Options from `lean --help` at the pinned toolchain (v4.36.0, commit `611c117`): `-j, --threads=num` ("number of threads used to process lean files") and `-M, --memory=num` ("maximum amount of memory that should be used by Lean (in megabytes)"); `lake build --help` has no jobs option. `SwitchedGrid1394` compiled alone with `lake env lean`, in the clean clone:

| setting | wall | peak working set | result |
|---|---|---|---|
| baseline | 203 s | 6,129 MB | ok |
| `-j1` | 938 s | 6,042 MB | ok |
| `-j2` | 556 s | 6,050 MB | ok |
| `-M 3000` | 193 s | 3,148 MB | aborts: `lean::memory_exception: excessive memory consumption detected at 'interpreter'`, exit 127 |
| `-M 5000` | 117 s | 5,001 MB | same abort |
| `-M 5800` | 132 s | 5,801 MB | same abort |
| `-M 6500` | 196 s | 6,128 MB | ok |

So fewer threads cost time (`4.6×` slower at `-j1`) and save about `1.4%` of the peak; the memory limit is a hard stop, not a mode that works within less memory, and the module needs a limit above about `6.1` GB. The mapped mathlib footprint and the elaboration state dominate, as the brief's early-stop rule anticipated. Nothing was added to `build_lowmem.sh`. `lake build <module>` against `lake env lean <file>` was not separately re-measured for this module: in an already-built clone `lake build` would not recompile it, and its from-scratch figure is the 6,820 MB of §73.1. Estimate, not measured: splitting `SwitchedGrid1394` into `k` modules that each import the same mathlib prefix would leave the mapped part (`≈3.2` GB) in every process and divide only the module's own part (`≈3` GB), so a peak near `3.2 + 3/k` GB, for example about `4.7` GB at `k = 2`, and about `3.9` GB at `k = 4`; whether the elaboration state divides evenly was not tested.

**73.3 The audit (WS3, `docs/release_audit.md`).** From Lean, by a scratch metaprogram (printed in the audit file, not library code): every headline, namely `chenCount1394_lower` and its `_omega` form, `chenCount748_lower` and its `_omega` form, `chenCount1396_lower`, `siegelWalfisz_proved`, `exists_prime_almostPrime_two_mul_add_one`, and the three conditional `3/11` forms, uses only `propext`, `Classical.choice` and `Quot.sound`; the unconditional ones have no binder premise and `assumed=[]` in the baseline's closure line; `chenCount311_lower_of_wf` and its `_omega` form have exactly `wellFactorableWeights_obligation (29 / 50)` as their premise. One difference from the expected shape: five hypotheses the unconditional headlines reach (`corollary13_4_obligation`, `smallConductorInput_obligation`, `theorem13_2_obligation`, `primeInputForThm13_2`, `pntLogPowerError`) have baseline status "reduced", not "proved"; the status is global (the implications of Briefs 66, 67, 69, 70 take premises), and inside each unconditional headline they are supplied by theorems with none, which the closure line records. None is open or assumed, so the stop rule did not apply. Text audit: four records overstated or under-qualified, all fixed in this brief and none in the paper: the `ChenCount311` entry and three others in `ARCHITECTURE.md` described `wellFactorableLevel_obligation` as open without saying Brief 112 refuted it as encoded, and one STATUS entry said the unconditional exponent was `13/96` without saying its premise `H` was later refuted. Paper v62: no overstatement found in the abstract, the introduction, Theorem 42, its hypothesis paragraph or §10. The hypothesis register has a row for every open hypothesis and every headline premise.
