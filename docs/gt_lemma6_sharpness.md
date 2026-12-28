# The sharpness of Lemma 6′ — scoping the natural boundary of Theorem 8

**A living scoping document of the group-theory track, written 2026-12-27.**
This document dissects the proof of Lemma 6′ of the paper *A sharp bound for
sums of element orders in non-nilpotent groups of odd order* into its exact
loss points, quantifies — by exact computation — how far the worst cases used
in that proof are from being arithmetically realisable, and poses the
group-theoretic questions whose answers determine the natural boundary of
Theorem 8. It is a scoping and experiment document only: **nothing is proved
formally here, no Lean file is created or modified, no statement here is a new
result or a discovery, and nothing here changes any claim of the paper**. The
informal mathematical reasoning is ordinary rigorous mathematics presented for
assessment, not machine-checked; where a step is a heuristic or an estimate it
is marked as such. The computations are exact (integer and rational arithmetic
throughout) and reproducible: `python3 scripts/gt_lemma6_sharpness_scan.py`.

## 1. Why this lemma is the boundary

Theorem 8 says: for a prime q ≥ 5 with c(q) > τ(q), every non-nilpotent group
G of odd order with smallest prime divisor q and q² ∣ |G| satisfies
ψ′(G) ≤ c(q), with the two-family equality classification. The arithmetic
input — the condition c(q) > τ(q), and behind it the witness search, the
certified computation to 10⁸, and the cited large-prime-factor theorems of
Akbary–Hambrook and Fouvry — exists for exactly one reason: the proof controls
every case of a minimal counterexample structurally *except* the case of a
non-normal or non-centralising Sylow r-subgroup, which is bounded only by
Lemma 6′ at the cost of the ceiling τ(q). If the conclusion of Lemma 6′ could
be strengthened below c(q) uniformly, the arithmetic input would weaken or
evaporate.

Two asymptotic facts frame everything below:

- c(q) is *large*: heuristically the least prime p ≡ 1 (mod q) is about
  q log²q, so c(q) ≈ 1/(2kq) with k small, and c(q)/τ(q) ~ q/(4k) → ∞. The
  margin is never the problem; it widens. What is needed is only a *proof*
  that some good configuration exists — or no arithmetic input at all.
- Unconditionally, the least prime in a progression is polynomially bounded
  (Linnik-type effective results), so c(q) is at least about q^(−L) for a
  moderate explicit exponent L. If the Lemma-6′ ceiling ever dropped below
  that trivial lower bound for c(q), the arithmetic input would evaporate
  entirely — no witnesses, no computation, no cited analytic theorems. This
  is an ambitious target (it requires roughly τ(q) → o(q^(−L))), but it is
  the correct formulation of the prize, and every partial improvement of the
  ceiling translates directly into a weaker arithmetic condition in the
  intermediate region.

## 2. The loss decomposition of the proof

*Corrected 2026-12-27 at the gt-brief-13 stop-and-report; see §10. The
decomposition below was originally presented as exact. It is not: it omitted
the generator-counting loss now recorded as L7, and it misstated the proof's
use of the congruence. The corrected table and text below are still the
reviewer's reading, not a re-extraction from the proof term — the exact
machine-checked chain is Workstream 1 of gt-brief-13.*

The proof of Lemma 6′ (paper §5.2; machine-checked as
`psiRatio_le_of_nonnormal_cyclic_sylow`) decomposes ψ(G) over the r-elements
y of G = M ⋊ P and divides by ψ(n). Three terms result, and the final τ(q) is
obtained from them by a chain of worst-case substitutions. The loss points,
in the order they occur:

| loss point | what is used | what is true | nature |
|---|---|---|---|
| L1 (central term) | R(r, a) ≤ R(r, 1) ≤ 1/(q² + 3q + 3), using a = 1 and r = q + 2 minimal | the ratio is at most R(r, a) with the actual a, r | structural, essentially irreducible in generality — but see Q4 |
| L2 (full-order term) | n_r·ψ(s/n_r)/ψ(s) ≤ (q+1)²/q⁴ uniformly | the drop factorisation is a product over the prime divisors of n_r, and its worst-case shapes are constrained arithmetically | arithmetic slack, quantified in §4 |
| L3 (low-order term) | t_y ≥ 2r + 1 uniformly for every noncentral y | t_y is odd, composite, ≡ 1 (mod r), with all prime factors in [q, r) | arithmetic slack, quantified in §3 — but note this term is *lower-order* in the first place |
| L4 (counting) | low-order elements counted across all Sylows with the uniform centraliser bound; no use of intersections | distinct Sylows intersect, and an element lying in several is overcounted | structural slack, unquantified |
| L7 (generator counting, added 2026-12-27) | the sum over full-order (generator-order) elements is enlarged to the sum over *all* r-power elements, then bounded by nᵣ·psiC(rᵃ), which counts every element of the cyclic Sylow — identity and lower orders included | only the φ(rᵃ) generators of each cyclic Sylow have order rᵃ; the enlargement is strict whenever any low-order or central r-element exists | structural slack distinct from L4 (which is overcounting *across* Sylows); magnitude unquantified — see the reviewer note in §10 |
| L5 (additivity) | the three worst cases are summed | they cannot in general be simultaneously attained by one group | structural, the cheapest possible win if inconsistent — see Q1 |
| L6 (the τ substitution) | n_r/(2r + 1) < q/2 from n_r < qr | n_r itself satisfies the same congruence-and-factor constraints as every t_y — and for many (q, r) *no valid n_r < qr exists at all* | arithmetic, quantified in §3 |

The single most important fact visible in this table — corrected wording,
see §10 — concerns the congruence constraint t ≡ 1 (mod r). It is **not**
true that the congruence is never used in the proof, as this section
originally claimed: in the machine-checked proof, `t ≡ 1 [MOD r]` is derived
and used in exactly two places — to obtain the uniform `t ≥ 2r + 1`
(`two_mul_add_one_le_of_modEq_one_odd`) and to obtain the compositeness of
`t` (`not_one_lt_and_lt_of_modEq_one`, feeding the drop factorisation). What
is true, and still the substantive point: **the congruence is used only
through those two coarse consequences; none of its sharper arithmetic
content is exploited**. Every index that appears — each t_y, and n_r itself
— is an odd composite congruent to 1 modulo r with all prime factors in
[q, r), and the conjunction is rigid: the proof's uniform worst case
t = 2r + 1 is rarely a valid composite at all, and the drop factorisation's
worst shape t = q² is congruence-forbidden in every case (§4). The
experiments below quantify how much of the proof's worst case this
excludes before any group theory enters.

A second framing fact: the three terms are not the same size. The central
term (L1) and the full-order term (L2) are both of order 1/q² and together
account for essentially all of τ(q) ≈ 2/q²; the low-order term (L3/L4) is of
order 1/q³ or smaller in the τ-regime. Consequently **improving L3 alone is
nearly pointless** — an early version of this scoping note hypothesised the
opposite, and the decomposition corrected it. The value of the arithmetic
analysis is concentrated in L2 and in the vacuity phenomenon L6.

## 3. Experiment 1: the index arithmetic

`scripts/gt_lemma6_sharpness_scan.py` scans, for primes 5 ≤ q ≤ 100 and
q < r ≤ 300 (1104 pairs), the valid composites t = kr + 1 in increasing order
(k even, since t must be odd), testing compositeness and the factor-range
constraint in exact arithmetic. The first hit T(q, r) is therefore exactly
the smallest admissible index. Findings:

**F1. The proof's worst case t = 2r + 1 is realised in only 26 of 1022 pairs
where any valid composite exists** — and those pairs concentrate at q = 5,
where 2r + 1 most easily has all its prime factors ≥ q. Example: at (5, 17),
2r + 1 = 35 = 5·7 is itself a valid composite, so *no arithmetic improvement
of L3 is available at that pair at all*. Improvement is real but non-uniform;
median T/(2r + 1) over the scanned pairs is about 11, with a long tail into
the thousands.

**F2. The original scan printed 490 vacuous pairs, but that count omitted
the 82 pairs with no hit in the scan window; since `k < q` for every `t < qr`,
those no-hit pairs are vacuous too, so the exact original-range count is 572 of
the 1104 pairs — just over half — with no valid n_r < qr at all.** For such a
pair, the smallest valid composite already exceeds qr, so a group with those
parameters in the τ-regime (non-normal cyclic Sylow r-subgroup, n_r < qr)
**cannot exist, for purely arithmetic reasons, before any group theory**.
Examples: at (5, 7) the only valid composites are powers of 5 congruent to 1
mod 7, the smallest being 5⁶ = 15625 against qr = 35; at (5, 11) the smallest
is 3125 against qr = 55. The vacuous pairs are densest when r − q is small,
because the factor range [q, r) contains few primes. This suggests — as a
strictly arithmetic matter — that a large portion of the Lemma-6′ case space
is empty; what is unknown is whether the remaining portion is dense in the
cases that matter, and whether any of it is group-theoretically realisable
(§5).

**F3. Where the τ-regime is non-vacuous, the smallest valid n_r is usually a
small composite** — at (5, 17) it is 35, at (5, 19) it is 77 — so vacuity
cannot be the whole story, and the realizability questions of §5 are
genuinely loaded.

## 4. Experiment 2: the drop factorisation's worst case is unattainable

The uniform bound (q+1)²/q⁴ of loss point L2 comes from maximising the
per-prime drop factor ℓʲ·ψ(ℓ^(b−j))/ψ(ℓ^b) over shapes: the worst shapes are
a single smallest prime at exponent 2 (t = q², factor about (q+1)/q³) or a
squarefree product of the two smallest available primes (factor about
((q+1)/q²)((q′+1)/q′²)). But:

- t = q² requires q² ≡ 1 (mod r), i.e. r ∣ (q−1)(q+1), impossible for a prime
  r > q. **The single worst shape is arithmetically excluded in every case.**
- t = qq′ requires qq′ ≡ 1 (mod r). This is satisfiable — at (5, 17),
  35 ≡ 1 (mod 17) — so the second worst shape is *sometimes* in play, and at
  (5, 17) the realisable drop ratio against the uniform bound is 0.67: modest
  improvement.

The scan computes, at the smallest valid composite T(q, r), the drop factor
in the maximal-exponent alignment (every exponent in s equal to its exponent
in t; the dependence on the exponents in s is weak — a caveat flagged here as
scoping precision, since the true worst case is a small arithmetic
optimisation not yet performed). Ratios of the realisable drop to the proof's
uniform bound at sample pairs: 0.67 at (5, 17), 0.14 at (5, 29), 0.008 at
(7, 13), 0.001 at (5, 7). The picture: **the L2 slack is small exactly where
the worst shapes are arithmetically in play (small q, well-placed r), and
very large elsewhere**. A uniform improvement of L2 valid for all (q, r)
therefore cannot come from arithmetic alone at small q — which is exactly
where the machine-checked range q ≤ 10⁴ lives — but the *shape* of the
improvement at larger q is strong. This nuance matters for brief design: an
arithmetic-constraints-strengthened Lemma 6′ would improve the boundary for
large q substantially more than for small q.

## 5. The realizability questions (the group theory proper)

The arithmetic analysis bounds what the indices can be. It says nothing about
whether groups with those indices exist. This is the heart of the matter, and
it cuts against the worst cases in a way pure arithmetic does not, as the
following example — worked out informally during scoping — shows.

**The action constraint.** In the Lemma-6′ shape G = M ⋊ P with P cyclic of
order r^a, the conjugation action of P on M is a homomorphism into Aut(M),
and the orbit structure of the Sylows is the orbit structure of this action.
For the index t_y to be small, the action must have small nontrivial orbits —
in particular r must divide |Aut(M)| in a way compatible with small orbits.
But Aut(M) for an r′-group M whose prime divisors lie in [q, r) is highly
constrained: for P to act nontrivially on a cyclic factor C_ℓ one needs
r ∣ ℓ − 1, impossible since ℓ < r; so the action must be on *composite*
r′-structure — powers C_ℓ^k with r ∣ |GL(k, ℓ)|, i.e. k at least the
multiplicative order of ℓ modulo r, or on nonabelian r′-structure. At (5, 17):
the arithmetic allows n_r = 35 (section 3), but the orders of 5, 7, 11 modulo
17 are all 16, and only 13 has order 4 — so any faithful-ish action of C_17
on a {5, 7, 11, 13}-group already forces M enormous (at least 13⁴ = 28561
dividing its order) before the orbit arithmetic even begins. **The
representation theory of the action excludes small worst cases that the
congruence arithmetic allows.** Whether this exclusion is systematic — whether
small n_r realisable arithmetically always force large |G| or small exponent
structure that itself lowers ψ′ — is the deepest open question in this
scoping.

The questions, in the order the investigation should take them:

- **Q1 (joint consistency, cheapest first).** Write out the exact equality
  conditions of every step of the proof as machine-checked, and ask whether
  the three worst cases (central, full-order, low-order) can hold
  simultaneously in one group. The full-order term is large when n_r is a
  small bottom-prime composite; the central term is large when the centre is
  large (e close to a); the low-order term is large when many low-order
  elements have small centralisers. Are these even consistent? If not, the
  sum-of-worst-cases bound improves by a constant factor with no new
  mathematics — and even a constant-factor improvement of the ceiling
  translates directly into a weaker arithmetic input.
- **Q2 (the action constraint, systematic form).** For P = C_{r^a} acting on
  an r′-group M with all prime divisors in [q, r), what is the smallest
  possible nontrivial orbit length, as a function of the available primes and
  the multiplicative orders of those primes modulo r? Is the arithmetic
  quantity T(q, r) of §3 ever the true minimum once the action constraint is
  imposed, or is the true minimum generically much larger?
- **Q3 (vacuity, exact form).** For which (q, r) does there exist any group
  at all in the Lemma-6′ shape — and how does the answer compare with the
  arithmetic vacuity of F2? The arithmetic gives necessity; group
  constructions give sufficiency for some pairs. Is there a pair in the
  τ-regime where a group exists and ψ′ can be computed exactly?
- **Q4 (the central term).** The central-term worst case needs e = a − 1: a
  large central r-part coexisting with non-normality of P. What does that
  force? G/Z(G) has smaller smallest-prime-to-largest-prime structure; can
  induction on the centre strip the central term down? Note the central term
  is ~1/r² regardless of a, so this is the hardest term to move and
  ultimately controls how far the ceiling can fall.
- **Q5 (examples).** Construct the smallest groups in the Lemma-6′ shape for
  the non-vacuous small pairs — (5, 17) with n_r = 35 is the natural first
  target — and compute ψ′ exactly. The contiguous order-at-most-2000 part
  of the GAP SmallGroups library does not cover the natural order
  17·25·7 = 2975, but the documented library also covers cubefree orders up to
  50000, including 2975; the original sentence that the library simply “tops
  out” below that order was therefore too crude. GAP is not installed on the
  gt-brief-13 machine, so the examples below remain construction-by-hand
  territory regardless. Even a handful of exact values would calibrate how far
  τ(q) is from reality.

## 6. What improvement would mean for the paper

Scenarios, in decreasing order of ambition:

1. **Ceiling below the trivial lower bound for c(q)** (o(q^(−L)) with L an
   effective Linnik exponent): the arithmetic input evaporates; Theorem 8
   holds for every q unconditionally with no computation and no cited
   analytic theorems. This requires moving all three terms, especially Q4 —
   not a realistic first-brief target, but the correct statement of the end
   game.
2. **Ceiling reduced by explicit arithmetic constraints** (L2/L6 hardened to
   the realisable-drop and index minima, per (q, r) or uniformly): the
   witness condition of Proposition 9′ relaxes polynomially — e.g. a ceiling
   of order q^(−3) would ask only for primes p up to about q³/2 rather than
   q²/2, which is both analytically easier and computationally cheaper. The
   finite gap would not close but the cited input weakens.
3. **Constant-factor improvement** (Q1 inconsistency): the same qualitative
   picture with a better constant; affects the small-q end of the certified
   computation, little else. Cheap and honest.
4. **Negative results**: if Q5 produces groups in the Lemma-6′ shape with ψ′
   close to the realisable arithmetic bounds, then τ(q) is nearer sharp than
   hoped, the arithmetic input is the true boundary, and the finite gap is
   honestly permanent absent new analytic number theory. The paper's framing
   already says exactly this, so a negative outcome costs nothing and
   settles the boundary question — a no-lose investigation either way.

## 7. Proposed sequence

1. **A scoping brief** (no Lean): answer Q1 on paper from the machine-checked
   proof's exact equality chain; work the (5, 17) example of Q5 as far as
   hand construction allows; implement the exact drop optimisation of §4
   (currently a flagged approximation) and the action-constraint minimum of
   Q2 as exact computations. Deliverable: a sharpened picture of which terms
   can move and by how much, plus the first exact extremal values.
2. **Conditionally on that, a proof brief**: the strengthened conjugate
   counting lemma in Lean, additive alongside
   `psiRatio_le_of_nonnormal_cyclic_sylow` in the established pattern, with
   the frozen statements untouched. Cost cannot be estimated before the
   scoping brief; the shape of the work — index arithmetic, congruence
   reasoning, the existing coprime decomposition infrastructure — is within
   the demonstrated technology of the track.
3. **Independent and cheap**: the literature search for better effective
   shifted-prime theorems (the exp(exp(13.47)) is Akbary–Hambrook's constant,
   not a law of nature), and the GRH question for the witness condition.
   Neither closes the gap alone; both are documentation-level work.

## 8. Honesty frame

Nothing in this document is evidence that Theorem 8 extends beyond what the
paper states, and nothing here weakens the paper's honest statement of what
is open. The experiments are exact computations over finite enumerated ranges
and are labelled with those ranges. The informal reasoning of §§2–5 is
ordinary mathematics presented for assessment; it has not been machine
checked, and several steps — marked as they occur — are estimates or
shape-indicators rather than exact optimisations. If the investigation
proceeds, every load-bearing step enters Lean in the usual way or does not
enter the paper at all.

## 9. gt-brief-13 Step 0: reproduction and the corrected action example

**Added 2026-12-27 for gt-brief-13.** This section records the foundation of
the round-one investigation. It proves nothing formally and does not change
any earlier section.

### 9.1 Reproduction of the headline scan

Running

```text
python3 scripts/gt_lemma6_sharpness_scan.py
```

reproduced the scoping counts exactly over primes `5 ≤ q ≤ 100`,
`q < r ≤ 300`: `1022` of `1104` pairs have a valid composite in the scan;
`26` have `T(q,r) = 2r+1`; and `490` have no valid `n_r < qr`. The sample
realisable-drop ratios were also reproduced: `0.6729` at `(5,17)`,
`0.1356` at `(5,29)`, `0.0079` at `(7,13)`, `0.0013` at `(5,7)`,
`0.6052` at `(7,19)`, and `0.2290` at `(5,47)`. The runtime was about
7 seconds on the working machine. This is exact computation over the stated
range, not a theorem.

### 9.2 The (5,17) multiplicative orders, computed

Direct computation gives

| prime `ℓ` | powers of `ℓ` modulo 17 up to first `1` | `ord_17(ℓ)` |
|---:|---|---:|
| 5 | `5,8,6,13,14,2,10,16,12,9,11,4,3,15,7,1` | 16 |
| 7 | `7,15,3,4,11,9,12,16,10,2,14,13,6,8,5,1` | 16 |
| 11 | `11,2,5,4,10,8,3,16,6,15,12,13,7,9,14,1` | 16 |
| 13 | `13,16,4,1` | 4 |

Hence the smallest available prime power rank forced by this order argument
is `13⁴ = 28561`, and indeed `17` divides `|GL(4,13)|`. This computation is
exact.

### 9.3 The correct elementary action statement

The informal scoping statement needs two corrections of precision. It is not
correct to argue “a cyclic factor is impossible, therefore composite
structure is required”, and it is not correct to imagine the action as
preserving a chosen factorisation of `M` factor by factor. The correct
elementary statement is about the **rank of a whole primary component**, and
it is proved here as ordinary mathematics.

Let `A` be a finite abelian `ℓ`-group, or more generally a finite `ℓ`-group,
and write `d` for its rank, equivalently `dim_{F_ℓ}(A/Φ(A))`. The natural
action of `Aut(A)` on `A/Φ(A) ≅ F_ℓ^d` has kernel an `ℓ`-group (the Burnside
basis theorem for `ℓ`-groups). Consequently, if an automorphism of `A` has
prime order `r ≠ ℓ`, its image in `GL(d,ℓ)` is still of order `r`; it cannot
be killed by the reduction map. Since

```text
|GL(d,ℓ)| = ℓ^{d(d−1)/2} ∏_{1≤i≤d} (ℓ^i − 1),
```

such an element can exist only if `r ∣ ℓ^i − 1` for some `i ≤ d`; therefore
`d ≥ ord_r(ℓ)`. Conversely `GL(d,ℓ)` does contain an element of prime order
`r` when `d = ord_r(ℓ)` (a Singer cycle on the one-dimensional `F_{ℓ^d}`
space), so the rank bound is sharp for elementary abelian `ℓ`-groups.

Now specialise to an **abelian** `{5,7,11,13}`-group

```text
M = A_5 × A_7 × A_11 × A_13
```

with `A_ℓ` its `ℓ`-primary component. Automorphisms preserve the primary
components because element orders differ, so `Aut(M)` is the product of the
`Aut(A_ℓ)`. If `M` admits an automorphism of order `17`, then its component
on at least one `A_ℓ` has order `17`, and the previous paragraph forces
`rank(A_ℓ) ≥ ord_17(ℓ)`. By the table above the cheapest possibility is
`ℓ = 13`, rank at least `4`, hence `13⁴ = 28561` divides `|M|`. This is the
precise content of the informal `(5,17)` action constraint **for abelian
`M`**.

The same argument applies if `M` itself is a single prime-power group, by the
Burnside basis theorem. It does **not**, without further work, apply to an
arbitrary nonabelian mixed-order `M`: an order-`17` automorphism need not
preserve a prechosen Sylow subgroup, and small nonabelian groups can have
automorphism groups larger than their elementary abelianisation alone would
suggest. Thus the `13⁴` lower order is verified as an exact elementary rank
bound for abelian `M` (and for a one-prime `M`), not yet as a universal
nonabelian statement. What is verified about the Lemma-6′ action is only
this: non-normality of the cyclic `17`-Sylow forces a nontrivial conjugation
image in `Aut(M)`, and because that image is a nontrivial cyclic `17`-group
it contains an automorphism of order `17`. The rank consequence then follows
under the abelian-mixed-component restriction just stated. Nothing stronger
is claimed here.

## 10. Review correction: the gt-brief-13 stop-and-report (2026-12-27)

The gt-brief-13 executor stopped in Workstream 1, as the spec's
stop-and-report conditions require, on two defects in this document. Both
were verified by the reviewer against the machine-checked proof
(`lean/PsiQ2/General/NonNormalSylowGeneral.lean`) before correction:

1. **The congruence claim was false as written.** The original text asserted
   the congruence `t ≡ 1 (mod r)` is never used in the proof. In fact `hmod`
   is passed to `two_mul_add_one_le_of_modEq_one_odd` (line 536) for the
   uniform `t ≥ 2r + 1`, and to `not_one_lt_and_lt_of_modEq_one` in the proof
   of compositeness `htnp` (an input of `psiC_div_le_base_sq_scaled`). The
   corrected §2 text states what survives: the congruence is used only
   through these two coarse consequences, never through its sharper
   arithmetic content. The scan design is unaffected — its validity set was
   always "odd composite ≡ 1 (mod r) with factors in [q, r)", consistent
   with everything the proof uses.

2. **The loss decomposition omitted a seventh loss.** In
   `sum_generator_primePower_weighted_le` the sum over generator-order
   elements is first enlarged to the sum over all r-power elements
   (`horder_subset`) and then bounded by `nᵣ·psiC(rᵃ)`, where `psiC(rᵃ)`
   is the full element-order sum of the cyclic Sylow, identity and lower
   orders included. This is a real loss distinct from L4: L4 is overcounting
   *across* intersecting Sylows; this loss occurs *inside* each cyclic Sylow
   and in the enlargement step itself. It is now recorded as L7 in the table.

**Reviewer note for Workstream 1 — to be verified, not trusted.** Two
elementary observations bear on the magnitude of L7. (i) An element of order
exactly rᵃ generates its own cyclic Sylow r-subgroup, and if it lay in a
second Sylow the two would coincide — so generator-order elements lie in
**exactly one** Sylow each, the L4-style intersection overcounting does not
apply to them at all, and their exact order-sum should be
`nᵣ·φ(rᵃ)·rᵃ`. (ii) The within-Sylow ratio
`psiC(rᵃ)/(φ(rᵃ)·rᵃ)` is asymptotic to `1 + 1/(r²−1)` — about 1.04 at
r = 5, less at larger r — so if (i) holds, the *counting* part of L7 is
small and the significant slack in the full-order term sits elsewhere: in
the enlargement (central and low-order elements counted in the full-order
budget) and in the centraliser bound. WS1 should quantify this exactly from
the proof term, not from this note.

The gt-brief-13 stop condition is resolved by these corrections; the
workstream proceeds with the corrected decomposition, treating the exact
machine-checked chain — not this document's table — as authoritative.

## 11. Workstream 1: the machine-checked equality chain and Q1

**Added 2026-12-27 for gt-brief-13, after the review correction in §10.**
This section is an extraction from the current proof term of
`psiRatio_le_of_nonnormal_cyclic_sylow` in
`lean/PsiQ2/General/NonNormalSylowGeneral.lean`, followed by ordinary
mathematical reasoning. Nothing in this section is newly machine-checked.
When an equality comment goes beyond what the proof term itself exposes, it
is labelled as fresh ordinary reasoning.

### 11.1 Notation used below

The proof writes

```text
M = ker(transferSylow P),   Z_r = Z(G) ∩ P,
n = #Syl_r(G),              s = |M|,
a = v_r(|G|),               X = psiC(r^a),
W = psiC(r^(a−1)),          R = W/X,
Y = psiC(s),                Z = psiC(s/n),
A = psi(Z_r),               B = psi(M),
E = (q+1)^2/q^4,            base = 2r+1.
```

For an `r`-power element `y`, `C(y)` is its centraliser inside `M`. The exact
cyclic-prime-power formula, machine-checked as `psiC_prime_pow`, is

```text
psiC(r^m) = (r^(2m+1)+1)/(r+1).
```

### 11.2 The inequality chain actually used by the proof term

The following is the order in which the formal proof assembles the estimate.
Equalities used only for rearrangement are not listed as losses.

| step | machine-checked step | equality/loss annotation |
|---|---|---|
| S0 | `psi G ≤ Σ_y order(y)·psi(C(y))`, over all `r`-power elements `y` | Proved by choosing prime-power/coprime-part decompositions. Fresh ordinary reasoning: the commuting coprime-order decomposition of a finite group element is unique, so the parametrisation is in fact bijective and this step can be equality. That uniqueness is not exposed by the present proof term. |
| S1 | split the sum into central `y`, noncentral generator-order `y` (`order(y)=r^a`), and noncentral lower-order `y` | Exact disjoint decomposition; no loss. |
| S2 | for central `y`, `C(y)=M`, so the central weighted sum is `(Σ_central order(y))·psi(M)` | Exact. |
| S3 | `Σ_central order(y) ≤ psi(Z_r)` | The proof uses an injection. Fresh ordinary reasoning: the reverse inclusion is immediate, since every element of `Z_r` is a central `r`-power element; hence this is actually equality. |
| S4 | central numerator therefore bounded by `A·B`; after division, `(A/X)(B/Y) ≤ A/X` using `B≤Y` (AAI on `M`) | Equality in the second inequality requires the AAI comparison for `M` to be sharp (in particular cyclic `M` is the sharp case). The exact equality class is not used by the proof term. |
| S5 | `A/X ≤ R`: write `|Z_r|=r^e` with `e<a`, use `psi(Z_r)≤psiC(r^e)` and monotonicity in `e` | The first comparison is generically AAI, but fresh ordinary reasoning: `Z_r` is a subgroup of the cyclic group `P`, hence is itself cyclic, so `psi(Z_r)=psiC(r^e)` exactly. The nontrivial equality condition is therefore just `e=a−1` (strict monotonicity in the exponent is fresh but elementary). |
| S6 | for each noncentral generator-order `y`, its centraliser index in `M` is exactly `n`; hence `|C(y)|=s/n`, and `psi(C(y))≤psiC(s/n)` by AAI | The index computation is exact. Equality of the displayed centraliser comparison is the corresponding AAI equality condition for that centraliser. |
| S7 | the generator order-sum is enlarged: `Σ_gen order(y) ≤ Σ_all-r-power order(y) ≤ n·psiC(r^a)=nX` | This is L7 together with ordinary intersection overcounting. The first enlargement is strict whenever any non-generator `r`-power element exists. The second injection counts every element of every cyclic Sylow, including identity and lower-order elements, and can repeat elements lying in intersections. Exact generator counting is analysed in §11.3. |
| S8 | for a noncentral `y`, `t_y=[M:C(y)]` satisfies `t_y≡1 mod r`; it is odd, composite, divides `n` and `s`, and its prime factors are at least `q`; then `t_y≥2r+1` | The congruence is genuinely used here, but only to obtain compositeness and the coarse lower bound `2r+1`. No sharper congruence arithmetic is used. |
| S9 | `psi(C(y))≤psiC(s/t_y)` by AAI, then `t_y psiC(s/t_y)/psiC(s)≤E` by the weighted-divisor estimate, and finally `psiC(s/t_y)≤E·psiC(s)/(2r+1)` using `t_y≥2r+1` | Several arithmetic inequalities are chained. Equality would require simultaneous sharpness of the per-prime weighted-drop estimates, the composite-factor product estimate, and `t_y=2r+1`; these conditions are not exposed as a package in the proof term and are generally inconsistent with the congruence constraints analysed later. |
| S10 | the low-order order-sum is bounded by `n·psiC(r^(a−1))=nW` by counting low elements inside all cyclic Sylows | This is L4: elements in intersections of distinct Sylows can be counted repeatedly. |
| S11 | divide the three-term numerator bound by `Y·X` and rearrange exactly as `(A/X)(B/Y)+nZ/Y+(W/X)(n/base·E)` | Exact algebra. |
| S12 | use `(A/X)(B/Y)≤R`, `nZ/Y≤E`, and leave the low term as `R(n/base·E)`, giving the machine endpoint `psiRatio≤R(1+(n/base)E)+E` | The first inequality combines S4/S5; the second is the same weighted-divisor estimate applied to `t=n`. The low term is not further constrained. |
| S13 | in `psiRatio_le_tau`, substitute `R≤1/(r^2−r+1)≤1/(q^2+3q+3)` and `n/(2r+1)<q/2` | These are genuine worst-case substitutions. The second is strict, although the formal endpoint is stated with `≤`. The first is sharpest at `a=1` and `r=q+2`. |

The corrected role of the congruence is exactly as in §10: it is used in S8,
and in the proof that `t_y` and `n` are composite, but only through coarse
consequences. The sharper factorisation and congruence constraints are not
used by the machine proof.

### 11.3 Exact generator counting: the two reviewer observations

Both reviewer observations in §10 are correct as ordinary elementary
mathematics.

First, if `order(y)=r^a`, then `zpowers(y)` has order `r^a` and is therefore
itself a Sylow `r`-subgroup. Any Sylow subgroup containing `y` contains
`zpowers(y)`; equality of cardinality forces equality of the subgroups.
Thus a generator-order element lies in exactly one Sylow `r`-subgroup. In a
cyclic Sylow of order `r^a`, exactly `φ(r^a)` elements have order `r^a`.
Consequently the exact generator order-sum is

```text
Σ_gen order(y) = n·φ(r^a)·r^a.
```

No intersection overcounting applies to these elements.

Second, the non-generator elements of a cyclic group of order `r^a` are
precisely the elements of its unique subgroup of order `r^(a−1)`, so

```text
psiC(r^a) = r^a φ(r^a) + psiC(r^(a−1)).
```

Indeed,

```text
r^a φ(r^a) = (r−1)r^(2a−1)
```

and the displayed identity follows immediately from
`psiC(r^m)=(r^(2m+1)+1)/(r+1)`. Therefore the exact generator order-sum is
`n(X−W)`, not `nX`. The machine proof's enlargement overcounts the exact
generator budget by exactly `nW` before centraliser weights are applied.
Equivalently, after division by `X`, the exact generator count contributes a
factor `1−R` rather than `1`.

The within-Sylow inflation ratio is exactly

```text
psiC(r^a)/(r^a φ(r^a))
  = X/(X−W)
  = (r^(2a+1)+1)/((r^2−1)r^(2a−1))
  = r^2/(r^2−1) · (1+r^(−(2a+1)))
  → 1+1/(r^2−1)     as a→∞.
```

Thus the counting inflation is small — its limiting factor is about `1.0417`
at `r=5` and decreases with `r` — and it is not uniform in `a` in the other
direction: for fixed `r`, `R→0` as `a→∞`, so the improvement in the
generator order count alone tends to zero. The important point for the
uniform ceiling is the interaction with the central term, analysed below.
The remaining large slack in the full-order term is therefore not principally
the small generator-counting factor; it is the centraliser/drop comparison
`nZ/Y≤E` together with the double use of lower-order elements in the machine
budget.

### 11.4 The large-centre case collapses the low-order term

The key joint-consistency fact is the one suggested in the brief, and it is
rigorous elementary mathematics.

Suppose the central term is maximal in the sense `e=a−1`, so
`|Z_r|=r^(a−1)`. Because `P` is cyclic, `Z_r` is its unique subgroup of
order `r^(a−1)`, and hence consists exactly of the elements of `P` of order
at most `r^(a−1)`. The centre is normal in `G`. If `Q=gPg^{-1}` is any other
Sylow `r`-subgroup, then `gZ_rg^{-1}` is a central subgroup of `Q` of order
`r^(a−1)`; uniqueness in the cyclic group `Q` makes it the unique subgroup
of that order. Therefore every element of order at most `r^(a−1)` in every
Sylow `r`-subgroup is central in `G`. Since every lower-order `r`-power
element lies in some Sylow subgroup, there are **no noncentral lower-order
`r`-power elements at all**. The low-order filtered sum is empty, not merely
small.

Hence the exact qualitative worst cases are jointly inconsistent:

```text
central worst case (e=a−1)  ⇒  low-order noncentral term = 0.
```

The argument above does not exclude a small composite `n`, and it does not
exclude the full-order centraliser worst case; whether those are compatible
with the large-centre case is a separate realizability question. Thus the
inconsistency proved here is specifically between the central and low-order
worst cases, not among all three in the stronger sense.

### 11.5 Absorbing the low-order term when the centre is smaller

The dichotomy can be quantified. Assume the τ-regime hypotheses
`r≥q+2`, `n<qr`, and `q≥5`, and write `u=n/(2r+1)`. Then

```text
uE < (q/2)·(q+1)^2/q^4 = (q+1)^2/(2q^3).
```

If `e≤a−2` (so necessarily `a≥2`), the central term is bounded not by `R`
but by

```text
R_2 = psiC(r^(a−2))/psiC(r^a).
```

Put

```text
ρ = R_2/R = psiC(r^(a−2))/psiC(r^(a−1))
        = (r^(2a−3)+1)/(r^(2a−1)+1).
```

For fixed `r` this decreases with `a`, so its maximum occurs at `a=2`:

```text
ρ ≤ 1/(r^2−r+1) ≤ 1/(q^2+3q+3).
```

For `q≥5`, the two pieces are bounded independently by their values at
`q=5`:

```text
ρ + uE < 1/(5^2+15+3) + 36/(2·125)
       = 1/43 + 18/125
       = 899/5375 < 1.
```

Consequently

```text
R_2 + R uE = R(ρ+uE) < R.
```

Thus, when the centre drops by at least two exponents, the slack lost in the
central term is already larger than the entire machine-estimated low-order
term. The low-order term can therefore be absorbed uniformly in the
τ-regime. This is ordinary rigorous mathematics using exact rational
arithmetic; it is not machine-checked.

### 11.6 The candidate strengthened chain and exact improvement over τ

Using exact generator counting from §11.3, the two cases are:

- **`e=a−1`.** The low term vanishes, so

  ```text
  psiRatio ≤ R(B/Y) + (1−R)(nZ/Y)
           ≤ R + (1−R)E.
  ```

- **`e≤a−2`.** The low term may be present, but the absorption inequality
  of §11.5 gives

  ```text
  psiRatio ≤ R_2 + (1−R)E + R uE
           < R + (1−R)E.
  ```

Therefore, in the τ-regime, ordinary mathematics gives the uniform shape

```text
psiRatio ≤ R + (1−R)E.       (candidate, not machine-checked)
```

Since `0<E<1`, the right side is increasing in `R`:

```text
R+(1−R)E = E+(1−E)R.
```

The machine proof already supplies `R≤1/(q^2+3q+3)` when `r≥q+2`. Writing
`D=q^2+3q+3`, the corresponding uniform candidate ceiling is

```text
τ₁(q) = 1/D + (1−1/D)·(q+1)^2/q^4
      = (2q^4+5q^3+9q^2+7q+2)/(q^4(q^2+3q+3)).
```

For comparison, the machine-checked τ is

```text
τ(q) = (4q^4+11q^3+22q^2+19q+6)/(2q^4(q^2+3q+3)).
```

Exact rational algebra gives

```text
τ(q)−τ₁(q) = (q+1)^2(q+2)/(2q^4(q^2+3q+3)),
```

so the improvement is of order `1/(2q^3)`. At `q=5`,

```text
τ(5)  ≈ 0.0842046511628,
τ₁(5) ≈ 0.0795162790698,
τ(5)−τ₁(5) ≈ 0.00468837209302,
τ₁(5)/τ(5) ≈ 0.944321696863.
```

The exact ratio is

```text
τ₁(q)/τ(q)
  = 2(2q^4+5q^3+9q^2+7q+2)/(4q^4+11q^3+22q^2+19q+6) → 1
```

as `q→∞`. Hence this is **not** a `q`-independent constant-factor improvement
of the ceiling, even though at each fixed `q` the factor is explicit. It is
an exact removal/absorption of the low-order `1/q^3`-scale term. The dominant
`1/q^2` central and full-order terms remain.

### 11.7 Q1 verdict

**Verdict: the three worst cases are jointly inconsistent.** More precisely,
the central worst case `e=a−1` forces the noncentral low-order term to be
zero; and even when `e≤a−2`, the central-term slack absorbs the entire
machine-bounded low-order term throughout the τ-regime. Combining this with
exact generator counting gives the candidate improvement from `τ(q)` to
`τ₁(q)` displayed above.

Status labels:

- machine-checked today: the chain S0–S13 and the current endpoint
  `psiRatio_le_of_nonnormal_cyclic_sylow` / `psiRatio_le_tau`;
- ordinary rigorous mathematics in this document: unique-decomposition
  exactness of S0, exact central element enumeration, exact generator
  counting, the large-centre collapse, the absorption inequality, and the
  candidate `τ₁` ceiling;
- heuristic: nothing in this section.

## 12. Workstream 2: exact arithmetic, upgraded

**Added 2026-12-27 for gt-brief-13.** The computations in this section are
exact integer/rational computations made by
`scripts/gt_lemma6_sharpness_exact.py`; they are not machine-checked theorems
and they are not heuristic. The ordinary mathematical reductions used to make
the searches finite are displayed here. Two errors of precision in the earlier
scoping text were corrected in place while preparing this section: the exact
original-range vacuity count is 572, not 490, and the SmallGroups coverage of
order 2975 had been stated too crudely.

### 12.1 The exponent alignment in the drop optimisation

Let `t = ∏ ℓ^j` divide `s`, and write `b = b_ℓ` for the exponent of `ℓ` in
`s`. Multiplicativity of `psiC` gives the exact factorisation

```text
t·psiC(s/t)/psiC(s)
  = ∏_{ℓ^j||t} ℓ^j · psiC(ℓ^(b−j))/psiC(ℓ^b).
```

Prime factors of `s` not occurring in `t` cancel exactly. For one fixed prime
put `x=b−j≥0`. Then

```text
F(x) = ℓ^j · psiC(ℓ^x)/psiC(ℓ^(x+j))
     = ℓ^j · (ℓ^(2x+1)+1)/(ℓ^(2x+2j+1)+1).
```

The scoping document guessed that the maximum occurs at `x=0`, equivalently
`b=j`. That guess is correct. Indeed

```text
F(x+1)/F(x)
  = ((ℓ^(2x+3)+1)(ℓ^(2x+2j+1)+1)) /
    ((ℓ^(2x+1)+1)(ℓ^(2x+2j+3)+1)),
```

and the numerator-minus-denominator after cross-multiplication is

```text
(ℓ^2−1)·ℓ^(2x+1)·(1−ℓ^(2j)) < 0
```

for every prime `ℓ` and every `j≥1`. Hence `F` is strictly decreasing in `x`,
and the adversarial exponent choice is exactly `b=j`. Therefore the exact drop
of a factorisation shape is

```text
D(t) = ∏_{ℓ^j||t} ℓ^j/psiC(ℓ^j)
     = ∏_{ℓ^j||t} ℓ^j(ℓ+1)/(ℓ^(2j+1)+1).
```

This validates the exponent alignment used in the original scan, but it does
**not** validate evaluating it only at the smallest valid composite: the
smallest valid integer need not have the largest drop shape.

### 12.2 Why the optimisation over valid composite `t` is finite

There are infinitely many valid factorisation shapes a priori. The congruence
makes a finite representative set sufficient. Put `o=ord_r(ℓ)`. Since
`1<ℓ<r`, one has `o≥2`, and `ℓ^o≡1 mod r`. If an exponent `e` of `ℓ` in `t`
exceeds `o`, remove `o` copies of `ℓ`. The congruence class of `t` modulo `r`
is unchanged. The weight strictly increases, because

```text
g(ℓ,j) := ℓ^j(ℓ+1)/(ℓ^(2j+1)+1)
```

is strictly decreasing in `j`:

```text
g(ℓ,j+1)/g(ℓ,j)
  = ℓ(ℓ^(2j+1)+1)/(ℓ^(2j+3)+1) < 1.
```

If the removal leaves a valid composite, the original shape was not optimal.
If it leaves only a prime or the empty factorisation, the only genuinely
exceptional case is a pure power `ℓ^(o+1)` (or a product whose remaining
shape is a single prime); in those cases `ℓ^o` itself is already a valid
composite congruent to `1` and has strictly larger drop than the original
shape, since `o≥2` and every additional prime factor multiplies the drop by a
number `<1`. Consequently an optimal representative can always be chosen with

```text
0 ≤ exponent of ℓ ≤ ord_r(ℓ)
```

for every available prime `ℓ`. This is a finite box. The exact computation
uses dynamic programming over the residues modulo `r`, layered by the finitely
many primes in `[q,r)`, with total prime multiplicity capped only at the
compositeness threshold `2`. Each state stores an exact unreduced integer
numerator/denominator pair and comparisons are exact integer
cross-multiplications. The output witness is independently checked for
factorisation, congruence, compositeness, factor range, and exact drop value.

### 12.3 Exact drop results over the original `(q,r)` range

Range: primes `5≤q≤100`, `q<r≤300`, all 1104 pairs. Runtime on the working
machine: about 76 seconds using 10 worker processes. The dynamic program found
an exact optimum for every pair. In the original increasing-integer scan, a
first valid composite was found for 1022 pairs; the exact optimum equals that
first valid composite at 1019 of those 1022 pairs. The three exceptions are:

| `(q,r)` | first valid in integer order | exact best drop shape |
|---|---:|---|
| `(5,277)` | `2771` | `3325 = 5²·7·19` |
| `(7,293)` | `8791` | `10549 = 7·11·137` |
| `(97,199)` | `2464417` | `2482327 = 97·157·163` |

Thus evaluating the drop only at the first valid composite, as the original
scoping experiment did, is not exactly the worst-case drop in general, although
it agrees at all but three of the pairs where the first was found.

Let `E=(q+1)^2/q^4` be the proof's uniform bound. Distribution of the exact
ratio `Dmax/E`:

| threshold on `Dmax/E` | number of the 1104 pairs |
|---|---:|
| `≥ 9/10` | 5 |
| `≥ 1/2` | 134 |
| `≥ 1/10` | 643 |
| `≥ 1/100` | 902 |

The largest ratios — the pairs where arithmetic alone gives the least
improvement over the proof's uniform bound — include:

| `(q,r)` | exact best shape | `Dmax/E` |
|---|---|---:|
| `(59,257)` | `3599=59·61` | `0.96667562` |
| `(79,149)` | `6557=79·83` | `0.95123026` |
| `(67,163)` | `4891=67·73` | `0.91669346` |
| `(43,101)` | `2021=43·47` | `0.91310372` |
| `(61,227)` | `4087=61·67` | `0.90912569` |
| `(17,23)` | `323=17·19` | `0.88919381` |
| `(47,83)` | `2491=47·53` | `0.88468650` |

At `(59,257)` the exact maximum ratio is
`43610382239/45113770800`. This is the important worst-case phenomenon: when
the squarefree product of the two smallest available primes happens to be
congruent to `1 mod r`, the proof's squarefree-composite bound is nearly
sharp as pure arithmetic. A uniform improvement of L2 by a large constant
factor therefore cannot come from the congruence arithmetic alone. At the
opposite extreme the ratios are astronomically small at highly rigid pairs
(e.g. `(83,89)`, where the best shape is `83^88` and the ratio is about
`8.9966922×10^(-166)`), but those extremes are pair-specific, not uniform.

Sample exact values, including the original scoping examples:

| `(q,r)` | exact best shape | exact `Dmax` | `Dmax/E` |
|---|---|---:|---:|
| `(5,17)` | `35=5·7` | `5/129` | `0.67291128` |
| `(5,29)` | `175=5²·7` | `175/22403` | `0.13561552` |
| `(5,31)` | `125=5³` | `125/13021` | `0.16666453` |
| `(7,13)` | `5929=7²·11²` | `539/2563411` | `0.00788829` |
| `(5,7)` | `15625=5^6` | `15625/203450521` | `0.00133333` |
| `(7,19)` | `77=7·11` | `77/4773` | `0.60521750` |
| `(5,47)` | `95=5·19` | `95/7203` | `0.22897481` |
| `(5,277)` | `3325=5²·7·19` | `475/1097747` | `0.00751223` |
| `(11,13)` | `11^12` | `3138428376721/9028921619490310170152521` | `3.5341468×10^(-11)` |

The rows for `(5,17)`, `(5,29)`, `(7,13)`, `(5,7)`, `(7,19)`, and `(5,47)`
reproduce the original six sample ratios after exact optimisation; `(5,277)`
shows that the first valid integer (`2771`) is not the exact optimum. The
exact computation therefore sharpens, but does not reverse, the original
qualitative picture.

### 12.4 The abelian action constraint, with the orbit terminology corrected

The scoping phrase “the orbit structure of the Sylows is the orbit structure
of this action” is too compressed and is false if read literally as a statement
about element orbits. Since `r` is prime, an action of `C_r` on the elements
of `M` has orbit lengths only `1` and `r`; a composite index such as `35` is
never such an orbit length. The Lemma-relevant quantity is instead the
centraliser index

```text
ind(M,φ) = [M : C_M(φ)],
```

which is the length of the corresponding orbit under conjugation by `M` on
Sylow objects. The computation below concerns that quantity. This correction
of terminology is important: the representation constraint does not act by
forbidding composite literal orbit lengths — those are trivially impossible —
but by restricting which prime powers can occur in `ind(M,φ)`.

Let `M` be abelian, written additively, and let `φ` have prime order `r` with
`r ∤ |M|`. Because `r` is invertible modulo the exponent of `M`, averaging
gives the coprime-action decomposition

```text
M = C_M(φ) ⊕ (φ−1)M.
```

Consequently

```text
ind(M,φ) = |(φ−1)M|.
```

The standard coprime-automorphism input used below was opened at
<https://groupprops.subwiki.org/wiki/Burnside%27s_theorem_on_coprime_automorphisms_and_Frattini_subgroup>:
if a finite `ℓ`-group `P` has an automorphism of order coprime to `ℓ` inducing
the identity on `P/Φ(P)`, then the automorphism is the identity. The opened
page also records the standard textbook attribution to Gorenstein, *Finite
Groups*, Chapter 5, Theorem 1.4. In this scoping document this is treated as
standard literature, not as machine-checked input.

Now let `N` be the moved part `(φ−1)M`, and let `N_ℓ` be its `ℓ`-primary
component. The restriction of `φ` to a nontrivial `N_ℓ` still has order `r`.
By the coprime-automorphism theorem just displayed, reduction modulo the
Frattini subgroup preserves that order; the Burnside basis theorem identifies
the quotient with `(F_ℓ)^d`, where `d` is the rank of `N_ℓ`. Hence there is an
element of order `r` in `GL(d,ℓ)`, so `d≥ord_r(ℓ)` by the order formula for
`GL(d,ℓ)`. In particular, if `|N_ℓ|=ℓ^j`, then

```text
j ≥ rank(N_ℓ) ≥ ord_r(ℓ).        (necessary condition)
```

This is the exact elementary abelian-group form of the action constraint.
It applies to `M` abelian. It does not yet apply to arbitrary nonabelian
mixed-order `M`; what that restriction costs is discussed below.

The same argument applies to an automorphism of order `r^b`, not merely to
prime order `r`. The coprime averaging decomposition is valid for any
`r`-power order coprime to `|M|`; the induced automorphism on the moved part
still has exact order `r^b` (otherwise a proper power would act trivially on
both summands of the decomposition); and coprime reduction modulo the Frattini
subgroup preserves that order. Consequently a nonzero moved exponent `j` at
`ℓ` satisfies the stronger bound

```text
j ≥ ord_(r^b)(ℓ) ≥ ord_r(ℓ).
```

Thus the prime-order computation below is the most permissive abelian case:
increasing the exponent of the acting Sylow automorphism cannot evade the
obstruction.

Conversely, if `j` is a multiple of `ord_r(ℓ)`, an elementary abelian moved
part of dimension `j` does exist: take a direct sum of copies of the
irreducible dimension-`ord_r(ℓ)` representation coming from multiplication on
`F_{ℓ^o}`. It has no nonzero fixed vector, so its index contribution is
exactly `ℓ^j`. Thus:

| exponent pattern in a target index | abelian-action status |
|---|---|
| some `j < ord_r(ℓ)` | impossible, elementary theorem |
| every positive `j` divisible by `ord_r(ℓ)` | realisable by elementary abelian moved parts |
| all `j ≥ ord_r(ℓ)` but some not divisible by it | not settled by the elementary computation; higher-exponent lifting is outside the elementary scope |

Because the exact drop dynamic program caps exponents at `ord_r(ℓ)`, a
best-drop shape passing the necessary condition in fact has every positive
exponent exactly equal to the corresponding order, so the first and second
rows coincide for those shapes.

The exact computation over the same 1104 pairs gives:

```text
best-drop index passes the necessary exponent lower bound: 47 of 1104
best-drop index has every exponent a multiple of the corresponding order: 47 of 1104
```

Representative rows:

| `(q,r)` | orders `ord_r(ℓ)` | exact best index shape | cheapest abelian moved order | abelian-compatible? |
|---|---|---|---:|---|
| `(5,17)` | `5:16, 7:16, 11:16, 13:4` | `5¹·7¹` | `13⁴=28561` at `ℓ=13` | no |
| `(5,19)` | `5:9, 7:3, 11:3, 13:18, 17:9` | `7¹·11¹` | `7³=343` | no |
| `(5,31)` | `5:3, 7:15, 11:30, 13:30, 17:30, 19:15, 23:10, 29:10` | `5³` | `5³=125` | yes |
| `(5,47)` | `5:46, 7:23, 11:46, 13:46, 17:23, 19:46, ...` | `5¹·19¹` | `7^23 = 27368747340080916343` | no |
| `(7,19)` | `7:3, 11:3, 13:18, 17:9` | `7¹·11¹` | `7³=343` | no |
| `(11,13)` | `11:12` | `11^12` | `11^12 = 3138428376721` | yes |

The smallest values of the exact minimum order

```text
min_{q≤ℓ<r} ℓ^(ord_r(ℓ))
```

in the scan are:

| `(q,r)` | minimum | witness `(ℓ,ord_r(ℓ))` |
|---|---:|---|
| `(5,31)` | `125` | `(5,3)` |
| `(5,19)` | `343` | `(7,3)` |
| `(7,19)` | `343` | `(7,3)` |
| `(5,13)` | `625` | `(5,4)` |
| `(11,19)` | `1331` | `(11,3)` |
| `(5,61)` | `2197` | `(13,3)` |
| `(7,61)` | `2197` | `(13,3)` |
| `(11,61)` | `2197` | `(13,3)` |
| `(13,61)` | `2197` | `(13,3)` |

Two cautions are essential. First, this computation is for an automorphism of
**prime order `r`** acting on an **abelian** complement. Lemma 6′ permits
`P≅C_(r^a)`, element-dependent automorphism orders, and nonabelian `M`.
Second, even within abelian `M`, the intermediate exponent cases not divisible
by `ord_r(ℓ)` require lifting order-`r` actions to higher-exponent modules;
that is not treated here. Therefore the `47/1104` figure is evidence of a
strong generic obstruction in the prime-order abelian model, not a proof of a
strengthened Lemma 6′.

### 12.5 Extended exact vacuity scan and SmallGroups cross-tabulation

The lower-order reasoning requested in the brief is correct. In the Lemma-6′
shape, `n_r` divides `s=|M|`; since `q²` divides `|G|` and the `r`-part does
not contribute the prime `q`, also `q²` divides `s`. Hence

```text
lcm(n_r,q²) | s
```

and, because the Sylow `r`-part has order at least `r`,

```text
|G| = s·r^a ≥ r·lcm(n_r,q²).
```

This is only a lower bound: it does not assert that a group of that order
exists, and action constraints can force the true minimum to be much larger.

The exact vacuity computation was extended to all primes

```text
5 ≤ q < r ≤ 1000     (13695 pairs)
```

and scans only `t=kr+1<qr` (equivalently even `k<q`) when deciding the
τ-regime. Runtime was about 3.3 seconds. Results:

| range | non-vacuous | vacuous |
|---|---:|---:|
| original `5≤q≤100`, `q<r≤300` | 532 of 1104 | 572 of 1104 |
| extended `5≤q<r≤1000` | 7330 of 13695 | 6365 of 13695 |

The correction to the original scoping count is exact, not a new scan
disagreement: the old script printed 490 because it skipped pairs with no hit
in its wider search window. But any valid `t<qr` has `k<q≤97`, far below that
window, so every one of the 82 no-hit pairs is vacuous as well. Hence
`490+82=572` is the correct original-range total.

The GAP SmallGrp documentation was opened at its Chapter 1 overview. It
states coverage of all groups of order at most 2000 except 1024, cubefree
orders at most 50000, prime powers `p^n` for `n≤6` together with `p^7` for
`p∈{3,5,7,11}`, orders `q^n p` with `q^n` dividing `2^8`, `3^6`, `5^5`, or
`7^4` and `p≠q`, squarefree orders, and orders factorising into at most three
primes. GAP itself is not
installed on this machine, so the cross-tabulation below is only a conservative
order-coverage computation from that opened documentation, not a call to
`SmallGroupsAvailable`.

Cross-tabulation of the forced lower bound `r·lcm(n_r,q²)` over the extended
non-vacuous pairs:

| coverage of the lower bound | count |
|---|---:|
| in the conservatively coded SmallGroups coverage | 7 of 7330 |
| at most 2000 (except 1024) | 0 |
| cubefree at most 50000 | 6 |
| `q^n p` family | 1 |
| not in the conservatively coded coverage | 7323 |

The seven small lower bounds are:

| `(q,r)` | smallest valid `n_r` | forced lower bound | coverage reason |
|---|---:|---:|---|
| `(5,17)` | `35` | `2975` | cubefree ≤50000 |
| `(5,31)` | `125` | `3875` | `q^n p` family |
| `(7,19)` | `77` | `10241` | cubefree ≤50000 |
| `(5,47)` | `95` | `22325` | cubefree ≤50000 |
| `(5,19)` | `77` | `36575` | cubefree ≤50000 |
| `(5,137)` | `275` | `37675` | cubefree ≤50000 |
| `(7,59)` | `119` | `49147` | cubefree ≤50000 |

Thus the SmallGroups library is not simply unavailable at every interesting
order — in particular 2975 and 3875 are documented-covered orders — but almost
all non-vacuous arithmetic lower bounds already lie outside the conservative
coverage computation, and no example has forced order at most 2000. Since GAP
is absent locally, Workstream 3 remains hand construction either way.

## 13. Workstream 3: the first exact extremal examples

**Added 2026-12-27 for gt-brief-13.** This is ordinary mathematics plus exact
independent computation in `scripts/gt_lemma6_extremal_examples.py` and the
all-indices scan embedded in `scripts/gt_lemma6_sharpness_exact.py`. It is not
machine-checked. GAP was
checked directly and is not installed on the working machine (`gap` is not on
`PATH`), so catalogue use was unavailable even where the documented
SmallGroups coverage includes an order.

### 13.1 Why the first `(5,17)` target resists

The pair `(5,17)` was tried first because it has the smallest forced-order
lower bound. In the τ-regime `n_r<qr=85`, the congruence is `n_r=17k+1` with
even `k<5`; the only possible values are `35` for `k=2` and `69` for `k=4`.
But `69=3·23` uses a prime below `q`, so the only arithmetically valid index
is

```text
n_17 = 35 = 5·7.
```

Since `n_17` divides `s=|M|` and `5²` divides `s`,

```text
lcm(35,25)=175 | s,
```

so the smallest possible kernel order is `175` and the smallest possible group
order is `17·175=2975`.

That smallest order is impossible, for an elementary reason. Every group of
order `175=5²·7` is abelian:

```text
n_7 | 25 and n_7 ≡ 1 mod 7  ⇒  n_7=1
  because 1,5,25 ≡ 1,5,4 mod 7;

n_5 | 7 and n_5 ≡ 1 mod 5   ⇒  n_5=1
  because 1,7 ≡ 1,2 mod 5.
```

Thus both Sylow subgroups are normal, the group is a direct product of its
Sylow subgroups, and a group of order `25` is abelian. The two possibilities
and their automorphism-group orders are:

| `M` | `|Aut M|` | divisible by `17`? |
|---|---:|---|
| `C25 × C7` | `20·6=120` | no |
| `(C5×C5) × C7` | `|GL(2,5)|·6 = 480·6 = 2880` | no |

Hence no group of order `175` admits any automorphism of order `17`, let alone
one with centraliser index `35`. The exact computation in
`gt_lemma6_extremal_examples.py` independently prints the same two
automorphism-order checks.

The obstruction is stronger in the abelian model than a small-order accident.
At `(5,17)`, the desired index exponents are `j=1` at primes `5` and `7`,
while

```text
ord_17(5)=ord_17(7)=ord_17(11)=16,   ord_17(13)=4.
```

Thus `1<ord_17(ℓ)` for every available prime. By the abelian moved-part
theorem of §12.4, no abelian kernel — at any order — can have centraliser
index `35` under a nontrivial `17`-power action. Higher-power actions do not
help: if the induced automorphism has order `17^b`, the relevant modular order
`ord_(17^b)(ℓ)` is at least `ord_17(ℓ)`.

What remains open is the nonabelian escape. The coprime decomposition and the
rank-to-index argument used above are abelian facts. For nonabelian mixed-order
`M`, the same centraliser-index exponent bound is not established here, and
GAP is unavailable for a catalogue search. Therefore `(5,17)` is obstructed
precisely as follows:

1. order `2975` is impossible elementarily;
2. abelian `M` is impossible at every order;
3. only a larger nonabelian kernel could possibly work, and that case was not
   constructively settled in this brief.

This satisfies the brief's failure condition for `(5,17)`: the small-order
obstruction is exact, and the remaining obstruction is explicitly identified.

### 13.2 An exact group at `(5,31)`, attaining the smallest forced order

The exact action-compatibility scan over **all** arithmetically valid
τ-regime indices, not merely their smallest representatives, gives a striking
uniqueness result in the original range:

```text
pairs: 1104
arithmetically non-vacuous pairs: 532
valid tau-regime indices total: 658
indices passing the abelian necessary exponent bound: 1
indices with all exponents multiples of the orders: 1
pairs with any compatible index: 1
compatible pair: (q,r)=(5,31), n=125=5^3, ord_31(5)=3
```

This does not rule out nonabelian kernels, but in the abelian prime-order
model it makes `(5,31)` the unique first example to try. It succeeds exactly.

Let `M=(C5)^3`, identified with the additive group of `F_5^3`, and let

```text
B = [ [0,0,1],
      [1,0,4],
      [0,1,0] ].
```

This is the companion matrix of `x³+x+4` in the basis `1,x,x²`. Exact matrix
arithmetic gives

```text
B^31 = I       and       B^k ≠ I  for 1≤k<31.
```

Since `31` is prime, `B` has exact order `31`. The computation also verifies
that every `B^i` with `1≤i≤30` has only the zero fixed vector. Define

```text
G = M ⋊ C31
```

with the generator `x` of `C31` acting as `B`. Then

```text
|G| = 125·31 = 3875.
```

This is exactly the forced lower bound `31·lcm(125,25)=31·125`, so the example
attains the smallest order compatible with the congruence and the `q²` divisor
condition. The construction is genuinely in the Lemma-6′ shape:

- `M` is normal, abelian, and of `31'`-order;
- `5` is the smallest prime divisor of `|G|`, and `5²` divides `|G|`;
- the action is nontrivial, so `G` is non-nilpotent;
- `C31` is non-normal, and direct enumeration gives exactly `125` distinct
  cyclic order-`31` subgroups;
- since the action on `M` is fixed-point-free, the complement is
  self-normalising, so the Burnside centraliser hypothesis
  `N_G(P)≤C_G(P)` holds.

The exact element-order computation is especially simple. The kernel
contributes one identity and `124` elements of order `5`. For `(m,x^i)` with
`i≠0`, the `31`st power has additive vector part

```text
(I+B+...+B^30)m = 0,
```

because `(B-I)(I+B+...+B^30)=B^31-I=0` and `B-I` is invertible. Hence every
element outside the kernel has order exactly `31`. Therefore

```text
ψ(G) = 1 + 124·5 + 125·30·31
     = 621 + 116250
     = 116871.
```

The cyclic comparison is

```text
psiC(3875) = psiC(5^3)·psiC(31)
           = ((5^7+1)/6)·((31^3+1)/32)
           = 13021·931
           = 12122551.
```

Thus the exact extremal value is

```text
ψ′(G) = ψ(G)/ψ(C_|G|)
       = 116871/12122551
       ≈ 0.009640792602151147.
```

The script independently cross-checks this in two ways:

1. direct enumeration of all `3875` affine group elements gives the order
   histogram `{1:1, 5:124, 31:3750}` and sum `116871`;
2. collecting the distinct cyclic subgroups generated by the `3750` outside
   elements gives exactly `125` subgroups of order `31`;
3. direct conjugation gives normaliser size `31` for the displayed complement,
   so the complement is exactly self-normalising.

No primality test is involved here beyond the already-displayed primes; every
count is exact integer arithmetic.

### 13.3 Comparison with τ and with the realisable arithmetic bounds

At `q=5`,

```text
τ(5)  = 2263/26875  ≈ 0.0842046511627907,
τ1(5) = 2137/26875  ≈ 0.07951627906976744.
```

The example comparisons are exact:

| comparison | exact value | decimal |
|---|---:|---:|
| `ψ′(G)/τ(5)` | `3140908125/27433332913` | `0.11449239999240482` |
| `ψ′(G)/τ1(5)` | `3140908125/25905891487` | `0.12124300476500333` |

Thus this first realisable group is far below the uniform ceilings. That fact
alone does **not** mean the arithmetic improvements are irrelevant, because
the correct comparison is the pair-specific arithmetic ceiling rather than
the uniform τ.

At `(5,31)`, the exact drop optimisation of §12.3 has

```text
Dmax = 125/psiC(125) = 125/13021 ≈ 0.009599877121572844,
```

while the uniform proof bound is `E=36/625=0.0576`; exactly,

```text
Dmax/E = 78125/468756 ≈ 0.16666453336063966.
```

For this example `a=1`, the centre contains no nonidentity `31`-elements,
there is no lower-order term, and

```text
R = W/X = 1/931.
```

Substituting the exact realisable drop for the uniform `E` in the WS1
main-term comparison gives the pair-specific arithmetic comparison

```text
R + (1−R)Dmax
  = 1/931 + (930/931)(125/13021)
  = 129271/12122551
  ≈ 0.010663679616608749.
```

The actual value is

```text
ψ′(G) / (R+(1−R)Dmax)
  = 116871/129271
  ≈ 0.9040774806414432.
```

This is close to the pair-specific arithmetic comparison. The decomposition
explains precisely why it is not equality:

| term | worst arithmetic coefficient | exact group contribution |
|---|---:|---:|
| central `31`-term | `R = 13021/12122551` | `R·(ψ(M)/psiC(125)) = 621/12122551` |
| full-order `31`-term | `(1−R)Dmax = 116250/12122551` | `116250/12122551` |
| lower-order term | `0` when `a=1` | `0` |

In particular, the full-order generator contribution **exactly attains** the
realisable arithmetic drop `Dmax`: the centraliser is trivial, so no further
centraliser-discounting occurs. The only remaining slack in this example is
the central-term factor `ψ(M)/psiC(125)=621/13021`, reflecting that `M` is
elementary abelian rather than cyclic.

This is therefore a mixed calibration point, not evidence for a uniform
answer:

- against τ and τ1 the example is far below the ceiling;
- against the exact pair-specific arithmetic comparison it is already within
  a factor about `0.904`;
- nothing follows for nonabelian kernels, larger `a`, nontrivial central
  `r`-parts, or other `(q,r)` pairs from this one example.

The uniqueness scan also warns against overgeneralising the abelian picture:
`(5,31), n=125` is the only τ-regime index in the original range passing the
abelian exponent obstruction. That is strong evidence that the arithmetic and
action constraints interact severely, but it is not yet a theorem about the
full nonabelian Lemma-6′ class.

## 14. Workstream 4: decision matrix, costs, and recommendation

**Added 2026-12-27 for gt-brief-13.** This section updates the provisional
answers of §5. It does not edit the earlier questions; the corrections of §§10
and 12 are part of the basis for these answers.

### 14.1 Updated answers to Q1–Q5

**Q1 — simultaneous worst cases.** The answer has two layers. The worst-case
parameter regimes are **not** jointly consistent: the central worst case
`e=a−1` eliminates all noncentral lower-order `r`-power elements, and when
`e≤a−2` the central slack absorbs the machine-bounded low-order term. Together
with exact generator counting this gives the ordinary-mathematics candidate
improvement from `τ` to `τ₁` displayed in §11.6. On the other hand, once that
low-order inconsistency has been removed, the remaining full-order main-term
chain is rigid and jointly consistent. The `(5,31)` example makes much of that
chain exact: `a=1` eliminates the generator-order/low-order distinction;
distinct prime-order Sylow subgroups intersect trivially; the centraliser in
`M` is trivial; and the exact index `125=5³` attains the realisable drop for
its pair. Thus the rigidity diagnosis is confirmed for the main term, while
the original Q1 has a positive inconsistency result at the low-order term.
Neither is evidence of a defect in the existing machine-checked proof.

**Q2 — dominant structural loss.** There is no single uniformly dominant loss.
The losses are regime-dependent:

| loss/regime | assessment after exact computation |
|---|---|
| uniform substitution `r=q+2` in the `r`-power terms | large whenever the actual `r` is much larger than `q`; at the example, `1/43` versus `1/931` |
| L2 generator weighting | exactly computable; sometimes nearly sharp (`Dmax/E≈0.9667`), sometimes astronomically small |
| noncyclicity of `M` and the central term | small in the `(5,31)` example, but structurally important because actions often force noncyclic kernels |
| lower-order `r`-elements and central `r`-elements | invisible at `a=1`; potentially the most important genuinely group-theoretic loss for larger exponents |
| L4 intersections | zero for prime-order Sylows, but real for `a>1` |
| L7 generator-order enlargement | exact overcount `nW`; the within-Sylow inflation ratio is small, but the interaction with the low-order budget is significant |
| Cauchy centraliser discounting | exact in the example because the centraliser is trivial; generally unresolved |

Therefore the earlier description of non-main-term losses as merely
“peripheral” is too strong. The full-order sum is indeed the main exposed
comparison, but the uniform treatment of the centre and lower-order
`r`-elements is also structural, not cosmetic.

**Q3 — exact arithmetic.** The exponent-alignment guess is correct, the
optimisation over factorisation shapes has been made finite and exact, and the
first-valid-composite scan is usually but not always optimal. Most importantly,
the exact worst-case ratio `Dmax/E` can be as large as
`43610382239/45113770800≈0.96667562` at `(59,257)`. Consequently congruence
arithmetic alone cannot yield a large uniform constant-factor improvement of
L2. The distribution is nevertheless highly nonuniform: only 134 of the 1104
scanned pairs have ratio at least `1/2`, while 461 have ratio below `1/10`.

**Q4 — action constraints.** The abelian obstruction is much stronger than
the original spot check suggested. Scanning **all** 658 arithmetically valid
τ-regime indices in the original `(q,r)` range, only one passes the necessary
abelian exponent bound: `(q,r,n)=(5,31,125)`. Higher-power actions do not
weaken the obstruction, because `ord_(r^b)(ℓ)≥ord_r(ℓ)`. This is strong
evidence that Lemma-6′ examples with abelian kernels are exceptional. It is
not yet evidence about the full class, because the centraliser-index argument
has not been extended to nonabelian mixed-order kernels.

**Q5 — examples.** `(5,17)` is impossible at its smallest forced order `2975`
and impossible for every abelian kernel; its unresolved case is larger
nonabelian kernels. `(5,31)` is realised exactly at the smallest forced order
`3875` by `(C5)^3⋊C31`. Its exact value is

```text
ψ′ = 116871/12122551 ≈ 0.009640792602151147,
```

which is about `11.45%` of `τ(5)` but about `90.41%` of the pair-specific
arithmetic comparison `R+(1−R)Dmax`. This is the most important calibration:
the group is far below the uniform ceiling precisely because the uniform
ceiling ignores `r`, centrality, lower-order absence, and exact congruences;
it is not far below the arithmetic comparison once those are restored.

### 14.2 Does the scoping document's core claim survive?

Yes in its central rigidity diagnosis, but only after three qualifications:

1. **Central/main-term rigidity: survives after the low-term correction.**
   Exact generator counting and the centre/low-order dichotomy give a genuine
   candidate improvement to `τ₁`; after that correction, the full-order
   comparison is structurally the right place to look, and the exact example
   shows that several of its constituent inequalities can be simultaneously
   tight.
2. **Arithmetic improvement is real but nonuniform: survives quantitatively.**
   It is often large, but not uniformly large; worst-case pairs are nearly
   sharp against the proof's uniform bound.
3. **Action constraints generically exclude small indices: survives only as
   an abelian-model theorem so far.** The computational evidence is strong,
   but the nonabelian centraliser-index extension is exactly the missing
   mathematical theorem.

The original suggestion that improvements are otherwise mostly peripheral does
**not** survive unchanged. The centre/lower-order `r`-power analysis is a
major structural issue for `a>1`, and the uniform replacement of the actual
`r` by `q+2` is a large uniformisation loss in examples such as `(5,31)`.

### 14.3 Scenario matrix and consequences for the arithmetic input

The labels below are the four scenarios named in the brief. An earlier draft
of this section used “A” for arithmetic-only sharpening; that was the wrong
labelling and has been corrected. Costs are rough line estimates. “Calibrated”
applies the gt-brief-07 practice of allowing about 38% over the top of the
base range; they are not commitments.

| scenario | status after WS1–WS3 | exact consequence for Theorem 8's arithmetic input | rough cost | verdict |
|---|---|---|---|---|
| **A. Q1 inconsistency confirmed** | **Partially realized exactly.** The central and low-order worst cases are inconsistent, yielding the ordinary-mathematics candidate ceiling `τ₁`; the remaining full-order main term is rigid. | Replaces the hypothesis `c(q)>τ(q)` by the weaker `c(q)>τ₁(q)`. If witness arithmetic is also updated, the sufficient size condition `2p≤q²` can relax to `8p≤4q²+q` for `q≥13` (certificate below). This is only a linear relaxation in `q`; the asymptotic analytic input is essentially unchanged. | core proof base `500–900` lines, calibrated planning envelope about `700–1250`; frontier/witness wiring another base `150–300`, envelope `200–420` | **the only proof-ready sharpening**; optional, because its payoff is marginal |
| **B. Action constraint generically excludes small indices** | Strong abelian evidence (`1` compatible τ-regime index out of `658`), but the nonabelian centraliser-index theorem is unresolved. | No exact improved bound is yet available. To matter uniformly, the theorem must force either much larger `n_r` or enough prime-power structure in `n_r` to reduce the weighted divisor drop beyond pair-specific cases, **and** the separate central `1/r²` term must also be controlled; action constraints on `n_r` alone do not remove the leading `1/q²` central term. If a combined argument lowered the leading term to `O(q^-3)`, the witness scale would relax from about `q²/2` to about `q³/2`; that is currently aspirational, not evidence. | ordinary research scoping medium/high; formalisation plausibly base `1500–3000`, envelope `2100–4200`, potentially much higher if coprime-action infrastructure is absent | **highest potential payoff, not ready for a proof brief** |
| **C. Examples close to realisable arithmetic bounds** | Partially supported by one exact data point: `(C5)^3⋊C31` reaches about `90.41%` of its pair-specific arithmetic comparison, while remaining far below uniform τ. | If generalized, Lemma 6′ is nearer sharp than hoped and the arithmetic input is the true boundary; no relaxation of the witness condition follows. | `100–400` script lines plus uncertain mathematical search; no Lean cost | **continue narrowly as a diagnostic**, especially for nonabelian `(5,17)` and `a>1` |
| **D. Mixed or inconclusive** | **This is the actual outcome.** Scenario A is partially realized, Scenario B is unresolved, and Scenario C has one supporting but non-general data point. | The only exact relaxation currently available is the marginal Scenario-A relaxation above. | bounded scoping round; no immediate Lean cost | **recommended next step** |

### 14.4 The exact Scenario-A arithmetic consequence

The candidate ceiling from §11.6 is

```text
τ₁(q) = (2q^4+5q^3+9q^2+7q+2)/(q^4(q^2+3q+3)),
```

with

```text
τ(q)−τ₁(q) = (q+1)^2(q+2)/(2q^4(q^2+3q+3)).
```

Thus the improvement is of order `1/(2q^3)` and the ratio `τ₁(q)/τ(q)` tends
to `1`; it is not a uniform constant-factor improvement. Nevertheless the
hypothesis of the sharp theorem would weaken exactly from

```text
c(q) > τ(q)       to       c(q) > τ₁(q).
```

For the second-family witness route, the only size-sensitive comparison is
`1/p > ceiling`. Asymptotically,

```text
1/τ₁(q) = q²/2 + q/4 − 11/8 + 9/(16q) + O(q^-2),
```

so the inverse ceiling moves only by a linear amount. A clean exact certified
relaxation is available already at coefficient `1/8`:

```text
1/(q²/2+q/8) − τ₁(q)
  = (2q^4 − 17q^3 − 37q^2 − 15q − 2) /
      (q^4(4q+1)(q^2+3q+3)),
```

and after `q=s+13` the numerator is

```text
2s^4 + 87s^3 + 1328s^2 + 7980s + 13323,
```

with all coefficients positive. Hence for `q≥13`,

```text
8p ≤ 4q² + q  ⇒  1/p > τ₁(q).
```

This would replace the current clean sufficient condition `2p≤q²`. It is a
genuine but small relaxation: it does not change the `q²` scale, does not
materially weaken the large-prime-factor theorems used asymptotically, and
does not close the finite intermediate gap.

Conditional draft wording for the paper, if — and only if — the candidate is
machine-checked and the reviewer chooses to use it:

> Exact generator counting and the large-centre dichotomy improve the
> non-normal cyclic-Sylow ceiling from τ(q) to τ₁(q). Consequently the sharp
> theorem follows whenever c(q) &gt; τ₁(q), and the size condition in the
> second-family witness criterion can be relaxed from 2p ≤ q² to
> 8p ≤ 4q² + q for q ≥ 13. This is only a linear relaxation of the witness
> scale; it does not close the finite intermediate range.

That wording is not in the paper and must not be inserted on the present
ordinary-mathematics evidence alone.

### 14.5 Lean statement shape and audit cost for Scenario A

If Scenario A is formalised, it should be additive. A suitable core shape is:

```lean
def tau1 (q : ℕ) : ℚ := ...

theorem psiRatio_le_of_nonnormal_cyclic_sylow_lowAbsorbed ... :
    psiRatio G ≤ R + (1 - R) * E := ...

theorem psiRatio_le_tau1 ... :
    psiRatio G ≤ tau1 q := ...
```

with the same hypotheses as `psiRatio_le_tau`. If it is to feed the sharp
frontier, a further additive wrapper would mirror `generalQ_sharp_of_tau`:

```lean
theorem generalQ_sharp_of_tau1 ... (hc : IsConfigMax q c) (htau : tau1 q < c) ...
```

No frozen declaration needs to change. The likely decomposition is:

1. exact generator-order counting (`150–300` lines), using cyclicity of every
   Sylow and the fact that a generator-order element lies in exactly one Sylow;
2. the large-centre collapse and smaller-centre absorption (`150–300` lines);
3. assembly of the refined central/generator/low terms (`150–250` lines);
4. `tau1` algebra and endpoint wrapper (`100–150` lines);
5. optional frontier and witness arithmetic wiring (`150–300` lines).

This gives the cost table in Scenario A. Audit registration would follow the
gt-brief-12 additive pattern: extend the audit runner's hypothesis set without
editing frozen audit declarations, regenerate the obligation baseline
deliberately, extend the fingerprint file, and run the full integrity gate.
The named-input situation is unchanged unless the witness theorem itself is
rewired; `tau1` is a definition and proved ceiling, not a new analytic
hypothesis.


### 14.6 Recommendation

Evidence first:

1. Scenario A is no longer speculative. The ordinary proof of the `τ₁`
   improvement is short, exact, and closely tied to the existing formal proof.
   It is the only piece that could become a Lean proof brief without further
   mathematical invention.
2. Its payoff is genuinely marginal. The improvement is order `1/(2q^3)`, the
   ratio `τ₁/τ` tends to `1`, and the witness scale changes only linearly in
   `q`. It would not materially reduce the finite intermediate range or the
   analytic input.
3. Scenario B is the only currently visible route to a qualitatively larger
   improvement, but its key nonabelian theorem is unsettled. Committing
   thousands of Lean lines before settling that theorem would be premature.
4. The extremal evidence is mixed rather than negative: the `(5,31)` group is
   far below τ but close to its exact pair-specific arithmetic comparison.

**Recommendation: do not schedule a Lean proof brief as the immediate next
step.** The recommended next step is the bounded ordinary-mathematics B+C
scoping round already described:

- settle or refute the nonabelian centraliser-index exponent obstruction;
- use `(5,17), n=35` as the first counterexample target;
- examine one `a>1` example so the centre/lower-order regime is exercised.

If that round fails to produce a usable structural theorem, or if the track
decides that even marginal sharpening of the existing machine-checked ceiling
is valuable for its own sake, then Scenario A is a legitimate fallback proof
brief. Its core calibrated envelope is about `700–1250` lines, rising to
roughly `900–1700` lines if the frontier and witness comparisons are wired in
as well. It should not be sold as changing the arithmetic boundary of
Theorem 8 in any essential way.

Exact payoff statement: this brief has not changed any machine-checked
endpoint. It has produced a proof-ready ordinary-mathematics improvement from
`τ` to `τ₁`, exact arithmetic and action-constraint tables, one exact extremal
group, and a precise identification of the next mathematical bottleneck. It
does not justify editing the paper yet.

## 15. The nonabelian obstruction is a theorem, and the boundary is reshaped (2026-12-27)

**Added in the post-brief working session.** This section contains ordinary
rigorous mathematics with every step displayed, plus exact computation. **Nothing
here is machine-checked, and nothing here changes any claim of the paper yet.**
The one standard literature input is Burnside's coprime-Frattini theorem,
opened at the same source as in §12.4. Everything else is elementary and
proved here.

### 15.1 Theorem O: the centraliser-index obstruction, all cases

**Theorem O (integer form).** Let `M` be a finite group of order coprime to
the prime `r` — no solvability hypothesis is needed — and let `φ` be an
automorphism of `M` of `r`-power order. Write `C = C_M(φ)` and
`t = [M : C]`. If a prime `ℓ` divides `t`, then

```text
t ≥ ℓ^(ord_r(ℓ)).
```

More precisely, if the restriction of `φ` to a `φ`-invariant Sylow
`ℓ`-subgroup has exact order `r^{b'}`, then `t ≥ ℓ^(ord_(r^{b'})(ℓ))`.

*Proof, all steps displayed.*

**Step 1 — an invariant Sylow subgroup exists, by pure orbit counting.**
The number `n_ℓ` of Sylow `ℓ`-subgroups of `M` divides `|M|`, hence is
coprime to `r`. Conjugation by `φ` permutes them; orbit sizes are powers of
`r`; since the total count is coprime to `r`, some orbit is a singleton —
a `φ`-invariant Sylow `ℓ`-subgroup `M_ℓ`. No solvability, no
Schur–Zassenhaus, nothing beyond Sylow's theorems.

**Step 2 — the action on `M_ℓ` is nontrivial when `ℓ` divides the index.**
If `φ` centralised `M_ℓ` then `M_ℓ ≤ C`, the `ℓ`-parts of `|C|` and `|M|`
would agree, and `ℓ` would not divide `t` — contradiction. So the restriction
has exact order `r^{b'}` for some `b' ≥ 1`.

**Step 3 — the exact order survives reduction modulo the Frattini
subgroup.** Write `V = M_ℓ/Φ(M_ℓ) ≅ F_ℓ^d`. By Burnside's coprime theorem
(opened source as in §12.4), the kernel of `Aut(M_ℓ) → GL(V)` is an
`ℓ`-group; since `r^{b'}` is coprime to `ℓ`, the induced automorphism of
`V` has exact order `r^{b'}`.

**Step 4 — fixed points lift, by pure orbit counting.** A coset `xΦ` fixed
by `φ` is a `φ`-invariant set of size `|Φ|`, coprime to `r`; orbit sizes are
powers of `r`, so some element of the coset is fixed. Hence
`C_V(φ̄) = (C_{M_ℓ}(φ))·Φ/Φ` and
`[V : C_V] = [M_ℓ : C_{M_ℓ}(φ)·Φ] ≤ [M_ℓ : C_{M_ℓ}(φ)]`.

**Step 5 — representation theory of the cyclic action on `V`.** Maschke
(`gcd(r, ℓ) = 1`): `V = C_V ⊕ W` completely reducibly, every constituent of
`W` nontrivial. Irreducible representations of a cyclic `r^{b'}`-group over
`F_ℓ` are irreducible factors of cyclotomic polynomials `Φ_(r^i)(x)`; one on
which the generator acts with exact order `r^{b'}` has dimension exactly
`ord_(r^{b'})(ℓ)`. The generator's order on `V` is the maximum of its orders
on constituents, so at least one constituent has exact order `r^{b'}` and

```text
[V : C_V] = |W| ≥ ℓ^(ord_(r^{b'})(ℓ)).
```

**Step 6 — the product-formula inequality.** `M_ℓ·C` is a subset of `M` of
size `|M_ℓ||C|/|M_ℓ ∩ C|`, and `C_{M_ℓ}(φ) = M_ℓ ∩ C` exactly, so

```text
t = |M|/|C| ≥ |M_ℓ·C|/|C| = [M_ℓ : C_{M_ℓ}(φ)]
    ≥ [V : C_V] ≥ ℓ^(ord_(r^{b'})(ℓ)) ≥ ℓ^(ord_r(ℓ)).   ∎
```

**Not proved here:** the exponent form — the `ℓ`-part of `t` exactly equals
`[M_ℓ : C_{M_ℓ}(φ)]` and is `1` or at least `ℓ^(ord_r(ℓ))` — which is the
standard coprime Sylow *transitivity* theorem (invariant Sylows are conjugate
under the fixed subgroup). Step 1 proves existence elementarily; the
transitivity is a literature item, flagged, not assumed. For pure-power
indices the exponent form follows from the integer form anyway.

### 15.2 Theorem Q: the τ-regime forces `r > q²`

In the proof of Theorem 8, the non-normal cyclic-Sylow case arises only with
`n_r < qr` (forced, not assumed: the small-index cyclic subgroup exists by
(T1) in the counterexample setting and `n_r` divides its index — paper §5.3,
line-by-line in the machine-checked development). The index `n_r` is itself
the centraliser index of a generator-order element (step S6 of §11.2), so
Theorem O applies to it directly.

**Theorem Q.** In the Lemma-6′ τ-regime shape, every prime factor `ℓ` of
`n_r` satisfies `ord_r(ℓ) ≥ 3`, and consequently

```text
n_r ≥ q³     and     r > q².
```

*Proof.* Prime factors `ℓ` of `n_r` lie in `[q, r)` (they divide `s`, whose
primes are in `[q, r]`, and `r ∤ n_r` since `n_r ≡ 1 (mod r)`). `ord_r(ℓ) = 1`
is impossible since `1 < ℓ < r`. `ord_r(ℓ) = 2` is impossible: `r` would
divide `(ℓ−1)(ℓ+1)`; `r` prime exceeding `ℓ` divides neither factor — note
`ℓ + 1 ≠ r` because consecutive integers cannot both be odd primes. Hence
`ord_r(ℓ) ≥ 3`, and Theorem O gives `n_r ≥ ℓ³ ≥ q³`. Since `n_r < qr`,
`qr > q³`. ∎

Consistency with every known data point: `(5,17)` at `r = 17 < 25` is vacuous
(confirmed independently below); `(5,31)`, `(17,307)`, `(7,2801)` all have
`r > q²`, and `(5,31)` sits at the smallest possible kind of survivor.

Theorem Q transforms the central term. The machine-checked substitution
`R ≤ 1/(r²−r+1) ≤ 1/(q²+3q+3)` used only `r ≥ q+2`. With `r > q²`:

```text
R < 1/(q⁴ − q² + 1)  ~  q^(−4)     instead of     ~ q^(−2).
```

The central term is no longer dominant. The full-order term is everything —
and it is constrained too:

### 15.3 The realisable full-order drop is `O(q^(−3))`, exactly computed

The full-order term is bounded by the drop `D = ∏ g(ℓ, j)` with
`g(ℓ, j) = ℓ^j(ℓ+1)/(ℓ^(2j+1)+1)` (the adversarial alignment, proved optimal
in §12.1). Exact algebra:

```text
g(ℓ, j) < ℓ^j(ℓ+1)/ℓ^(2j+1) = (1 + 1/ℓ)·ℓ^(−j),
```

so writing `n` for the index,

```text
D < (∏ (1 + 1/ℓᵢ)) · (1/n)  ≤  (∏ (1 + 1/ℓᵢ)) / q³,
```

using `n ≥ q³` from Theorem Q. The drop is inverse-`n` up to a small
multiplicative correction: **the realisable full-order term is `O(q^(−3))`,
one full factor of `q` below the uniform proof bound `E ≈ q^(−2)`.** The
correction factor is small because the prime factors are at least `q` and
the worst-case shape count is limited by `n < qr`; making the uniform
constant exact is finite arithmetic, not new mathematics.

The exact scan confirms it. Over `q ≤ 200`, `r < 3000`, scanning **all**
valid indices passing the integer obstruction test (mixed shapes included —
the test does not exclude them a priori):

```text
total surviving indices in scan: 4
worst ratio D/E overall: 0.166665   at (5,31), n = 125 = 5³
```

| `q` | worst surviving shape | drop `D` | `D·q³` |
|---|---|---:|---:|
| 5 | `125 = 5³` at `r = 31` | `9.600e-03` | `1.2000` |
| 7 | `16807 = 7⁵` at `r = 2801` | `6.800e-05` | `0.0233` |
| 17 | `4913 = 17³` at `r = 307` | `2.155e-04` | `1.0588` |
| 41 | `68921 = 41³` at `r = 1723` | `1.486e-05` | `1.0244` |

The pre-obstruction worst case `D/E ≈ 0.97` at `(59,257)` does not survive —
it lived exactly in the arithmetic shapes the obstruction kills. The value
`D·q³ ≈ 1` reflects the exact tightness of the inverse-`n` coupling at
single-prime shapes (`D/(1/n) = (ℓ+1)/(ℓ + ℓ^(−2j))`, verified exactly), and
the `(5,31)` example shows the worst case is genuinely attained: the shape
`q³` at the smallest surviving `r` is realisable by an actual group.

### 15.4 The structure of survivors

Survivors require `n ≡ 1 (mod r)` composite, `n < qr`, factors in `[q, r)`,
and `n ≥ ℓ^(ord_r(ℓ))` per prime factor. All survivors found in every scan
are pure powers `n = ℓ^j`, mostly `q^j` with `r` a prime divisor of `q^j − 1`
in the narrow window `q^(j−1) < r < q^j`:

- `j = 3` is impossible unless `q²+q+1` has a large prime factor — it is
  prime itself at `q = 5` (`31`), `q = 17` (`307`), `q = 41` (`1723`);
- `(7,2801)` uses `j = 5` (`7⁵−1 = 2·3·2801`);
- structural scan to `j ≤ 30`: most small `q` have at least one pure-power
  survivor, but at large height — `q = 11` first survives at `j = 17`,
  `r ≈ 5×10^16`; `q = 47` has none with `j ≤ 30`.

**Whether every `q` has a survivor, or some `q` have none, is open** — it is
arithmetic of large prime divisors of `q^j − 1` in windows, now far more
rigid than the original witness problem. Mixed-shape survivors are not
excluded by the integer test in principle (the exponent-form refinement
bears on them) but none occur in any scan, and the inverse-`n` coupling of
§15.3 means they cannot produce large drops in any case.

### 15.5 The (5,17) case is closed — group-theoretically vacuous

At `(5,17)`: the only arithmetic index was `n = 35 = 5·7`, but Theorem O
forces `n ≥ 5^16` (since `5 ∣ 35`) — contradiction; or directly by Theorem Q:
`r = 17 < 25 = q²`. **No group in the Lemma-6′ τ-regime shape exists at
(5,17), for any kernel order, abelian or nonabelian.** The nonabelian escape
left open in §13.1 is closed by theorem, not computation.

### 15.6 What this means for the natural boundary — stated precisely

Assembling ordinary mathematics (nothing machine-checked):

1. central term: `R < 1/(q⁴−q²+1) ~ q^(−4)` (Theorem Q);
2. full-order term: realisable drop `O(q^(−3))` with the inverse-`n` coupling
   exact and the worst case attained at `q³`-shaped survivors (§15.3);
3. low-order term: absorbed as in the `τ₁` analysis of §11;

against the previous machine ceiling `τ(q) ≈ 2q^(−2)`. **The natural
boundary of Theorem 8 is `Θ(q^(−3))`-shaped, not `Θ(q^(−2))`-shaped** — a
factor-`q` improvement over what the machine-checked proof exposes, and it
is near-tight because `(5,31)`-type examples attain the worst surviving
drop.

For the arithmetic input, the direction is now visible but **not yet a
theorem**: the witness comparison `1/p > ceiling` would relax from the
`q²`-scale to the `q³`-scale, and the shifted-prime condition `P⁺(p−1) > q`
for `p` up to `q³` asks only for a prime factor above `x^(1/3)` of `x = q³` —
far below the Fouvry-scale exponent. Whether effective elementary or
analytic results cover that range uniformly is a literature question not yet
opened.

What must happen before any of this enters the paper, in order:

1. the chain above made rigorous end-to-end as ordinary mathematics — the
   uniform constant in the full-order analysis, the mixed-shape drop bound,
   the assembly against `c(q)` in the proof's own cases;
2. machine-checked in the usual way — the honest path being a proof brief
   for Theorem O, Theorem Q, and the strengthened Lemma 6′;
3. only then the paper, whose current statements all remain exactly true as
   written today.

The immediate mathematical open problems, in order of decisiveness:

- **the exponent form** (coprime Sylow transitivity): would settle mixed
  shapes exactly and simplify the drop analysis;
- **the survivor existence question per `q`**: pure arithmetic, rigid, and
  the exact shape of what remains of the original problem;
- **the `a > 1` regime**: central elements of higher order — the examples
  so far all have `a = 1`; whether `a > 1` configurations can be near the
  boundary is untouched.

### 15.7 The `a > 1` regime: a sharp dichotomy, still open

The centre/lower-order regime is exercised exactly when `|P| = r^a` with
`a ≥ 2`. The generator-order element `y` of order `r^a` acts on `M` with some
exact order `r^{b'}`, `1 ≤ b' ≤ a` (`b' = 0` would make `y` central). Two
horns, both exact:

**Horn 1: `b'` is small relative to `a`.** Then `y^(r^{b'})` acts trivially on
`M`, lies in the cyclic `P` (hence centralises `P`), and `G` is generated by
`M` and `P` — so it is central of order `r^(a−b')`, forcing the central
exponent `e ≥ a − b'`. At `b' = 1` this is the `e = a−1` collapse of the Q1
analysis: every lower-order `r`-power element is central and the noncentral
low-order sum is empty — the absorbed regime, already exact.

**Horn 2: `b' ≥ 2`.** The exact-order refinement of Theorem O forces the
Frattini-quotient dimension at least `ord_(r^{b'})(ℓ)`, and multiplicative
orders jump by the full factor `r` per exponent level in every survivor case
computed:

```text
ord_31(5)   = 3,   ord_(31^2)(5)  = 93,     ord_(31^3)(5) = 2883
ord_307(17) = 3,   ord_(307^2)(17) = 921
ord_1723(41) = 3,  ord_(1723^2)(41) = 5169
ord_2801(7) = 5,   ord_(2801^2)(7) = 14005
```

(e.g. `5³−1 = 124 = 4·31` exactly, so the order at `31²` jumps by `31`). An
`a = 2` example at `(5,31)` with exact action order `31²` needs kernel
`5`-part of rank at least `93` — order at least `5^93`. Whether such enormous
configurations can sit near the `Θ(q^(−3))` boundary is arithmetic of the
drop factorisation at high rank, and is genuinely open; but the obstruction
itself is insensitive to `a`, the central term is uniformly below `q^(−4)`
for every `a` once `r > q²`, and the full-order drop analysis is kernel
arithmetic independent of `a` — so the boundary shape of §15.6 does not
depend on the resolution of this regime.
