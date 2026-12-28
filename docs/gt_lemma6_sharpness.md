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

## 2. The exact loss decomposition of the proof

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
| L5 (additivity) | the three worst cases are summed | they cannot in general be simultaneously attained by one group | structural, the cheapest possible win if inconsistent — see Q1 |
| L6 (the τ substitution) | n_r/(2r + 1) < q/2 from n_r < qr | n_r itself satisfies the same congruence-and-factor constraints as every t_y — and for many (q, r) *no valid n_r < qr exists at all* | arithmetic, quantified in §3 |

The single most important fact visible in this table: **the congruence
constraint t ≡ 1 (mod r) is never used anywhere in the proof**. Every index
that appears — each t_y, and n_r itself — is an odd composite congruent to 1
modulo r with all prime factors in [q, r). That conjunction is rigid, and the
experiments below show it excludes most of the proof's worst cases before any
group theory enters.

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

**F2. For 490 of the 1104 pairs — nearly half — no valid n_r < qr exists at
all.** The smallest valid composite already exceeds qr, so a group with those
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
  target — and compute ψ′ exactly. The GAP SmallGroups library tops out just
  below the interesting orders (order 17·25·7 ≈ 2975 at best), so this is
  construction-by-hand territory: semidirect products M ⋊ C_17 with M a
  13-power or mixed structure as in the action-constraint analysis. Even a
  handful of exact values would calibrate how far τ(q) is from reality.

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
