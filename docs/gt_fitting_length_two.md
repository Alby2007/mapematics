# Fitting length two at `ψ′(G) = 67/301`: a proof without the list of five groups

gt-brief-19, Workstream 3. **Status: reviewed internally, and formalised in
gt-brief-20.** The Lean theorems are `metanilpotent_of_lt_psi` and
`mulEquiv_perm_four_prod_of_le_psi`; they have no named hypothesis. The earlier
theorems `metanilpotent_of_psi` and `mulEquiv_perm_four_prod_of_psi` are frozen and
stay conditional on `Classification`. There has been no specialist review.

## 1. What is proved here

All groups are finite. `ψ(G)` is the sum of the element orders,
`ψ′(G) = ψ(G)/ψ(C_|G|)`, and a group is *metanilpotent* if it has a nilpotent normal
subgroup with nilpotent quotient. Note `ψ′(S₄) = 67/301`.

**Theorem.** If `G` is not metanilpotent and `ψ′(G) ≥ 67/301`, then `G ≅ S₄ × C_m` with
`gcd(m, 6) = 1`, and so `ψ′(G) = 67/301`.

This contains the bound and the equality case. The proof does **not** establish
`Classification`, the list of five order spectra. It replaces it by two statements that
need no computer algebra:

* **Proposition A.** A group with a cyclic subgroup of index at most 11 is solvable.
* **Proposition B.** A solvable group with a cyclic subgroup of index at most 14 that is
  not metanilpotent has a quotient isomorphic to `S₄`.

It also needs the coset bound for every solvable normal subgroup, not only for cyclic
ones (Lemma 1). The Feit–Thompson theorem, Lucchini's theorem and the classification of
simple groups are not used.

## 2. The coset bound for a solvable normal subgroup

For a prime `p`, `a ≥ 0` and `t ≥ 1` let `ε(p, a, t)` be `p^{2a}` if `p ∣ t`, and
`ψ(C_{p^a})` if not. For `k ≥ 1` let `E(k, t) = ∏_p ε(p, v_p(k), t)`. These are `eps` and
`epsProd` in the Lean files.

**Lemma 1.** Let `K` be a solvable normal subgroup of `G`, `x ∈ G/K` and `t = o(x)`. Then
the orders of the elements of the coset `x` sum to at most `t · E(|K|, t)`.

*Proof.* Induction on `|K|`; the case `K = 1` is clear. Otherwise let `N` be maximal among
the normal subgroups of `G` properly contained in `K`. Then `K/N` is a minimal normal
subgroup of `G/N` and is solvable, so it is elementary abelian, of order `p^b` with
`b ≥ 1`. Let `a = v_p(|N|)`. By induction the sum over `x` is at most
`∑ o(y) E(|N|, o(y))`, over the `p^b` elements `y` of `G/N` that lie over `x`.

For such `y`, `y^t ∈ K/N`, so `o(y)` is `t` or `tp`. Primes other than `p` divide `o(y)` if
and only if they divide `t`, so their weights do not change. It remains to bound
`∑ o(y) ε(p, a, o(y))` by `t ε(p, a + b, t)`.

* If `p ∣ t`, every term is at most `tp · p^{2a}`, and the sum is at most
  `t p^{2a+b+1} ≤ t p^{2(a+b)}`.
* If `p ∤ t`, some `y` over `x` has order `t`: take any `y₀` over `x` and `s` with
  `s ≡ 1 (mod t)` and `s ≡ 0 (mod p)`; then `y₀^s` lies over `x`, and
  `(y₀^s)^t = (y₀^t)^s = 1`. An element of order `t` contributes `t ψ(C_{p^a})`, and one of
  order `tp` contributes `t p^{2a+1}`, which is larger. So the sum is at most
  `t(ψ(C_{p^a}) + (p^b − 1)p^{2a+1})`. In `C_{p^{a+b}}` there are `p^a(p^b − 1)` elements
  outside the subgroup of order `p^a`, each of order at least `p^{a+1}`, so the bracket is
  at most `ψ(C_{p^{a+b}})`. ∎

## 3. Proof of Proposition A

Let `H` be a counterexample of least order, and `C` a cyclic subgroup of index at most 11.
If `N` is a normal subgroup with `1 < N < H`, then `N ∩ C` has index at most 11 in `N`, and
`CN/N` has index at most 11 in `H/N`. By minimality `N` and `H/N` are solvable, hence so is
`H`. So `H` is simple and not abelian.

Let `M` be a maximal subgroup of `H` containing `C`, `m = [H : M]` and `j = [M : C]`. The
action on the cosets of `M` is faithful, so `H` embeds in `S_m`. As `S₄` is solvable,
`m ≥ 5`. From `mj ≤ 11` we get `j = 1`, or `j = 2` and `m = 5`.

*The case `j = 1`.* Here `C = M` is maximal, and `C ≠ 1` because `H` does not have prime
order. Let `P ≠ 1` be a Sylow `p`-subgroup of `C` for a prime `p` dividing `|C|`. It is not
normal in `H`, so `N_H(P) = C`. A `p`-subgroup of `H` properly containing `P` would contain
an element outside `P` normalising `P`, which is impossible as `P` is a Sylow subgroup of
`C`. So `P` is a Sylow subgroup of `H`, central in its normaliser. By Burnside's transfer
theorem `H` has a normal subgroup of order `[H : P]`. As `H` is not a `p`-group, this
contradicts simplicity.

*The case `j = 2`, `m = 5`.* As `H` is simple and not abelian, it embeds in `A₅`. The
subgroup `C ≤ M` fixes a point, so it embeds in `A₄` and `|C| ≤ 3`. Hence
`|H| = 10|C| ∈ {10, 20, 30}`. A group of order 10 or 20 has a normal Sylow 5-subgroup. A
subgroup of order 30 has index 2 in `A₅`, so it is normal, and `A₅` is simple. ∎

The bound 11 is best possible, because `A₅` has a cyclic subgroup of index 12.

## 4. Proof of Proposition B

Subgroups, quotients and finite direct products of metanilpotent groups are metanilpotent.
Let `X` be a quotient of `G` that is not metanilpotent and has least order. Then every
proper quotient of `X` is metanilpotent, and the image of the given subgroup is a cyclic
subgroup `C` of `X` of index at most 14. We show `X ≅ S₄`. Let `V` be a minimal normal
subgroup of `X`, elementary abelian of order `p^k`.

**Step 1: `V ≰ Φ(X)`.** Let `A/V` be a nilpotent normal subgroup of `X/V` with `X/A`
nilpotent. Suppose `V ≤ Φ(X)`, and let `P` be a Sylow subgroup of `A`. Then `PV/V` is a
Sylow subgroup of the nilpotent group `A/V`, so `PV` is normal in `X`. By the Frattini
argument `X = PV · N_X(P) = V N_X(P)`, and so `X = N_X(P)`. Hence all Sylow subgroups of
`A` are normal, `A` is nilpotent, and `X` is metanilpotent, a contradiction.

**Step 2: `X = V ⋊ M`, and `M` acts faithfully and irreducibly on `V`.** By Step 1 there is
a maximal subgroup `M` with `X = VM`. As `V` is abelian, `V ∩ M` is normal in `X`, so it is
trivial. Then `D = C_M(V)` is centralised by `V` and normalised by `M`, so it is normal in
`X`. If `D ≠ 1`, then `X/D` and `X/V` are metanilpotent, and `X` embeds in their product
because `D ∩ V = 1`; so `X` is metanilpotent, a contradiction. The action is irreducible
because `V` is a minimal normal subgroup.

**Step 3: `M` is not nilpotent**, because otherwise `V` and `X/V` are nilpotent. So `M` is
not abelian, and `k ≥ 2` because the automorphism group of `C_p` is abelian. A subgroup of
`V` that is `M`-invariant is `1` or `V`; in particular `C_V(T)` is `1` for every normal
subgroup `T ≠ 1` of `M`. (∗)

**Step 4: the index.** Let `C̄ ≤ M` be the image of `C` in `X/V ≅ M`, and `j = [M : C̄]`.
As `M` is not cyclic, `j ≥ 2`. Moreover `[X : C] = j · p^k / |C ∩ V|`, and `|C ∩ V|` is `1`
or `p`.

*If `C ∩ V = 1`*, then `2p^k ≤ 14` with `k ≥ 2`, so `p^k = 4`.

*If `C ∩ V = ⟨v⟩` has order `p`*, then `j p^{k−1} ≤ 14`. If `um ∈ C` with `u ∈ V` and
`m ∈ M`, then `um` and `u` commute with `v`, so `m` does. Thus `C̄` fixes `v`. By (∗) `C̄`
contains no normal subgroup of `M` other than `1`, so `M` acts faithfully on the `j` cosets
of `C̄`. As `M` is not abelian, `j ≥ 3`. So `p^{k−1} ≤ 4`, and `(p, k)` is `(2, 2)`,
`(2, 3)` with `j = 3`, or `(3, 2)` with `j ≤ 4`.

* `(2, 3)`, `j = 3`. The `M`-orbit of `v` has at most 3 elements. It generates `V`, and the
  product of its elements is fixed by `M`, so it is `1` by (∗). So `V` is generated by two
  elements and `|V| ≤ 4`, a contradiction.
* `(3, 2)`. A normal subgroup of order 3 of `M` would have non-trivial fixed points on the
  3-group `V`, against (∗). So `M` has none. (†)
  If `j = 3`, then `M` embeds in `S₃` and is not nilpotent, so `M ≅ S₃`, against (†).
  If `j = 4`, then `C̄` fixes a point in the faithful action on 4 cosets, so it embeds in
  `S₃` and `|C̄| ≤ 3`. As `M` is not nilpotent, `|M| = 4|C̄| = 12`. By (†) `M` has four
  Sylow 3-subgroups, which contain 8 elements of order 3, so the other 4 elements form a
  normal Sylow 2-subgroup `T`. An element of order 3 does not centralise `T`, by (†). So `T`
  is a Klein four-group and its involutions `z₁, z₂, z₃ = z₁z₂` are conjugate in `M`. In
  `GL(2, 3)` they have the same determinant `d`, and `d² = d`, so `d = 1`. The only
  involution of determinant 1 in `GL(2, 3)` is `−1`, a contradiction.

**Step 5: the end.** So `|V| = 4`. As `M` embeds in `GL(2, 2)`, of order 6, and is not
nilpotent, `|M| = 6` and `|X| = 24`. A normal subgroup of `X` contained in `M` meets `V`
trivially, so it centralises `V` and is `1`. So `X` acts faithfully on the 4 cosets of `M`,
and `X ≅ S₄`. ∎

## 5. Proof of the theorem

Induction on `n = |G|`. Let `G` be not metanilpotent with `ψ′(G) ≥ 67/301`; so `n > 1`.

**An element of large order.** Some `x ∈ G` has `o(x) ≥ (67/301) ψ(C_n)/n`, and
`ψ(C_n) > n² ∏_{p∣n} p/(p+1)`. So `i = [G : ⟨x⟩]` satisfies

    67 i < 301 ∏_{p∣n} (1 + 1/p).                                            (1)

**Reduction (R).** Suppose `G` has a normal cyclic Sylow `p`-subgroup `S ≠ 1`. Then `G/S` is
not metanilpotent, and `ψ(G) ≤ ψ(S) ψ(G/S)` gives `ψ′(G/S) ≥ ψ′(G) ≥ 67/301`. By induction
`G/S ≅ S₄ × C_m` with `gcd(m, 6) = 1`, so `ψ′(G/S) = 67/301` and equality holds. Equality
forces a complement of `S` to centralise it. So `G ≅ S₄ × C_m × S`. As `p` does not divide
`24m`, this is `S₄ × C_{m|S|}`, and the theorem holds for `G`. This step is in Lean, given
the bound for smaller groups (`Fitting.isPermFourProd_of_sylow`).

(R) applies in particular to a prime `p ∣ n` if `p ∤ i` and no divisor `d > 1` of `i`
satisfies `d ≡ 1 (mod p)`. Indeed a Sylow `p`-subgroup then lies in `⟨x⟩`, so `⟨x⟩`
normalises it, and the number of Sylow `p`-subgroups divides `i` and is `1 (mod p)`. Call
such a prime *removable*. From now on assume that (R) does not apply. A prime larger than
`i` is removable, so all primes dividing `n` are at most `i`, and then (1) gives `i ≤ 14`
(`Fitting.exists_sylow_or_index_le`).

**`G` is solvable.** If not, `i ≥ 12` by Proposition A. The primes at most `i` that are not
removable, and the largest value (1) allows for the product, are:

| `i` | removable | not removable | `∏(1 + 1/p)` at most | needed: more than `67i/301` |
|---|---|---|---|---|
| 12 | 7 | 2, 3, 5, 11 | 2.619 | 2.671 |
| 13 | 5, 7, 11 | 2, 3, 13 | 2.154 | 2.893 |
| 14 | 5, 11 | 2, 3, 7, 13 | 2.462 | 3.116 |

Each case contradicts (1).

**The end.** By Proposition B there is a normal subgroup `K` of `G` with `G/K ≅ S₄`. It is
solvable; let `k = |K|`. By Lemma 1

    ψ(G) ≤ ∑_{x ∈ S₄} o(x) E(k, o(x)).

This is the sum bounded in `Fitting.bound_of_spectrum`: it is at most
`(67/301) ψ(C_{24k})`, with equality only if `gcd(k, 6) = 1`. As `ψ′(G) ≥ 67/301`, equality
holds, so `gcd(k, 6) = 1` and the bound of Lemma 1 is attained on every coset. For the coset
`K` this says `ψ(K) = ψ(C_k)`, and so `K` is cyclic, by the theorem of Amiri, Jafarian Amiri
and Isaacs. If `k = 1`, then `G ≅ S₄`. If a prime `p` divides `k`, the Sylow `p`-subgroup of
`K` is normal in `G` and cyclic, and it is a Sylow subgroup of `G` because `p ∤ 24`. So (R)
applies after all. ∎

## 6. What was checked, and what was not

* The table in Section 5 and the pairs `(p, k)` in Step 4 were recomputed in exact
  arithmetic.
* Lemma 1 and Proposition B were tested on random permutation groups of degree at most 12
  and order at most 240, with all normal subgroups generated by at most two conjugacy
  classes. In the final run: 141 groups with different order statistics, 25,214 cosets, and
  no failure; 14 of the groups met the hypotheses of Proposition B. The smallest index of a
  cyclic subgroup among the 9 non-solvable groups was 12. This is a sanity check on small
  groups, not evidence for the general statements.
* An internal review by someone other than the author passed, and all of it is now in Lean.
  Not done: a specialist review. The internal review searched the web for Propositions A and
  B; no search was made for Lemma 1.

## 7. Feasibility in Lean

*Written before the formalisation, and kept as the plan. All the steps are now proved, in
`lean/PsiQ2/Fitting/`. The Lean proof differs in small ways. In Step 4 it excludes `(2, 3)`
by counting the fixed points of an element of order 3, and `(3, 2)` with `j = 4` by showing
that `|V|` would be a cube. In Section 5 it uses the table to show that the index is at most
11 when (R) does not apply.*

Every step looks feasible with the pinned mathlib. No computer algebra output is needed.

| step | status in Lean | expected work |
|---|---|---|
| Lemma 1 | cyclic `K` only (`Fitting.sum_le_of_cyclic`) | small: one elementary abelian step and an induction |
| Proposition A | not started; the transfer theorem and the simplicity of `A₅` are in mathlib | medium |
| Proposition B, Steps 1–3 | not started; the Frattini argument is in mathlib | medium: closure properties, the complement |
| Proposition B, Steps 4–5 | not started | the largest part: small actions done by hand |
| removable primes | proved only for `p > i` | small |
| bound over `S₄` | proved (`Fitting.specSum_permFour`, `Fitting.bound_of_spectrum`) | none |
| reduction (R) and the equality case | proved, given the bound | small changes |
| `ψ(K) = ψ(C_k)` only for cyclic `K` | proved (`aai_strict`) | none |

With these steps `Classification` can be dropped from both theorems without changing their
conclusions. The four spectra other than that of `S₄`, and the checks for them, would no
longer be used.
