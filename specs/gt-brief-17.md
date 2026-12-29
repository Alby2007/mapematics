# GT Track: Brief 17

The exact supersolvability threshold for groups of odd order, for every smallest prime q

This is a **proof brief**. It adds Lean files and does not touch the paper. It contains the whole mathematical proof. It is meant for long independent runs: there are three checkpoints, and between them you do not need to ask.

Read `AGENTS.md` first, especially *No proof artifacts, ever*, *Frozen means frozen*, *Honesty framing* and *Git discipline*.

## How checkpoints work

At each checkpoint, stop and report. The reviewer checks the report, and a pass is enough to continue. The owner does not sign off on checkpoints. The owner does decide on any push, tag, merge or change to the paper, on any weakening of a target theorem, and on any change of mathematical direction.

## Kickoff prompt

> Read `AGENTS.md`, then `specs/gt-brief-17.md` in full. Run Step 0 and Workstream 1, then report Checkpoint A. Do not stop before that unless one of the stop conditions applies. Do not push, tag, or touch `master`.

## Aim

Let q be an odd prime. Among the groups of odd order with smallest prime divisor q that are not supersolvable, find the largest ψ′(G), and all groups that attain it.

For primes p ≠ ℓ let d = ord_ℓ(p) be the order of p modulo ℓ. If d ≥ 2, put

g(p, d, ℓ) = [p^d + (p^d − 1)(p − 1)/(ℓ² − ℓ + 1)] · (p + 1)/(p^{2d+1} + 1).

This is ψ′(C_p^d ⋊ C_ℓ) for the faithful action. **The maximum is the largest g(p, ord_ℓ(p), ℓ) over primes p, ℓ ≥ q with ord_ℓ(p) ≥ 2. It is attained exactly by the groups (C_p^d ⋊ C_ℓ) × C_j, where (p, ℓ) attains that largest value and gcd(j, pℓ) = 1.** For q = 3 the value is 271/3647, attained exactly by ((C₅ × C₅) ⋊ C₃) × C_j.

**Status of the mathematics.** The proof was written by one Claude and reviewed by another, which then simplified it to the form below. No specialist has read it. It agrees with GAP on the non-supersolvable groups of odd order below 2000, and for q = 3 with a separate written proof. The rearranged Case B in M3 to M6 has been read only by its author. Treat everything as a claim to be tested.

**Solvability.** Every group of odd order is solvable (Feit–Thompson). A text search of the pinned mathlib did not find that theorem, so the targets assume solvability. If Step 0 finds it, drop the hypothesis.

## Target statements

Adjust binders, casts and universe annotations freely, but not content. Put everything in `namespace PsiQ2`. The reviewer could not typecheck these, so do that first (Step 0). Use the current mathlib name for solvability.

```lean
/-- The value `ψ′(C_p^d ⋊ C_ℓ)`. -/
def thresholdVal (p d ℓ : ℕ) : ℚ :=
  ((p : ℚ) ^ d + ((p : ℚ) ^ d - 1) * (p - 1) / ((ℓ : ℚ) ^ 2 - ℓ + 1)) *
    (p + 1) / ((p : ℚ) ^ (2 * d + 1) + 1)

/-- The pairs of primes that compete for the threshold at `q`. -/
def IsThresholdPair (q p ℓ : ℕ) : Prop :=
  p.Prime ∧ ℓ.Prime ∧ q ≤ p ∧ q ≤ ℓ ∧ p ≠ ℓ ∧ 2 ≤ orderOf (p : ZMod ℓ)

/-- `c` is the largest value over all competing pairs. -/
def IsThresholdMax (q : ℕ) (c : ℚ) : Prop :=
  (∃ p ℓ, IsThresholdPair q p ℓ ∧ thresholdVal p (orderOf (p : ZMod ℓ)) ℓ = c) ∧
    ∀ p ℓ, IsThresholdPair q p ℓ → thresholdVal p (orderOf (p : ZMod ℓ)) ℓ ≤ c

/-- `G = (C_p^d ⋊ C_ℓ) × C_j` with `d = ord_ℓ(p)` and `gcd(j, pℓ) = 1`. -/
def IsThresholdGroup (p ℓ : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ P K : Subgroup G, P.Normal ∧ Subgroup.IsComplement' P K ∧ IsCyclic K ∧
    Nat.card P = p ^ orderOf (p : ZMod ℓ) ∧ (Nat.card P).Coprime (Nat.card K) ∧
    (∀ x ∈ P, ∀ y ∈ P, x * y = y * x) ∧ (∀ x ∈ P, x ^ p = 1) ∧
    ℓ ∣ Nat.card K ∧ ¬ ℓ ^ 2 ∣ Nat.card K ∧
    (Subgroup.centralizer (P : Set G)).relIndex K = ℓ

theorem exists_isThresholdMax {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) :
    ∃ c, IsThresholdMax q c

theorem supersolvable_threshold {q : ℕ} (hq : q.Prime) {c : ℚ} (hc : IsThresholdMax q c)
    (G : Type u) [Group G] [Fintype G] (hsol : IsSolvable G)
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hns : ¬ IsSupersolvable G) :
    psiRatio G ≤ c ∧
      (psiRatio G = c ↔
        ∃ p ℓ, IsThresholdPair q p ℓ ∧
          thresholdVal p (orderOf (p : ZMod ℓ)) ℓ = c ∧ IsThresholdGroup p ℓ G)

/-- The bound is attained. -/
theorem exists_threshold_attained {q : ℕ} (hq : q.Prime) {c : ℚ} (h3 : 3 ≤ q)
    (hc : IsThresholdMax q c) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), IsSolvable G ∧
      ¬ 2 ∣ Fintype.card G ∧ (Fintype.card G).minFac = q ∧
      ¬ IsSupersolvable G ∧ psiRatio G = c

theorem isThresholdMax_three : IsThresholdMax 3 (271 / 3647)

theorem supersolvable_threshold_three (G : Type u) [Group G] [Fintype G]
    (hsol : IsSolvable G) (hodd : ¬ 2 ∣ Fintype.card G) (h3 : 3 ∣ Fintype.card G)
    (hns : ¬ IsSupersolvable G) :
    psiRatio G ≤ 271 / 3647 ∧ (psiRatio G = 271 / 3647 ↔ IsThresholdGroup 5 3 G)
```

Also state the criterion form: if ψ′(G) > c and the other hypotheses hold, G is supersolvable.

`IsThresholdGroup` is meant to say exactly what its docstring says. K is cyclic, ℓ divides |K| exactly once, and the kernel of the action on P has index ℓ in K. So K = C_ℓ × C_j, where C_j centralises P. Check this reading in Step 0.

## The mathematics

Notation: ψ(m) = `psiC m`. For a prime p and an integer o, o_p is the p-part and o_{p′} = o/o_p. All groups are finite.

### M1. Fact (D), the order-increasing bijection

**Statement.** Let X be solvable of order x. There is a bijection f : X → C_x with o(g) ∣ o(f(g)) for all g.

*Proof.* Induction on x. Let N ≠ 1 be a minimal normal subgroup. It is an elementary abelian p-group of order pᵉ. Let D be the subgroup of order pᵉ in C_x. By induction there is a bijection f̄ : X/N → C_x/D with o(gN) ∣ o(f̄(gN)). It is enough to match each coset gN with the coset f̄(gN), which has the same size pᵉ. Let s = o(gN) and t = o(f̄(gN)), so s ∣ t. Each h ∈ gN has hˢ ∈ N, so o(h) ∈ {s, sp}.

- If p ∣ t, every z in f̄(gN) has order tpᵉ, because the subgroups of the Sylow p-subgroup of C_x form a chain and ⟨z⟩ is not trivial on it modulo D. So any matching works.
- If p ∤ t, then f̄(gN) has exactly one element of order t, and the others have order divisible by tp. The coset gN has an element of order s, a suitable power of g, since p ∤ s. Match these two. The other elements of gN have order dividing sp, which divides tp. ∎

**Consequence.** If F : ℕ → ℚ satisfies F(o) ≤ F(o′) whenever o ∣ o′ and o′ ∣ x, then Σ_{g∈X} F(o(g)) ≤ Σ_{y∈C_x} F(o(y)). If equality holds, then F(o(g)) = F(o(f(g))) for every g.

The theorem is published for all finite groups (M. Amiri, J. Pure Appl. Algebra 228(7), 2024, 107632). The solvable case above is all we need. Any other route to the consequence is acceptable, provided it also gives the equality clause.

### M2. A non-cyclic chief factor

**Statement.** If G is solvable and not supersolvable, there are normal subgroups M < N of G such that no normal subgroup of G lies strictly between them, and V = N/M is not cyclic. Then V is elementary abelian of order p^k for a prime p, with k ≥ 2.

*Proof.* Strong induction on |G|. G ≠ 1. Let N₀ be a minimal normal subgroup. If it is not cyclic, take M = 1 and N = N₀. If it is cyclic, G/N₀ is not supersolvable, by `IsSupersolvable.of_quotient`. Apply induction and take preimages. For the last part, V is a minimal normal subgroup of the solvable group G/M, so its commutator subgroup is trivial, and the elements of order dividing p form a characteristic subgroup for any prime p dividing |V|. ∎

Let C be the centraliser of V in G, that is, the kernel of the conjugation action of G on V, and let H = G/C. Then V is a faithful irreducible F_pH-module: it has no H-invariant subgroups except 0 and V.

### M3. The small-rank lemma (the hardest part)

**Statement.** Let q be a prime, H a solvable group all of whose prime divisors are at least q, and V a faithful irreducible F_pH-module of dimension k with 2 ≤ k < q. Then

- (a) H is abelian, and
- (b) some prime ℓ dividing |H| does not divide p − 1.

*Proof of (a).*

**Step 1. Every abelian normal subgroup A of H is central.** Let R be the image of F_p[A] in End(V), a finite commutative ring. H acts on R by conjugation. V ≠ 0 is a finite R-module, so there are v ≠ 0 in V and a maximal ideal I of R with Iv = 0 (take a minimal non-zero R-submodule of V, and its annihilator). For an ideal J of R let V[J] = {v : Jv = 0}. The conjugates I^h are maximal ideals, V[I^h] is a translate of V[I] ≠ 0, and for distinct maximal ideals these submodules are independent (mathlib has independence of torsion submodules for pairwise coprime ideals). So I has at most k conjugates. Their number divides |H|, and every divisor of |H| other than 1 is at least q > k. So I is H-stable, V[I] is a non-zero H-invariant subspace, and V[I] = V. As R acts faithfully, I = 0, and R is a field.

Take v ≠ 0. The map R → V, r ↦ rv, is injective, so e = [R : F_p] ≤ k < q. An element h ∈ H acts on R by an F_p-automorphism. The group of these automorphisms has order at most e < q, while the order of the image of h divides |H|. So the image of h is trivial. Hence h commutes with A in End(V), and by faithfulness in H.

**Step 2.** Suppose H is not abelian, and let Z = Z(H). H/Z is solvable and not trivial, so it has a non-trivial abelian normal subgroup N/Z. By Step 1, N is not abelian. Take x, y ∈ N with c = [x, y] ≠ 1. Then c ∈ Z. Let K be the image of F_p[Z] in End(V). By Step 1 with A = Z, K is a field, and V is a K-vector space of dimension at most k. The elements x and y act K-linearly, and c acts as a scalar λ ∈ K. Taking determinants over K, λ^{dim_K V} = det(xyx⁻¹y⁻¹) = 1. So the order of c divides dim_K V, and 1 ≤ dim_K V ≤ k < q. The order of c divides |H|, so it is 1, a contradiction. ∎

*Proof of (b).* H is abelian by (a). Let K be the image of F_p[H] in End(V). By Step 1 with A = H, K is a field. For v ≠ 0, Kv is H-invariant, so Kv = V and |K| = p^k. Let S be the subgroup of those h ∈ H that act as elements of the prime field F_p. If S = H, every line in V is H-invariant, so k = 1, a contradiction. So by Cauchy's theorem in H/S there are a prime ℓ dividing |H| and h ∈ H ∖ S with h^ℓ ∈ S. Suppose ℓ ∣ p − 1. Put ζ = h^{p−1} in K.

- ζ^ℓ = (h^ℓ)^{p−1} = 1, because h^ℓ ∈ F_p^×.
- ζ ≠ 1, since otherwise h^p = h and h ∈ F_p.
- ζ^{p−1} = 1, since ℓ ∣ p − 1, so ζ ∈ F_p and ζ^p = ζ.

By induction h^{p^j} = ζ^j h. As |K| = p^k, h = h^{p^k} = ζ^k h, so ζ^k = 1 and ℓ ∣ k. But ℓ ≥ q > k ≥ 1, a contradiction. So ℓ ∤ p − 1. ∎

### M4. The p-part of element orders

Let |G| = p^a N′ with p ∤ N′, with V, C and k as in M2. So a ≥ k. Put b = a − k. For g ∈ G:

- (i) o(g)_p ≤ p^{b+1};
- (ii) if C_V(g) = 0, then o(g)_p ≤ p^b.

*Proof.* Let h be the p-part of g. Then o(h) = |⟨h⟩ : ⟨h⟩∩N| · |⟨h⟩∩N : ⟨h⟩∩M| · |⟨h⟩∩M|. The first factor is at most |G/N|_p, the last at most |M|_p, and the middle one is the order of a cyclic subgroup of V, so it is 1 or p. This gives (i). That subgroup is centralised by g, so it is trivial if C_V(g) = 0. This gives (ii). ∎

### M5. Large rank

**Statement.** Let q ≥ 3 be the smallest prime divisor of |G|, |G| odd, k ≥ q, and let c satisfy `IsThresholdMax q c`. Then ψ′(G) < c.

*Proof.* By M4 (i), o(g) = F(o(g)) with F(o) = o_{p′} · min(o_p, p^{b+1}), which is monotone for divisibility. By M1, and since every element of C_{p^a} contributes at most p^{b+1}, ψ(G) ≤ ψ(N′) p^a p^{b+1}. As ψ(p^a) > p^{2a+1}/(p + 1),

ψ′(G) < p^{1−k}(1 + 1/p). (5)

**q ≥ 5.** As p ≥ q and k ≥ q, (5) gives ψ′(G) < q^{1−q}(1 + 1/q) < q^{2−q}. By Bertrand's postulate there is a prime d with (q − 1)/2 < d < q − 1. It is odd, since d > 2. Let S = 1 + q + … + q^{d−1}. S is odd and S > d. If d ∣ S then q ≡ 1 (mod d), and then S ≡ d (mod d²). So S is not a power of d, and it has a prime divisor ℓ ≠ d. Then q has order d modulo ℓ: q^d ≡ 1, and q ≡ 1 would give ℓ ∣ d. So d ∣ ℓ − 1. As ℓ is odd, 2d ∣ ℓ − 1, and ℓ ≥ 2d + 1 > q. So (q, ℓ) is a competing pair, and c ≥ g(q, d, ℓ) > q^{−d} ≥ q^{2−q}. The strict inequality holds because q^d(q + 1)q^d > q^{2d+1} + 1.

**q = 3, except p = k = 3.** The pair (5, 3) gives c ≥ 271/3647 > 0.0743. If p ≥ 5 and k ≥ 3, (5) is at most 6/125 = 0.048. If p = 3 and k ≥ 4, it is at most 4/81 < 0.0494.

**p = k = q = 3.** H is an odd-order subgroup of GL₃(3), whose order is 2⁵·3³·13. If 13 ∤ |H|, H is a 3-group. A 3-group acting on V ≠ 0 of order 27 has non-zero fixed points, which form an H-invariant subspace. So H acts trivially and every subgroup of V is invariant, which contradicts irreducibility. So 13 ∣ |H|. Let 13^c′ be the exact power of 13 dividing |G|, so 13^{c′} does not divide |C|. Let g ∈ G have image h ∈ H.

- *13 ∣ o(h).* A power of h has order 13. Its fixed points in V number 3^j with 13 ∣ 27 − 3^j, and j ≠ 3 by faithfulness, so j = 0. So C_V(g) = 0, and M4 (ii) gives o(g)₃ ≤ 3^{a−3}. By M1 with F(o) = o_{3′}·min(o₃, 3^{a−3}), these elements contribute less than 3^{−3}·(4/3) = 4/81 to ψ′(G).
- *13 ∤ o(h).* Then the 13-part of g lies in C, so o(g)₁₃ ≤ 13^{c′−1}, and o(g)₃ ≤ 3^{a−2}. By M1 with the corresponding minimum in both primes, these elements contribute less than 3^{−2}(4/3) · 13^{−1}(14/13) < 0.0123.

The sum is less than 0.062 < 271/3647. ∎

### M6. Small rank: the inequality

Let 2 ≤ k < q. By M3, H = G/C is abelian, and some prime ℓ dividing m = |H| does not divide p − 1. Then:

- *Every g ∉ C has C_V(g) = 0*, because C_V(g) is H-invariant and is not V.
- *p ∤ m.* An element of order p in H would have a non-zero fixed point in V.
- *ℓ ≥ q, p ≥ q, ℓ ≠ p, and d = ord_ℓ(p) divides k.* An element of order ℓ acts on V ∖ {0} with all orbits of length ℓ, so ℓ ∣ p^k − 1. As ℓ ∤ p − 1, d ≥ 2. So (p, ℓ) is a competing pair.

Put

F₁(o) = o_{p′} · min(o_p, p^b), F₂(o) = o_{p′} · (min(o_p, p^{b+1}) − min(o_p, p^b)).

Both are non-negative and monotone for divisibility. (The second factor of F₂ is 0 if o_p ≤ p^b, and p^{b+1} − p^b otherwise.) By M4, o(g) = F₁(o(g)) for g ∉ C, and o(g) = F₁(o(g)) + F₂(o(g)) for g ∈ C. Apply M1 to F₁ on G and to F₂ on C, which has order p^a N′/m:

ψ(G) = Σ_G F₁ + Σ_C F₂ ≤ ψ(N′) S₁ + ψ(N′/m) S₂, (6)

S₁ = (p^a − p^b) p^b + ψ(p^b), S₂ = (p^a − p^b)(p^{b+1} − p^b).

The ratio ψ(N′/m)/ψ(N′) is a product over primes of factors at most 1, and its factor at ℓ is at most ζ₀ = 1/(ℓ² − ℓ + 1) (repository: `CyclicPrimeDrop.lean`, `CyclicDropPow.lean`). So ψ′(G) ≤ T(a) = (S₁ + ζ₀S₂)/ψ(p^a).

**a = k is best.** With x = p^{2a},

T(a) = (αx + 1)/(px + 1), α = (p + 1)p^{−k} − p^{−2k} + (p + 1)(p − 1)ζ₀ p^{−k}(1 − p^{−k}).

Here α < p: ζ₀ ≤ 1/7 and k ≥ 2 give α < (p + 1)p^{−2}(1 + (p − 1)/7) < p. So T strictly decreases in a ≥ k. At a = k, S₁ = p^k and S₂ = (p^k − 1)(p − 1), so T(k) = g(p, k, ℓ).

**k = d is best.** Going from k to k + 1 multiplies the bracket in g by at most p + 1, and multiplies p^{2k+1} + 1 by more than p² − 1 > p + 1. So g(p, k, ℓ) ≤ g(p, d, ℓ), strictly if k > d.

Therefore ψ′(G) ≤ g(p, d, ℓ) ≤ c. With M5 this proves the bound.

### M7. Equality

**(→)** Let ψ′(G) = c. By M5, k < q, and equality holds everywhere in M6. So a = k = d, b = 0, and ψ(N′/m)/ψ(N′) = ζ₀ because S₂ > 0.

- With R(ℓ, e) = ψ(ℓ^{e−1})/ψ(ℓ^e), strictly decreasing in e with R(ℓ, 1) = ζ₀, this forces ℓ ∥ N′ and m = ℓ. A prime other than ℓ dividing m would give another factor less than 1.
- Equality in M1 for F₁ on G, where F₁(o) = o_{p′}, gives o(g)_{p′} = o(f(g))_{p′} for all g. So exactly p^k elements of G have p-power order. A Sylow p-subgroup P has order p^a = p^k, so it contains all of them and is normal.
- For the same reason some g has o(g)_{p′} = N′. Its p′-part generates a cyclic subgroup K of order N′, a complement of P.
- Since |G|_p = p^k = |N/M|, p does not divide |M|, and N contains a Sylow p-subgroup of G, which is P. So P ∩ M = 1 and PM = N. So P ≅ V, compatibly with conjugation by G. So P is elementary abelian of order p^d, and its centraliser in G is C, which has index m = ℓ. As P ≤ C, C ∩ K has index ℓ in K.

This is `IsThresholdGroup p ℓ G`.

**(←)** Let `IsThresholdGroup p ℓ G` hold with d = ord_ℓ(p). An element g outside the centraliser of P has C_P(g) = 1: some power of g has the same image of order ℓ up to a generator, and ℓ ∣ p^d − p^i only if d ∣ d − i, that is i ∈ {0, d}. Write K₀ = C_K(P), of index ℓ in K. The elements outside PK₀ have the form vy with y ∈ K ∖ K₀, and o(vy) = o(y), since (vy)^{o(y)} lies in P and is fixed by vy. So

ψ(G) = ψ(P)ψ(K₀) + p^d(ψ(K) − ψ(K₀)), ψ(P) = 1 + (p^d − 1)p, ψ(K₀) = ζ₀ψ(K),

which gives ψ′(G) = g(p, d, ℓ).

### M8. The maximum exists and is attained

- *Existence.* M5 gives a competing pair for q ≥ 5, and (5, 3) is one for q = 3. If (p, ℓ) competes, then g(p, d, ℓ) ≤ (1 + (p − 1)/7)(p + 1)/p^{d+1} ≤ 2/p^{d−1}, so only finitely many (p, d) can reach a given positive value, and for each of them ℓ divides p^d − 1.
- *Attained.* Let (p, ℓ) attain c, and let F be the field with p^d elements. F^× has an element u of order ℓ. Let E = F ⋊ ⟨u⟩, acting by multiplication. Take G = E if q ∈ {p, ℓ}, and G = E × C_q otherwise. G satisfies `IsThresholdGroup p ℓ`, so ψ′(G) = c by M7. It is not supersolvable. One route: `IsSupersolvable.exists_normal_zpowers` and quotients; another: by M7's fixed-point count P is a minimal normal subgroup of G and is not cyclic, and a minimal normal subgroup of a supersolvable group is cyclic (prove this from the series: take the first H i meeting P non-trivially).

### M9. q = 3

Bound every competing pair other than (5, 3) by g(p, d, ℓ) ≤ (1 + (p − 1)/(ℓ² − ℓ + 1))(p + 1)/p^{d+1}.

- p = 3: here ℓ ∤ 3^d − 1 for d = 2, because ℓ is odd. So d ≥ 3, and d = 3 forces ℓ = 13. The value is at most (1 + 2/157)·4/81 < 0.051 for d = 3, and at most (1 + 2/7)·4/243 for d ≥ 4.
- p = 5: d = 2 forces ℓ = 3. For d ≥ 3 the value is at most (1 + 4/7)·6/625 < 0.016.
- p ≥ 7: the bound decreases in p and d, and at p = 7, d = 2 it is (13/7)·8/343 < 0.044.

All are below 271/3647. So (5, 3) is the only pair that attains it. (`h3` and `hodd` give minFac = 3.)

## Step 0. Foundation (no stop, unless something fails)

1. Expect `master` at `c81547c` with a clean tree. The tags `gt-brief-15` and `gt-brief-16` must not move. If anything differs, stop and report. Do not stash or discard anything.
2. Create `gt-brief-17-work` from `c81547c`. All work goes there.
3. Confirm that no file under `lean/` differs between `6583709`, whose clean rebuild passed, and `c81547c`. If so, do not rerun `check.sh` as a baseline. If not, run it once.
4. Copy this file unchanged to `specs/gt-brief-17.md` and commit it.
5. Search all of `Mathlib/` for: Feit–Thompson or the odd order theorem; an order-increasing map to a cyclic group; chief factors or minimal normal subgroups; Clifford theory; torsion by coprime ideals; automorphisms of finite fields. The reviewer's text search found `Submodule.supIndep_torsionBySet_ideal`, `Matrix.card_GL_field` and `Nat.exists_prime_lt_and_le_two_mul`. The repository already has `General/StrongBertrand.lean`, `General/CoprimeActions.lean`, `General/SemidirectIdentities.lean` and the cyclic-drop files.
6. Typecheck the target statements in a throwaway file outside the repository.
7. Read M1 to M9 as a hostile referee. Look for circular use, missing cases between M5 and M6, and hypotheses that the Lean statements lack. Check the numerical claims of M5, M6, M8 and M9 in exact arithmetic with a new script, `scripts/gt_threshold_check.py`.

A typing fix, or a correction that keeps the content, needs no stop: record it and continue. If a mathematical step is wrong, see *Stop and report*.

## Workstream 1. The two risky parts first

| New file under `lean/PsiQ2/` | Content |
| --- | --- |
| `General/OrderBijection.lean` | M1, with the sum inequality and its equality clause |
| `General/SmallRankModule.lean` | M3 (a) and (b) |

Take M3 first or in parallel: it is the likeliest place to fail. State it for an abstract finite group acting on an F_p-vector space, independent of chief factors, in the form that M6 can use.

**Checkpoint A.** Report the Step 0 findings and every deviation; the exact statements for M1 and M3 with `#print axioms`; and the final target statements as typechecked.

## Workstream 2. The inequality

| New file | Content |
| --- | --- |
| `General/ChiefFactor.lean` | M2, M4, and the action of G on V |
| `GeneralQ/ThresholdVal.lean` | the definitions, and the arithmetic of M5, M6 and M8 (existence) |
| `GeneralQ/ThresholdLargeRank.lean` | M5 |
| `GeneralQ/ThresholdBound.lean` | M6, and ψ′(G) ≤ c |

Keep the case p = k = 3 separate, so that a delay there does not hold up q ≥ 5.

**Checkpoint B.** Report the exact statements of M2, M4, M5, M6 and the bound, `exists_isThresholdMax`, and `#print axioms` for each.

## Workstream 3. Equality, attainment, q = 3, and the freeze

| New file | Content |
| --- | --- |
| `GeneralQ/ThresholdEquality.lean` | M7, `supersolvable_threshold`, the criterion form |
| `GeneralQ/ThresholdAttained.lean` | `exists_threshold_attained` |
| `GeneralQ/ThresholdThree.lean` | M9, the two q = 3 theorems |

Then freeze, following the pattern of `gt-brief-16`: imports in `PsiQ2.lean`; endpoints in `AxiomAudit.lean`; `Audit/ObligationAuditGt17.lean`, extending the gt-16 list by the theorems in *Target statements*, with `scripts/obligation_audit.lean` pointed at it; a deliberately regenerated `OBLIGATIONS_baseline.txt`; `ARCHITECTURE.md`; `FINGERPRINT_gtbrief17.txt` and its `--extended` line in `check.sh`. Run the full `check.sh` once, at the end.

**Checkpoint C.** Report, verbatim where possible: all target theorems and definitions, with `#print axioms`; the new baseline entries; the `check.sh` exit code and log tail; `git diff --stat c81547c HEAD`; and every deviation from this brief.

File names may change if imports require it. Say so if they do.

## Out of scope

- Proving Feit–Thompson. Groups of even order. A formula for which pair wins.
- The paper, the README, the sieve track, and any refactoring of existing files.
- Any claim that the result is unpublished.

## Rules

- **No** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `debug.skipKernelTC`, even temporarily in a commit.
- **Do not push, tag, merge, rewrite history or delete branches without the owner's explicit go-ahead.**
- In every file and commit message write "the owner", never an account name.
- Do not edit frozen documents, frozen statements or anything in `paper/`.
- No `set_option` overrides.
- The only existing files you may change are `PsiQ2.lean`, `AxiomAudit.lean`, `scripts/obligation_audit.lean`, `OBLIGATIONS_baseline.txt`, `check.sh` and `ARCHITECTURE.md`. Keep the changes additive, apart from the regenerated baseline and the import and command in `scripts/obligation_audit.lean`.
- You may choose another proof of any step. You may not weaken a target statement or add a hypothesis to it.
- Do not call anything new, novel or a discovery. Until Checkpoint C passes, describe the result as mathematics that is not machine-checked.
- Make one commit per lemma group, in the repository's style. Build only the changed modules while working. Do not rerun a check that has passed if no file has changed since.

**Stop and report early** only if: a step of M1 to M9 is wrong and you cannot repair it without changing a target statement; a frozen fingerprint changes; a step needs a published result that is in neither the repository nor mathlib; or the same step has resisted several different approaches. In the last case, first finish whatever does not depend on it, then report the exact Lean goal.

## Done means

- All target theorems are proved, using only `propext`, `Classical.choice` and `Quot.sound`.
- `check.sh` passes in full, with every frozen fingerprint unchanged.
- Nothing has been pushed or tagged.
