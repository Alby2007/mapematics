# Literature pass 16b — exact-constant and extremal-name searches

Date of searches: **2026-12-18**. For each of the 8 entries of
`candidates_for_review_v2.md`: arXiv full-text, Google Scholar, and MathOverflow
searches for (a) the exact fraction in several forms, (b) the decimal to 4
places, (c) the extremal group's name with the invariant. No novelty claims are
made anywhere in this file.

## Entry 1 — cp > 5/21 ⇒ nil_class_le2 [odd_order]; extremal C7 ⋊ C3

Terms: `"5/21" commuting probability`, `"5/21" commutativity degree`,
`C7⋊C3 commuting probability`, `0.2381 commutativity degree`,
`"11/75" odd order classification`.

**Hit — decisive.** Das and Nath, *A characterisation of certain finite groups
of odd order* (arXiv:1103.6138, Missouri J. Math. Sci. 2011), Theorem 4.3:
**every** group G of odd order with Pr(G) ≥ 11/75 is classified — the possible
values of Pr(G) and the structures of G′, G′∩Z(G), G/Z(G) are given in a finite
table. Since 5/21 ≈ 0.2381 > 11/75 ≈ 0.1467, the classification covers every
group relevant to this entry. Reading the table:

- the rows with Pr(G) strictly above 5/21 are: the abelian row (Pr = 1), the
  family Pr = (1+2/3^{2s})/3 with G′ = C3 ⊆ Z(G), and part of the family
  Pr = (1+4/5^{2s})/5 with G′ = C5 ⊆ Z(G);
- in all of these G′ ⊆ Z(G), i.e. G has nilpotency class ≤ 2;
- the value 5/21 itself occurs exactly for G′ = C7, Z(G) = 1, G/Z(G) =
  C7 ⋊ C3 — the entry's extremal — which is *not* nilpotent but is excluded by
  the strict inequality.

Conclusion: **entry 1 is implied by Das–Nath 2011, Theorem 4.3.** (Martínez
2023 arXiv:2301.07633 had already given nilpotency at this constant; Das–Nath
is stronger and older.) Corroborating: Heffernan–MacHale, Irish Math. Soc.
Bulletin 85 (2020), recomputes the same table for the symmetrized ratio f(G).

## Entry 2 — ψ′ > 99/301 ⇒ metabelian; extremal SL(2,3)

Terms: `"99/301" sum of element orders`, `0.3289 psi`, `SL(2,3) sum of element
orders`, `binary octahedral psi`.

No direct hit. Closest relevant literature:

- Pálfy–Simonyi (arXiv:2610.27846, 2026) classifies ψ′ ≥ 1/3 = 0.3333…;
  99/301 ≈ 0.3289 sits *just below* their range — the gap (99/301, 1/3) is not
  covered by any classification.
- HLM, *Sums of element orders in groups of order 2m with m odd* (Comm. Algebra
  47, 2019): for non-cyclic G with n = 2m, m odd, ψ′ ≤ 13/21 with equality iff
  G = S3 × C_{n/6}; and the refined bound (1/3 + 2l/3ψ(l)) attained only by
  D_{2l} × C_{n/2l}. Both extremal families are metabelian — consistent with,
  but not deciding, the entry.
- HLM 2018, *Two new criteria for solvability* (J. Algebra): solvability
  criteria at much higher thresholds (around the A5 constant 211/1617);
  metabelian questions are not addressed there.
- Iorio–Trombetti (arXiv:2601.11253, 2026): classification above ψ′(D8) = 19/43
  for even-order groups by exponent type — does not separate metabelian.

Conclusion: **remains open**; the entry survives as a question. Note the
structural interest: the threshold is the ψ′ value of SL(2,3) exactly, and
SL(2,3) is the smallest non-metabelian group in the low-ψ′ region.

## Entry 3 — orders_ratio > 3/4 ⇒ cyclic [squarefree]

Terms: `squarefree "element orders" cyclic`, `"number of distinct element
orders" squarefree`, `orders ratio 3/4 dihedral`, `eta(G) tau(n) squarefree`.

**Hit — same-invariant literature.** Singh and Kumar, *The number of distinct
element orders in a finite group* (arXiv:2609.13016, September 2026): develops
exactly this invariant, η(G) = |ω(G)|, proving η(G) ≤ τ(|G|) with equality iff
cyclic (Theorem 4.1), submultiplicativity with coprime multiplicativity
(Prop. 3.3 — the exact mechanism behind our stress-test observations), the
CP-group floor, and η(D_{2n}) = τ(n)+1 for odd n (Prop. 7.1). The squarefree
threshold question is **not** settled there — the paper does not treat the
ratio η/τ for squarefree orders. Hölder's metacyclic structure theorem for
squarefree orders is classical. No other hit.

Conclusion: not in the literature as stated; proved elementarily in
`proofs_16b.md` (this brief).

## Entry 4 — nsub_ratio > 13/16 ⇒ nilpotent; extremal (192,1) = C3 ⋊ C64

Terms: `"13/16" normality degree`, `normality degree nilpotent threshold`,
`Tarnauceanu normality degree dense`, `0.8125 normal subgroups`.

Closest hits: Tărnăuceanu, *Normality degrees of finite groups*
(arXiv:1312.1427): explicit formulas for particular classes, and the set of
normality degrees is dense in [0,1] — so no constant below 1 can separate a
small class entirely; threshold theorems of the form "ndeg(G) > c ⇒ nilpotent"
were not located anywhere. The value 13/16 appears in the cp-literature
(Erfanian–Farrokhi conjecture on 2-Engel probabilities) but unrelated to
normality degree. Note the difference: our nsub_ratio counts *normal subgroups
over all subgroups*, which is Tărnăuceanu's ndeg exactly.

Conclusion: **remains open.** The density result means the evidence is
necessarily finite-data + family-stress; no classification backstop exists.

## Entry 5 — ψ′ > 85/301 ⇒ nilpotent [odd_order]; extremal C7 ⋊ C3

Terms: `"85/301" sum of element orders`, `0.2824 psi`, `C7⋊C3 element orders`.

**Hit — decisive, exactly as the reviewer found.** Herzog, Longobardi, Maj,
*Sums of element orders in groups of odd order* (arXiv:1905.12291; IJAC 2021),
Theorem A: non-cyclic G of odd order n = qm, q smallest prime, (m,q) = 1:
(1) q = 3 ⇒ ψ′ ≤ 85/301, equality iff G = (C7 ⋊ C3) × C_{m1}, (m1,42) = 1;
(2) q > 3 ⇒ ψ′ ≤ (p⁴+p³−p²+1)/(p⁵+1) < 85/301 with p the next prime.
So the statement is **known** (even with "cyclic" in place of "nilpotent")
whenever the smallest prime divides |G| exactly once. The residual open case,
q² ∣ |G|, is treated in task 2 of this brief. Follow-up searches for the q²
case (`HLM odd order psi square`, `psi(C7⋊C9)`, `679/2623`): nothing located —
the case appears untouched.

## Entry 6 — cp > 5/32 ⇒ metabelian [p_group]; extremal (128,928)

Terms: `"5/32" commuting probability p-group`, `0.15625 commutativity degree`,
`commuting probability derived length 3 p-group`.

Closest hits: Jezernik–Moravec (arXiv:1307.6533): cp(G) > (2p²+p−2)/p⁵ forces
trivial Bogomolov multiplier — at p = 2 the bound is 1/4, *above* 5/32, and the
conclusion is about commutator relations, not derived length: no reduction.
Rusin 1979 classifies cp > 11/32 (class-2 or isoclinic-to-D8/S3 cases) — above
the threshold. Slilaty–Vanderkam's 5/32 constant concerns squares of two-sets,
a different invariant. No bound of the form "cp above c implies bounded derived
length" was located for any c.

Conclusion: **remains open.**

## Entry 7 — inv_ratio > 3/11 ⇒ supersolvable [cubefree]; extremal A4

Terms: `involutions proportion cubefree supersolvable`, `"3/11" involutions
group`, `0.2727 involutions`, `A4 involutions supersolvable`.

Closest hits: Edmonds–Norwood (arXiv:0911.1154): groups with > 3/4 involutions
are elementary abelian — the high end, not this range. Dietrich–Eick cubefree
classification and the structural theorem (cubefree G is
(Z_a×Z²_b):(Z_c×Z²_d) possibly extended by a Sylow-2, or PSL(2,p) × L):
the semidirect skeleton is explicit, so the question reduces to involution
counting in those families — no published threshold located. The o(G) average
order literature (arXiv:2201.04760: o(G) < 31/12 ⇒ supersolvable, equality iff
A4) is spiritually adjacent — A4 is again the boundary — but the invariant
differs.

Conclusion: **remains open**; plausibly elementary via the cubefree structure
theorem plus involution counting, not written out here.

## Entry 8 — z_ratio > 1/12 ⇒ metabelian; extremal SL(2,3)

Terms: `"center" index 12 metabelian`, `capable groups small order`,
`G/Z(G) order bounded derived length`, `central quotient D8 metabelian`.

Closest hits: the capability literature (Beyl–Tappe; capable groups of order
p²q classified) confirms which small groups occur as central quotients — Q8 is
the classic non-capable group. Schur's theorem (|G:Z| finite ⇒ G′ finite) and
the central-rank literature give no derived-length conclusion at index 12.
No threshold theorem located.

Conclusion: not in the literature as stated; proved elementarily in
`proofs_16b.md` (this brief).

