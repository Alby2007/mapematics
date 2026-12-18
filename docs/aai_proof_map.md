# AAI proof map

## Source used

The original article is:

> H. Amiri, S. M. Jafarian Amiri, and I. M. Isaacs, “Sums of element orders in
> finite groups”, *Communications in Algebra* 37 (2009), 2978–2980,
> DOI `10.1080/00927870802502530`.

No openly accessible text of that article was located.  The proof formalized
here is the explicit reproduction of the AAI proof in Chapter 2, Section 2.1,
pages 34–38, of the openly accessible dissertation

> Adler Vieira Marques, *Sobre a soma das ordens de elementos de um grupo
> finito*, MSc dissertation, Universidade de Brasília, 2020,
> <https://repositorio.unb.br/handle/10482/39669>,
> PDF: <https://repositorio.unb.br/bitstream/10482/39669/1/2020_AdlerVieiraMarques.pdf>.

The dissertation labels the reproduced results as “Lema A, [AAI09]”,
“Corolário B, [AAI09]”, “Lema C, [AAI09]”, “Corolário D, [AAI09]”, and
“Teorema, [AAI09]”.  Thus the proof text actually used is the open dissertation reproduction, not the
paywalled article text. The small repackagings in the formalization are listed
explicitly below.

## Step-by-step correspondence

| Source step | Lean declaration or proof segment | Notes |
|---|---|---|
| Lemma A (Lema 2.1.2), pp. 34–35: for a normal cyclic Sylow subgroup `P`, a coset `Px` of order `m` satisfies `ψ(Px) ≤ m ψ(P)`, with equality exactly when the representative centralizes `P`. | `sum_coset_le_orderOf_mul_psi` | Lean uses a representative `f` of a coprime complement rather than an arbitrary `x`. Complement elements represent the distinct `P`-cosets, and the quotient/complement isomorphism preserves their orders. The Lean proof reuses the already formalized fixed-point-free conjugation analysis instead of repeating the source's elementary `<u,x>` subgroup argument; the resulting pointwise coset inequality and exact equality case are the ones used by the source. |
| Corollary B (Corolário 2.1.1), pp. 35–36: `ψ(G) ≤ ψ(P)ψ(G/P)`, equality exactly when `P` is central. | `psi_le_mul_complement_and_eq_iff_centralizer`; `centralizerIn_eq_top_iff_central`; `psi_sylow_factor_bound` | The first theorem sums the coset estimates exactly as in the source, but over complement representatives. The second translates “all complement elements centralize `P`” into `P ≤ Z(G)`. The third uses the quotient/complement isomorphism to obtain the source's quotient formulation. |
| Lemma C (Lema 2.1.3), p. 36: if `p` is the largest prime divisor of `n > 1`, then `φ(n) ≥ n/p`. | `maxPrimeFac_mul_totient_ge` | Lean uses the equivalent division-free form `n ≤ p * φ(n)`. The proof follows the source's extraction of the full `p`-part and induction on the remaining integer. |
| Corollary D (Corolário 2.1.2), p. 36: `ψ(C_n) > n²/p`. | `sq_div_maxPrimeFac_lt_psiC` | Lean expands `ψ(C_n)` as its divisor sum, isolates the `d = n` term `n φ(n)`, and uses the additional contribution of the identity element, exactly as in the source. |
| Main theorem, averaging step, p. 37: from `ψ(G) ≥ ψ(C_n)` and `ψ(C_n) > n²/p`, choose `x` with `o(x) > n/p`. | `exists_orderOf_large_of_psiC_le` | This is the finite averaging argument `∑ o(y) > n·(n/p)`. |
| Main theorem, small index, p. 37: deduce `[G : <x>] < p`. | `exists_zpowers_index_lt_maxPrimeFac_of_psiC_le` | Uses `[G : <x>] = |G|/o(x)` for finite `G`. |
| Main theorem, normal Sylow step, p. 37: `<x>` contains a cyclic Sylow `p`-subgroup `P`, and the normalizer index is `< p`, forcing `P ⊴ G`. | `sylow_normal_of_le_zpowers_prime_index`; `exists_normal_cyclic_sylow_of_prime_index` | The first is the Sylow congruence/normalizer argument. Unlike the residual `q²` assembly, it requires no odd-order hypothesis. |
| Main theorem, equation (2.1), p. 37: compare `ψ(P)ψ(G/P)` with the cyclic factorization and apply the induction hypothesis to `G/P`. | the induction branch of `isCyclic_of_psiC_le_psi` | Lean uses `psiC_mul_coprime`, cyclicity of `P`, and cancellation of the positive factor `ψ(C_|P|)`. The quotient has smaller order because the Sylow subgroup is nontrivial. |
| Main theorem, equality case and final structure, pp. 37–38: equality in Corollary B makes `P` central; the central Sylow subgroup and cyclic coprime complement form a direct product of cyclic groups of coprime orders. | final part of `isCyclic_of_psiC_le_psi`, using `centralizerIn_eq_top_iff_central`, `mulEquivProdOfCentralisingComplement`, and `Group.isCyclic_prod_iff` | The source phrases the final reduction through the cyclic quotient `G/Z(G)` and then a direct product. Lean directly uses the central-complement product isomorphism; this is the same structural conclusion. |
| Theorem I, p. 37: if `G` is non-cyclic of order `n`, then `ψ(G) < ψ(C_n)`. | `aai_strict` | Exact strict published form. |
| Encoded project input `AAIStatement`: `ψ(H) ≤ ψC(|H|)` for every finite group. | `aaiStatement_proved` | Cyclic groups give equality; non-cyclic groups use `aai_strict`. |

## Deviations and packaging differences

1. The arbitrary-coset representative in Lemma A is replaced by a complement
   representative. This is a repackaging, not a weakening of the final theorem:
   Schur–Zassenhaus supplies the complement in the application, and its
   elements enumerate the cosets.
2. The pointwise proof of Lemma A uses the project's previously proved
   fixed-point-free automorphism/coset machinery. It does not reproduce the
   source's elementary `<u,x>` subgroup calculation verbatim. The statement
   used in the subsequent summation, including the equality case, is the same
   in complement form.
3. Lemma C is stated without division as `n ≤ p φ(n)`. Over the positive
   rationals this is exactly `φ(n) ≥ n/p`.
4. The quotient formulation of Corollary B is obtained through a complement
   `F` and the canonical isomorphism `G/P ≃* F`. No stronger group-theoretic
   conclusion is added to the final theorem.
5. The source's final “`G/Z(G)` cyclic, hence `G` abelian” step is compressed
   into the direct central-complement product isomorphism. The conclusion is
   the same: a product of cyclic groups of coprime orders is cyclic.

There are no `sorry` placeholders in `PsiQ2/AAI.lean`.
