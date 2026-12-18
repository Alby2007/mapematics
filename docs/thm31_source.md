# HLM Theorem 3.1: source statement

## Source located

The openly accessible repository copy is:

> Marcel Herzog, Patrizia Longobardi, and Mercede Maj, “Sums of element
> orders in groups of order `2m` with `m` odd”, *Communications in Algebra*
> 47(5) (2019), 2035–2048, DOI `10.1080/00927872.2018.1527924`.

University of Salerno repository record:

- landing page: <https://www.iris.unisa.it/handle/11386/4734155>
- PDF bitstream: <https://www.iris.unisa.it/bitstream/11386/4734155/10/Sums%20of%20element%20orders%20in%20groups%20of%20order%202m%20with%20m%20odd.pdf>
- OAI metadata: <https://www.iris.unisa.it/oai/request?verb=GetRecord&metadataPrefix=oai_dc&identifier=oai:iris.unisa.it:11386/4734155>

The OAI metadata marks the record `info:eu-repo/semantics/openAccess` and gives
the license `CC BY-NC-ND 3.0 IT`.  The repository landing page can be behind a
Cloudflare check, but the OAI endpoint and the bitstream were used to inspect
the text.

## Exact statement of Theorem 3.1

The theorem occurs in Section III, “Two major preliminary results”.  In
mathematical notation it states:

> **Theorem 3.1.** Let `G` be a finite group and let `p` be the largest prime
> divisor of `|G|`. Suppose that `G` contains a cyclic subgroup `X` of index
> `p`. Then `G = P ⋊ K`, where `P` is the Sylow `p`-subgroup of `G` and
> `K ≤ X`. Moreover, one of the following holds:
>
> 1. `G` is nilpotent,
> 2. `P` is cyclic,
> 3. `G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩`, where `K = ⟨y⟩`, `P = ⟨a⟩ × ⟨b⟩`,
>    `|a| = p^(n−1)` for some `n ≥ 2`, `|b| = p`, `(|y|, p) = 1`,
>    `a^y = a` and `b^y = b^r` for some integer `r` which is not congruent
>    to `1` modulo `p`.

The extracted text has the semidirect-product symbol as a small placeholder
and flattens superscripts; the symbols above are the corresponding mathematical
notation.  In particular the semidirect-product factor on the left is the normal
Sylow subgroup, as confirmed by the proof and by the later application of the
theorem in the paper.

## Differences from `PsiQ2.Thm31Statement`

The Lean encoding is in `lean/PsiQ2/Main.lean`:

```lean
∀ {G : Type u} [Group G] [Fintype G] {r : ℕ},
  (Fintype.card G).maxPrimeFac = r →
  ∀ x : G, (Subgroup.zpowers x).index = r →
    ∃ P : Sylow r G, ∃ F : Subgroup G,
      P.Normal ∧ Subgroup.IsComplement' (P : Subgroup G) F ∧ IsCyclic F ∧
        (IsCyclic P ∨ Group.IsNilpotent G ∨
          PrimeIndexCase3 r (P : Subgroup G) F)
```

The differences are:

1. **The source has a stronger complement conclusion.**  It says `K ≤ X`,
   where `X` is the originally given cyclic subgroup.  The Lean statement only
   asks for some cyclic complement `F`; it does not encode `F ≤ zpowers x`.
   The computational screen in `data/verify_19/` also tested the stronger
   `K ≤ ⟨x⟩` property, but that computation is not a general proof and the
   stronger conclusion has not been added to the Lean statement.
2. **Order of the first two alternatives.**  The source lists “`G` is
   nilpotent” first and “`P` is cyclic” second.  Lean lists `IsCyclic P` first
   and `Group.IsNilpotent G` second.  This is only a reordering of a
   disjunction.
3. **Names of the prime and exponent.**  The source uses `p` for the largest
   prime and `n ≥ 2` for the exponent in `|a| = p^(n−1)`.  Lean uses `r` for
   the prime and `α` with `1 < α` for the same exponent condition.
4. **The letter `r` has different meanings.**  In the source's case (3),
   `r` is the integer residue in `b^y = b^r`.  In Lean, `r` is the prime and
   the residue is named `k`; the noncentrality condition is
   `¬ k ≡ 1 [MOD r]`.
5. **Products are encoded internally.**  Lean does not use an external
   semidirect-product type here.  `P ⋊ F` is represented by `P.Normal` and
   `Subgroup.IsComplement' P F`.  The direct product `⟨a⟩ × ⟨b⟩` inside case
   (3) is represented by generation, commutation, and trivial-intersection
   conditions in `PrimeIndexCase3`.
6. **Conjugation orientation.**  The source uses the standard superscript
   notation `x^y`.  Lean writes the conjugate explicitly as `y * x * y⁻¹`.
   If the source's convention is `x^y = y⁻¹xy`, this is the inverse conjugation
   action; it only replaces the residue exponent by its inverse modulo the
   prime and does not affect the trichotomy.
7. **Universe packaging.**  Lean quantifies over groups in the universe of the
   theorem being assembled.  This suffices for every application in this
   project and does not change the mathematical content for finite groups.

No formalization of Theorem 3.1 is included in Brief 19; this file records only
the located source statement and its relationship to the encoded input.
