# The exact-upper-bound paper (the `7/11` theorem) — extraction and consumption map


> **Status note (2026-12-26, gt-brief-07).** The §5.6 gap list is
> **discharged in full**. Every named gap is machine-checked, unconditional
> (standard axioms only): `hlm711_theorem3` (Theorem 3) and
> `hlm711_theorem1` (Theorem 1, the `7/11` theorem) in
> `lean/PsiQ2/General/HLM711Theorem3.lean` and
> `lean/PsiQ2/General/HLM711Theorem1.lean`; `hlm711_proposition2`
> (attainment) in the same module as Theorem 1;
> `totient_ge_minFac_sub_one_div_maxPrimeFac_mul` (Lemma 2.1) in
> `lean/PsiQ2/General/HLM711Arithmetic.lean`;
> `sylow_normal_of_index_lt_prime` (the parity-free reassembly) and the strict packaging in
> `lean/PsiQ2/General/HLM711Structural.lean`. The costed payoff,
> `thm9Statement_proved : Thm9Statement`, is machine-checked in
> `lean/PsiQ2/General/Thm9Assembly.lean` — the unscoped Theorem-9
> inequality for all finite groups. The extraction's central findings were
> confirmed in implementation: the core is externality-free (no
> conditionalization anywhere), the parity audit is clean, and the residual
> cost was certificate-grade rational arithmetic of the predicted character.
> The note is additive; the extraction below is unchanged.

**gt-brief-06, 2026-12-25. The group-theory track's second living extraction
document, and the first extraction of the post-mission completeness
programme.** This document extracts, at the completeness standard of
`gt_dependencies.md`, the paper

> Marcel Herzog, Patrizia Longobardi, Mercede Maj, *An exact upper bound for
> sums of element orders in non-cyclic finite groups*, Journal of Pure and
> Applied Algebra 222 (7) (2018), 1628–1642.

**Bibliographic data block.** arXiv:1610.03669v1 (12 Oct 2016), 22 pages —
the arXiv pagination is used throughout, per the track's citation convention.
This paper is reference **[12] inside [4]** (HLM arXiv:1901.09662, the
second-maximal paper), the source of "Theorem 1 of [4]" consumed exactly
once in [4]'s Proposition 6 at the `q = 2` exclusion step. Its own internal
reference keys differ again from both [4]'s and [5]'s: its **[1]** is the AAI
paper (Amiri–Jafarian Amiri–Isaacs, *Sums of element orders in finite
groups*, Comm. Algebra 37 (2009), 2978–2980 — the same paper [4]/[5] cite,
yet a third key); its **[6]** is Gorenstein, *Finite groups* (Harper and Row,
1968); its **[7]** is I.N. Herstein, *A remark on finite groups*, Proc. Amer.
Math. Soc. 9 (1958), 255–257; its **[8]** is F. Le Lionnais, *Les nombres
remarquables* (Hermann, 1983) — the reference *through which* the Ramanujan
product is cited, not Ramanujan himself; its **[10]** is D.J.S. Robinson,
*A course in the theory of groups*, 2nd edn. (Springer, 1996); its **[11]**
is R. Shen, G. Chen, C. Wu, *On groups with the second largest value of the
sum of element orders*, Comm. Algebra 43 (6) (2015), 2618–2631 — the
Shen–Chen–Wu paper already known to the track as an orphaned input of [4].
Full reference list verbatim in §6.

**The honesty frame.** Nothing in this document is a new result, a
rediscovery, or evidence toward anything. It is a faithful extraction of a
published paper, made so the track can price what formalizing it costs.
Nothing here is proved: no Lean file is created or modified by this brief.
Every machine-checked-status claim in the reuse inventory was verified
against the codebase at the gt-brief-05 freeze before writing, not recalled
from memory — the binding precedent of the gt-brief-01 review. Page
citations are to the arXiv-v1 pagination; critical statements and proofs
were verified against the rendered pages (the `pdftotext` layer mangles
mathematical glyphs throughout; where the two disagree, the rendered page
governs).

**The two strata, stated up front.** The paper contains two distinct strata,
extracted differently:

1. **The upper-bound core** — Theorem 1 (the `7/11` bound, best possible),
   Proposition 2 (attainment at `C_{2k} × C₂`), Theorem 3 (the strict
   `1/(q−1)` bound), Corollary 4 (the odd-order `1/2` corollary). The paper
   proves **Theorem 3 first** and Theorem 1's proof **consumes Theorem 3**
   (p. 12, l. 165: "Since we are using the result of Theorem 3 for the
   proof of Theorem 1, we shall prove Theorem 3 first") — the proof order is
   load-bearing and any future proof brief inherits it. Extracted line by
   line in §3.
2. **The solvability stratum** — Theorem 6, Corollaries 7–9, Theorem 10
   (consuming the Ramanujan infinite Euler product), Theorem 11. Extracted
   at statement-and-dependency level only in §4 and marked
   **out of formalization scope**.

**Document map.** §1 the contents inventory with page positions; §2 the
preliminaries with the consumption lens; §3 the upper-bound core line by
line, with the strictness accounting and the parity audit; §4 the
solvability stratum at statement level; §5 the consumption map, reuse
inventory, costing, gap list, and scope recommendation; §6 the reference
list verbatim.

---

## 1. Contents inventory

All page citations are arXiv-v1 pages; the printed line numbers in the
margin of the arXiv PDF (multiples of 5) are cited as e.g. "p. 12, l. 165".

| Item | Page | Statement |
|---|---|---|
| Theorem 1 | p. 2 | `G` non-cyclic of order `n` ⇒ `ψ(G) ≤ (7/11)ψ(C_n)` — best possible |
| Proposition 2 | p. 2 | attainment: `n = 4k`, `k` odd ⇒ `ψ(C_{2k} × C₂) = (7/11)ψ(C_n)` |
| Theorem 3 | p. 3 | `G` non-cyclic of order `n`, `q` smallest prime divisor ⇒ `ψ(G) < (1/(q−1))ψ(C_n)` — strict |
| Corollary 4 | p. 3 | odd order ⇒ `ψ(G) < (1/2)ψ(C_n)` |
| Proposition 5 | p. 3 | trivial bound `ψ(G) ≤ (n−1)n/q + 1 < n²/q` |
| Theorem 6 | p. 4 | `ψ(G) ≥ (1/(2(q−1)))ψ(C_n)` ⇒ solvable + trichotomy |
| Corollaries 7–9 | p. 4 | threshold weakenings of Theorem 6 |
| Theorem 10 | p. 5 | `ψ(G) ≥ (3/5)nφ(n)` ⇒ solvable + `G″ ≤ Z(G)` |
| Theorem 11 | p. 5 | `ψ(G) ≥ (1/q)nφ(n)` ⇒ normal cyclic Sylow-`p` or cyclic maximal |
| Lemma 2.1 | p. 6 | `φ(n) ≥ ((q−1)/p)·n` |
| Lemma 2.2 | p. 7 | the semidirect arithmetic, five parts |
| Proposition 2.3 | p. 8 | Herstein: abelian maximal subgroup ⇒ solvable — **external** |
| Proposition 2.4 | p. 8 | cyclic maximal subgroup ⇒ solvable + `G″ ≤ Z(G)` |
| Proposition 2.5 | p. 8 | the small-index dichotomy |
| Proposition 2.6 | p. 9 | the 2-group arithmetic, citing Theorem 5.3.4 of [10] — **external** |
| Proposition 2.7 | p. 9 | the Ramanujan product — **external, analytic** |
| Lemma 2.8 | p. 10 | the `5/6` tail consequence of Proposition 2.7 |
| Lemma 2.9 | p. 11 | the prime-power `ψ` formula and `ψ(C_n) ≥ (2/(p+1))n²` |
| Proposition 2.10 | p. 12 | AAI Corollary B with equality-iff-central |

Proof locations: Theorem 3 at pp. 12–13; Theorem 1 at pp. 13–16; Proposition
2 at p. 16 (two lines); Theorem 6 at pp. 16–18; Theorem 10 at pp. 18–20;
Theorem 11 at p. 20 (five lines).

## 2. The preliminaries, with the consumption lens

The extraction determines for each preliminary exactly which upper-bound-core
proof consumes it — that decides what gets line-by-line treatment. **The
consumption findings, stated up front and verified line by line against the
core proofs in §3:**

* Theorem 3 consumes: Lemma 2.1, Lemma 2.2(5), Lemma 2.9, Proposition 2.10 —
  nothing else.
* Theorem 1 consumes: Lemma 2.9, Proposition 2.10, Lemma 2.2(5), Theorem 3 —
  nothing else.
* Proposition 2 consumes: Lemma 2.9(1) only (two lines).
* **Propositions 2.3, 2.4, 2.5, 2.6, 2.7 and Lemma 2.8 are consumed only by
  the solvability stratum** (Theorems 6, 10, 11) — verified: these names
  appear nowhere in the proofs of Theorems 3, 1 or Proposition 2. Both
  external inputs of the preliminary section (Herstein's theorem, the
  2-group classification of Robinson's Theorem 5.3.4) are thereby
  **out of the upper-bound core entirely** — the external-input question
  the reviewer's inventory could not decide in advance is settled: the
  core is externality-free except for what the project already machine-checks.

### 2.1. Lemma 2.1 — the Euler-totient bound (p. 6) — CORE, new to the project

> **Lemma 2.1.** Let `n` be a positive integer larger than 1, with the
> largest prime divisor `p` and the smallest prime divisor `q`. Then
> `φ(n) ≥ ((q−1)/p)·n`.

Proof structure verbatim: write `n = p₁^{r₁}⋯p_k^{r_k}` with
`p = p₁ > p₂ > ⋯ > p_k = q`, induction on `k`. Base `k = 1`:
`φ(p^r) = ((p−1)/p)·p^r`. Step: with `m = p₂^{r₂}⋯p_k^{r_k}`, the chain

```
φ(n) = φ(p₁^{r₁})·φ(m) ≥ ((p₁−1)/p₁)·p₁^{r₁} · ((p_k−1)/p₂)·m
     ≥ ((p₁−1)/p₁)·((p_k−1)/(p₁−1))·n = ((p_k−1)/p₁)·n = ((q−1)/p)·n
```

*Extraction-integrity note*: the printed chain compresses two moves. The
first inequality is the induction hypothesis on `m` plus the exact prime-power
totient value. The second uses `p₂ ≤ p₁ − 1` (distinct primes with
`p₂ < p₁`, integrality) in the form `(p_k−1)/p₂ ≥ (p_k−1)/(p₁−1)`, after
substituting `p₁^{r₁}·m·(p₁−1)/p₁ = n·(p₁−1)/p₁` and cancelling `p₁−1`.
Elementary; certificate-grade. A proof brief should expect a guided
monotonicity chain of a few lines, nothing more.

Consumption: Theorem 3 (the opening averaging), Theorem 6, Theorem 10,
Theorem 11. **Not** Theorem 1 — whose averaging runs off Lemma 2.9(2)
directly. New to the project: no totient lower bound of this shape exists
in the codebase — verified by inspection of `General/CyclicArithmetic.lean`,
whose `Nat.totient` uses are the exact prime-power values
(`Nat.totient_prime_pow_succ`), never a lower-bound comparison of this form.

### 2.2. Lemma 2.2 — the semidirect arithmetic (p. 7) — CORE, already machine-checked

> **Lemma 2.2.** Let `G = P ⋊ F`, where `P` is a cyclic `p`-group, `F` acts
> on `P` (i.e. `F` is a complement), `|F| > 1`, `(p, |F|) = 1`. Then:
> (1) each element of `F` acts on `P` either trivially or
> fixed-point-freely; (2) for `x ∈ F` of order `m` and `u ∈ P`, the integer
> `m` is the least positive integer with `(ux)^m ∈ P`; (3) if `u ∈ P` and
> `x ∈ C_F(P)`, then `o(ux) = o(u)o(x)`; (4) if `u ∈ P` and
> `x ∈ F ∖ C_F(P)`, then `o(ux) = o(x)`; (5) writing `Z = C_F(P)`:
>
> ```
> ψ(G) = ψ(P)ψ(Z) + |P|ψ(F ∖ Z) < ψ(P)ψ(Z) + |P|ψ(F).
> ```

Part (1) cites **[6], Theorem 5.4.2** (Gorenstein) — the coprime-action fact
that an element acting trivially on `Ω₁(P)` acts trivially on `P`. Part (2):
`(ux)^n = v_n·x^n` for some `v_n ∈ P` (induction in `P` normal), and
`P ∩ F = 1` forces `(ux)^n ∈ P ⟺ m | n`. Part (3): trivial. Part (4): the
commutator squeeze — `(ux)^m ∈ P` by (2), and
`1 = [(ux)^m, ux] = [(ux)^m, x]`; since `x` acts fixed-point-freely by (1),
`(ux)^m = 1`, whence `o(ux) = m = o(x)`. Part (5): by (3) the centralizing
cosets sum as `ψ(PZ) = ψ(P)ψ(Z)` and by (4) the rest sum as
`ψ(G ∖ (PZ)) = |P|ψ(F ∖ Z)` — each non-centralizing complement element `x`
carries exactly `|P|` elements `ux`, all of order `o(x)`. The strictness:
`ψ(F ∖ Z) < ψ(F)` always holds because `1 ∈ Z` contributes a positive term
to the right side — the strict inequality is unconditional; what makes it
*informative* in the core is the non-central case, where `Z` is proper and
the ratio `ψ(Z)/ψ(F)` is bounded away from 1 (§3.3).

**Machine-checked status, verified against the codebase**: the entire
content of Lemma 2.2 is already in the project, machine-checked, in sharper
form:

* `psi_eq_of_prime_power_complement` (`General/CoprimeActions.lean`, l. 680)
  is exactly part (5)'s identity in complement form:
  `psi G = psi P * psi (centralizerIn P F) + card P * Σ_{f ∉ Z} orderOf f`
  — the sum over non-centralizing complement elements *is* the paper's
  `|P|ψ(F ∖ Z)` once the per-element order collapse of (4) is folded in.
* The trivial-or-fixed-point-free dichotomy of (1) is machine-checked as
  `conj_action_fixedPointFree_of_not_mem_centralizerIn` in the same module —
  **the Gorenstein citation never materializes as an external input**: its
  content was discharged inside the project's coprime-actions development in
  the gt-brief-02/03 chain.
* The strict inequality of (5) is *not* a separately packaged
  machine-checked lemma — it is a short consequence of the identity plus
  positivity (the sum over a proper difference omits positive terms);
  priced as a small packaging item in §5, not as mathematics.
* The equality-iff-central refinement is machine-checked separately as
  `psi_le_mul_complement_and_eq_iff_centralizer`
  (`General/CyclicMaximality.lean`, l. 105) — exactly Proposition 2.10's
  content; see §2.10.

No parity hypothesis anywhere in any of these — verified: the statements
quantify over all finite groups with the coprime-complement structure; the
prime `p` may be 2.

### 2.3–2.6. The structural spine (pp. 8–9) — SOLVABILITY-STRATUM EXCLUSIVES

> **Proposition 2.3 (Herstein).** If `G` is a finite group with an abelian
> maximal subgroup, then `G` is solvable.

External literature input: [7], a 1958 three-page paper. Almost certainly
not in mathlib — no maximal-subgroup solvability criteria of this shape
exist there as of the pinned revision.

> **Proposition 2.4.** Let `G` be a finite group with a cyclic maximal
> subgroup `C`. Then `G` is solvable and `G″ ≤ Z(G)`.

Proof: commutator calculus on top of Proposition 2.3 — `G` solvable by 2.3;
if `G′ ≤ C` then `G″ = 1`; otherwise `G = G′C` and `G″ ≤ C` (else
`G = G″C` and `G′ ≤ G″`, contradicting solvability with `G′ ≠ 1`); hence
`G″` cyclic, `G/C_G(G″)` abelian, both `G′` and `C` inside `C_G(G″)`,
yielding `G″ ≤ Z(G)`. Elementary modulo 2.3. **The derived-subgroup index
is two — `G″`, the second derived subgroup** — verified against the rendered
page; `pdftotext` flattens the primes.

> **Proposition 2.5.** If `x ∈ G` has `[G : ⟨x⟩] < 2p` with `p` the largest
> prime divisor of `|G|`, then either (i) `G` has a normal cyclic Sylow
> `p`-subgroup, or (ii) `G` is solvable and `⟨x⟩` is a maximal subgroup of
> index either `p` or `p + 1`.

Proof structure: if `p` divides `[G : ⟨x⟩]`, the bound forces the index to
be exactly `p` and 2.4 closes case (ii); otherwise `⟨x⟩` contains a cyclic
Sylow `p`-subgroup `P`; if `P` non-normal, `⟨x⟩ ≤ N_G(P)` and the count
`[G : N_G(P)] ≡ 1 (mod p)`, `[G : N_G(P)] ≤ [G : ⟨x⟩] < 2p` forces
`[G : N_G(P)] = p + 1`; then `[N_G(P) : ⟨x⟩] < 2p/(p+1) < 2`, hence `= 1`,
so `⟨x⟩ = N_G(P)` is maximal of index `p + 1` and 2.4 closes case (ii) again.
Consumed by Theorems 6, 10, 11 only — **never by the core** (verified line
by line in §3: the core's normality arguments run at the tighter index
bound `< p`, not `< 2p`, and use no maximality conclusion).

> **Proposition 2.6.** (1) A 2-group `G` with a cyclic subgroup of index 4
> satisfies `G″ ≤ Z(G)`. (2) A group `G` of order `2^α·3^β` with a cyclic
> subgroup of index less than 6 satisfies `G″ ≤ Z(G)`.

The proof cites **Theorem 5.3.4 of [10]** (Robinson) — the classification of
finite 2-groups with a cyclic maximal subgroup (abelian, or `|M′| = 2`, or
dihedral/semidihedral/generalized quaternion) — a second external input,
then a commutator computation in the matrix-shaped cases. Consumed by
Theorem 10 only, at the terminal `K` of its prime tower.

**Verdict: Propositions 2.3–2.6 are solvability-stratum exclusives — the
upper-bound core never touches them** (verified against every line of the
§3 core proofs). They are extracted here at statement-plus-sketch level
only; the external-input verdicts are in §5.5.

### 2.7–2.8. The Ramanujan material (pp. 9–10) — THEOREM-10-ONLY, out of scope

> **Proposition 2.7 (Ramanujan).** `∏_{i=1}^∞ (qᵢ²+1)/(qᵢ²−1) = 5/2`, the
> product over all primes `q₁ = 2 < q₂ < ⋯` in increasing order — cited
> through [8], p. 46.

> **Lemma 2.8.** For primes `3 < p₂ < ⋯ < p_s`:
> `∏_{i=2}^s (pᵢ²−1)/(pᵢ²+1) > 5/6`.

Lemma 2.8 is a finite-tail rearrangement of Proposition 2.7. Verified
against the core proofs: neither appears anywhere outside Theorem 10's
proof. Analytic number theory — an infinite Euler product — machine-checked
nowhere in the project and almost certainly nowhere in mathlib in this
exact form. **Out of formalization scope**, confirmed — this is the
paper's analytic stratum, and the consumption analysis of §5.3 shows the
core never comes near it.

### 2.9. Lemma 2.9 — the cyclic arithmetic (p. 11) — CORE, already machine-checked, parity-free

> **Lemma 2.9.** (1) If `P` is cyclic of order `p^r`, then
> `ψ(P) = (p^{2r+1}+1)/(p+1) = (p|P|²+1)/(p+1)`.
> (2) Let `p₁ < ⋯ < p_t = p` be the prime divisors of `n` and `Pᵢ` the
> Sylow `pᵢ`-subgroup of `C_n`. Then
> `ψ(C_n) = ∏ᵢ ψ(Pᵢ) ≥ (2/(p+1))·n²`.

The proof of (2): multiplicativity over the Sylow direct product (the paper
cites Lemma 2.2(3) for it); then per-factor, writing `P = Pᵢ`:
`(pᵢ|P|²+1)/(pᵢ+1) > (pᵢ/(pᵢ+1))·|P|²`; then the telescoping product
`∏ᵢ pᵢ/(pᵢ+1) ≥ p₁/(p+1)` — by induction on `t` using `p_{i+1} ≥ p_i + 1`
in the multiplicative form `p₁·∏ᵢ(pᵢ/(pᵢ+1)) ≥ p₁·p₂/(p+1) ≥ 2/(p+1)⋯`
(the paper prints only the hint "Since `p_{i+1} ≥ p_i + 1` for all `i` and
`p₁ ≥ 2`" and the final line) — closing at
`p₁/(p+1) ≥ 2/(p+1)`. Verified against the rendered page: the final
inequality is exactly `ψ(C_n) ≥ (2/(p+1))n²`.

**Machine-checked status, verified — and the answer to the spec's critical
question**: the project's T1 machinery **covers the `q = 2` case already**,
in sharper form, and is entirely parity-free:

* `psiC_lower` (`General/CyclicArithmetic.lean`, l. 392):
  `(minFac)·n²/(maxPrimeFac+1) ≤ psiC n` for `1 < n` — **no parity
  hypothesis anywhere in the statement or proof** (verified line by line:
  the proof is `psiC_eq_prod_primeFactors`, the per-prime
  `psiC_prime_pow_lower_ratio` at l. 136, the product form of `n²`, and the
  telescoping `minFac_div_maxPrimeFac_succ_le_prod_prime_ratio` at l. 105 —
  the exact telescope the paper compresses, machine-checked in the sharper
  minFac form). At `minFac = 2` this is precisely the paper's
  `(2/(p+1))n²`; the project's form is strictly stronger whenever
  `minFac > 2`.
* `psiC_prime_pow` (l. 19): `(p+1)·psiC(p^a) = p^(2a+1) + 1` — exactly
  part (1), machine-checked for **all** primes including `p = 2` — the
  induction is parity-free.
* ψ-multiplicativity over coprime direct products is machine-checked as
  `psi_prod_of_coprime` (`General/EqualityTools.lean`, l. 82) —
  parity-free.

The gt-brief-01-review lesson applies here in the positive direction: this
is checked against the sources, not memory — parity-freeness is in the
cited lines, not an inference.

### 2.10. Proposition 2.10 — AAI Corollary B (p. 12) — CORE, already machine-checked

> **Proposition 2.10.** If `P` is a cyclic normal Sylow `p`-subgroup of a
> finite group `G`, then `ψ(G) ≤ ψ(P)ψ(G/P)`, with equality if and only if
> `P` is central in `G`.

Machine-checked as `psi_le_mul_complement_and_eq_iff_centralizer`
(`General/CyclicMaximality.lean`, l. 105):
`psi G ≤ psi P * psi F ∧ (psi G = psi P * psi F ↔ centralizerIn P F = ⊤)` —
the complement form; `centralizerIn P F = ⊤` is exactly "`P` central" in the
project's encoding (every complement element centralizes `P`, and `P` is
abelian). No parity hypothesis — verified: the statement quantifies over all
finite groups with the cyclic normal prime-power factor. The
quotient-vs-complement conversion is the project's standard Schur–Zassenhaus
machinery (`Subgroup.exists_right_complement'_of_coprime`), machine-checked
in the gt-brief-03/05 chain, parity-free.

**End of the preliminary extraction.** The core consumables are exactly:
Lemma 2.1 (new, elementary), Lemma 2.2(5) + strictness packaging
(machine-checked in identity form), Lemma 2.9 (machine-checked sharper,
parity-free), Proposition 2.10 (machine-checked, parity-free). Nothing
external touches the core.

---

## 3. The upper-bound core, line by line

The paper proves Theorem 3 first and consumes it inside Theorem 1 (twice —
once at `p = 3`, once implicitly through the induction architecture). The
extraction follows the paper's order. Throughout, `ψ′(G) := ψ(G)/ψ(C_|G|)`
in the project's notation would be `psiRatio G`; the paper works with raw
`ψ` throughout, and so does this extraction.

### 3.1. Theorem 3 (pp. 12–13): the strict `1/(q−1)` bound — the contrapositive form

The paper proves the contrapositive: **if `ψ(G) ≥ (1/(q−1))ψ(C_n)` then
`G = C_n`** (p. 12, l. 166), which is the strict inequality of the statement
by contraposition. Step by step, verified against the rendered pages:

1. **The opening averaging.** "Clearly `ψ(C_n) > nφ(n)`" — the generators
   of `C_n` number `φ(n)` and each contributes `n` — combined with Lemma 2.1
   (`φ(n) ≥ (q−1)n/p`, `p` the largest prime divisor) and the hypothesis:
   `ψ(G) ≥ (1/(q−1))ψ(C_n) > (1/(q−1))·n·((q−1)n/p) = n²/p`. Hence some
   `x ∈ G` has `o(x) > n/p`, i.e. `[G : ⟨x⟩] < p`.
   *Extraction note*: the first inequality is *strict* (`ψ(C_n) > nφ(n)`),
   the second chain nonstrict — the composite `ψ(G) > n²/p` is strict.
   Machine-checked status of the pieces: `ψ(C_n) > nφ(n)` is a
   counting-generators fact — not currently packaged in the project (the
   project never needed the totient direction; priced in §5). Lemma 2.1 is
   §2.1 — new, elementary.
2. **The normality step, parity-free.** `o(x) > n/p` forces `p | o(x)` in
   the following sense: `⟨x⟩` contains a Sylow `p`-subgroup `P` of `G`
   (since `[G : ⟨x⟩] < p` is coprime to `p` as an index divisor count —
   the paper compresses: "and `x` contains a Sylow `p`-subgroup `P` of `G`").
   Then `⟨x⟩ ≤ N_G(P)`, so `[G : N_G(P)] ≤ [G : ⟨x⟩] < p`; the Sylow count
   `[G : N_G(P)] ≡ 1 (mod p)` then forces `[G : N_G(P)] = 1` — the only
   positive integer `< p` congruent to `1 mod p` is `1`. Hence `P ⊲ G`,
   cyclic. **No parity hypothesis anywhere**: the argument works at `p = 2`
   as well — a fact that matters because Theorem 3 applies to even-order
   groups. Compare §5.4: the project's nearest machine
   (`sylow_normal_of_le_zpowers_small_index`) carries `¬ 2 ∣ |G|` as a
   hypothesis, but only because it works at the looser bound `< 2r`, where
   the survivor `[G : N] = r + 1` must be excluded by parity. At the
   paper's tighter bound `< p` there is no survivor to exclude: the
   machine-checked pieces (`Sylow.card_eq_index_normalizer`,
   `card_sylow_modEq_one`, `le_normalizer_of_le_of_isCyclic`,
   `Subgroup.normalizer_eq_top_iff`, all in the project's
   `SylowSmallIndex.lean` development) reassemble into the parity-free
   variant without new mathematics.
3. **The descent.** Proposition 2.10 with `|P| = p^r`:
   `ψ(P)ψ(G/P) ≥ ψ(G) ≥ (1/(q−1))ψ(C_n) = (1/(q−1))ψ(C_{p^r})ψ(C_{n/p^r})`
   — the last equality by coprime multiplicativity of `ψ` on cyclic groups
   (Lemma 2.2(3) as cited, machine-checked as `psi_prod_of_coprime`).
   Cancelling `ψ(P) = ψ(C_{p^r})` (strictly positive):
   `ψ(G/P) ≥ (1/(q−1))ψ(C_{n/p^r})`. *Cancellation note*: the inequality is
   nonstrict here — the strictness bookkeeping lives in step 1 and step 5.
4. **The induction on the number `k` of distinct prime divisors.** If
   `k = 1` then `n = p^r` and `o(x) > n/p` forces `o(x) = n` (element orders
   in a `p`-group divide `n`, and the only power of `p` strictly above
   `n/p` is `n` itself) — `G` cyclic, done. Otherwise `|G/P|` has `k − 1`
   prime divisors, the hypothesis descends by step 3, induction gives `G/P`
   cyclic, so `G = P ⋊ F` with `F ≅ G/P` cyclic, `F ≠ 1`, both cyclic of
   coprime orders — and `ψ(C_n) = ψ(P)ψ(F)`.
   *Extraction note*: the induction is on `k`, not on `n` — a structurally
   simpler induction than Theorem 1's (which is on `p`). The quotient
   inherits the *same* `q` as smallest prime divisor — since `P` is the
   Sylow subgroup at the *largest* prime, removing it cannot remove the
   smallest prime (here `k > 1` does the work: `n/p^r` still has `q`).
5. **The endgame.** If `C_F(P) = F` then `G = P × F` is cyclic (coprime
   cyclic direct product) — contradiction with the non-cyclicity of the
   contrapositive framing, resp. the conclusion of the theorem. Otherwise
   `Z := C_F(P) < F` and Lemma 2.2(5) gives the **strict** estimate
   `ψ(G) < ψ(C_n)·(ψ(Z)/ψ(F) + |P|/ψ(P))`. Two independent bounds:
   - `|P|/ψ(P) = |P|(p+1)/(p|P|²+1) < (p+1)/(p|P|) ≤ (p+1)/p² < (p+1)/(p²−1) = 1/(p−1) ≤ 1/q`
     — every step verified against the rendered page: the first `<` drops
     the `+1` in the denominator; the `≤` uses `|P| ≥ p`; the second `<`
     enlarges the denominator's divisor; the algebra
     `(p+1)/(p²−1) = 1/(p−1)`; the final `≤` uses `q ≤ p − 1` (distinct
     primes, `q < p`, integrality — valid because `k > 1` guarantees
     `q ≠ p`). Net: **strict** `< 1/q` (the chain composes a `<` with
     `≤`s).
   - `ψ(Z)/ψ(F)`: `Z` cyclic (subgroup of cyclic `F`); `ψ` multiplicative
     over the Sylow product on both sides; since `Z < F`, some Sylow
     `r`-subgroup `R_Z` of `Z` is properly contained in the Sylow
     `r`-subgroup `R_F` of `F`, `|R_F| = r^s`, so `|R_Z| ≤ r^{s−1}` and
     `ψ(Z)/ψ(F) ≤ ψ(R_Z)/ψ(R_F) ≤ (r^{2s−1}+1)/(r^{2s+1}+1)` — the first
     `≤` because every other Sylow ratio factor is at most 1 and positive
     (the product is bounded by any single factor); the second by the
     prime-power formula, monotonic in the exponent. Then, "since `r ≥ q`
     and `s ≥ 1`": `(r^{2s−1}+1)/(r^{2s+1}+1) < 1/(q(q−1))` — the paper
     asserts this without proof; the mechanism, reconstructed: cross-multiply
     to `q(q−1)(r^{2s−1}+1) < r^{2s+1}+1`, then note `q(q−1) ≤ r(r−1)`
     (since `r ≥ q` and both factors increase), so it suffices that
     `r(r−1)(r^{2s−1}+1) < r^{2s+1} + 1`. The exact expansion does the
     work: `(r−1)r^{2s} = r^{2s+1} − r^{2s}` identically, so
     `r(r−1)(r^{2s−1}+1) = (r−1)r^{2s} + r(r−1) = r^{2s+1} − r^{2s} + r² − r`,
     and the comparison against `r^{2s+1} + 1` reduces (cancelling the
     shared `r^{2s+1}`) to `r² − r < r^{2s} + 1` — immediate since
     `r² − r < r² ≤ r^{2s} + 1` for `s ≥ 1` (as `2s ≥ 2`). A positive-term
     domination; no summing of strict pieces is needed.
     *(Correction, gt-brief-07 Step 0: an earlier version of this
     reconstruction justified the final step as "a strict-plus-strict sum"
     of `(r−1)r^{2s} < r^{2s+1}` and `r(r−1) < r² ≤ r^{2s+1}` — that does
     not close as written, since the sum bounds only by `2r^{2s+1}`. The
     exact-expansion mechanism above replaces it; the assessment of the
     integrity note below — elementary but not trivial — stands.)*
     *Extraction-integrity note: this is the one place in the core where
     the paper elides a non-immediate arithmetic step entirely — it is
     elementary but not trivial, and a proof brief should expect a guided
     polynomial comparison of a few lines.*
6. **The contradiction.** `ψ(G) < ψ(C_n)(1/(q(q−1)) + 1/q) = ψ(C_n)·(1/(q−1))`
   — the exact arithmetic `1/(q(q−1)) + 1/q = 1/(q−1)` — contradicting the
   hypothesis `ψ(G) ≥ (1/(q−1))ψ(C_n)`. ∎

**Strictness accounting, Theorem 3** (load-bearing for any proof brief):
the final strict inequality inherits its strictness *entirely* from Lemma
2.2(5); the `ψ(Z)/ψ(F)` bound is strict in the paper's chain but only
nonstrictness is needed for the contradiction; the `|P|/ψ(P)` bound is
strict. No step uses parity. At `q = 2` the statement degenerates to
`ψ(G) < ψ(C_n)` since `1/(q−1) = 1` — still meaningful (non-cyclic groups
have strictly smaller `ψ` than the cyclic group of the same order) but
elementary, since element orders in a non-cyclic group are proper divisors
of `n`. The uniform proof covers `q = 2` without modification. *This observation matters for §5: Theorem 3
is a uniform-in-`q` statement including `q = 2`.*

### 3.2. Corollary 4: the odd-order `1/2` bound

One line (p. 3): odd order ⇒ `q ≥ 3` ⇒ `1/(q−1) ≤ 1/2`, apply Theorem 3.
Machine-checked status: trivially assembled once Theorem 3 exists. **Note
the comparison with the project's frozen chain**: the project's Theorem A
machinery gives `ψ′(G) ≤ f(q)` at odd order, and `f(3) = 121/521 ≈ 0.232`
— much stronger than `1/2` — the project never needs Corollary 4. It is
extracted here for completeness only; the consumption map of §5 does not
price it.

### 3.3. Theorem 1 (pp. 13–16): the `7/11` bound — contrapositive induction on `p`

The paper proves: there is **no** non-cyclic `G` of order `n` with
`ψ(G) > (7/11)ψ(C_n)` — by induction on the largest prime divisor `p` of
`n`. The opening (p. 13): assume `G` non-cyclic of order `n` with
`ψ(G) > (7/11)ψ(C_n)`. By Lemma 2.9(2), `ψ(C_n) ≥ (2/(p+1))n²`, so
`ψ(G) > (7/11)(2/(p+1))n² = (14/(11(p+1)))n²`; averaging yields `x` with
`o(x) > (14/(11(p+1)))n`, hence

```
[G : ⟨x⟩] < 11(p+1)/14.
```

Then three cases on `p`.

**Case `p = 2`** (p. 14). `G` a 2-group, `[G : ⟨x⟩] < 33/14`, so
`[G : ⟨x⟩] = 2` (the index is a power of 2 strictly below 2.36), `n ≥ 4`
(non-cyclic 2-group with a cyclic index-2 subgroup needs `n ≥ 4`; also
`n² ≥ 16` is used). The split estimate: elements of `⟨x⟩` contribute at
most `ψ(C_{n/2})`; the `n/2` outside elements each have order `≤ n/2`
(orders in a 2-group divide `n`; since `G` is non-cyclic no element has
order `n`, so all orders are proper divisors of the 2-power `n`, hence
`≤ n/2`); hence

```
ψ(G) ≤ ψ(C_{n/2}) + (n/2)² = (2(n/2)²+1)/3 + n²/4 = (5/12)n² + 1/3
     < (7/11)·(2n²+1)/3 = (7/11)ψ(C_n)
```

— the penultimate step using Lemma 2.9(1) at `p = 2` twice
(`ψ(C_m) = (2m²+1)/3` for `m` a power of 2), and the final inequality a
rational certificate at `n² ≥ 16`: `(5/12)n² + 1/3 < (7/11)(2n²+1)/3`
— the paper does not print the comparison arithmetic; the honest
certificate:
`14/33 − 5/12 = (56−55)/132 = 1/132`, so LHS − RHS of the main terms is
`n²/132 ≥ 16/132 = 4/33`, while the constants differ by
`7/33 − 1/3 = 7/33 − 11/33 = −4/33` — exactly cancelling — so the
inequality reduces to `n²/132 > 4/33 ⟺ n² > 16`. At `n² = 16` the two
sides exactly balance — so the inequality is *strict* exactly when
`n > 4`. *Extraction-integrity note: the case
`n = 4` — a non-cyclic group of order 4 with an index-2 cyclic subgroup,
i.e. `C₂ × C₂` — must therefore be handled separately or the strictness
rechecked: the paper writes "`n ≥ 4` and `n² ≥ 16`" and chains through —
the marginal case deserves care in a proof brief: at `n = 4` the only
non-cyclic group is `C₂ × C₂`, where `ψ(C₂×C₂) = 1+2+2+2 = 7` while
`(7/11)ψ(C₄) = (7/11)·11 = 7` — equality, exactly as Proposition 2
requires. Since the proof-by-contradiction opens with the *strict*
assumption `ψ(G) > (7/11)ψ(C_n)`, the boundary `n = 4` is excluded by the
hypothesis itself (`7 > 7` is false); and inside the certificate the
strictness propagates because `n² > 16` when `n ≥ 8`. The equality-boundary
bookkeeping must be exact in the formalization.
This is exactly the kind of boundary bookkeeping the gt-brief-05
certificates teach.*

**Case `p = 3`** (pp. 14–15). `[G : ⟨x⟩] < 44/14 = 22/7`, so
`[G : ⟨x⟩] ≤ 3`. If `G` is a 3-group, **Theorem 3 is consumed**:
`ψ(G) < (1/2)ψ(C_n) < (7/11)ψ(C_n)` — the first `<` is Theorem 3 at
`q = 3`, the second the numeral comparison — contradiction. Otherwise
`n = 2^a·3^b` with `a, b ≥ 1` — the paper: "we may assume that
`n = 2^a 3^b` for some positive integers `a` and `b`" — positive because
`p = 3` being the largest prime divisor forces `3 | n`, and not being a
3-group forces another prime divisor, which must be 2 since 2 and 3 are
the only primes `≤ 3`. The index satisfies `[G:⟨x⟩] ∈ {2, 3}` — it is an
integer `< 22/7 < 4`, hence `≤ 3`, and it exceeds 1 since `G` is
non-cyclic — and the two possibilities demand separate certificates. Preparation, printed verbatim on p. 14:

```
(7/11)ψ(C_n) = (7/11)ψ(C_{2^a})ψ(C_{3^b}) = (7/11)·((2^{2a+1}+1)/3)·((3^{2b+1}+1)/4)
             = (7/22)·2^{2a}3^{2b} + (7/66)·2^{2a} + (7/44)·3^{2b} + 7/132
```

— the exact expansion of the target, certificate input.

**Subcase `[G : ⟨x⟩] = 2`.** `⟨x⟩` contains a cyclic Sylow 3-subgroup `P`
of `G` (the index 2 is coprime to 3), and `x ∈ C_G(P)` since `P ≤ ⟨x⟩`
and `⟨x⟩` is abelian. The paper then asserts "since `x ∈ C_G(P)`, it
follows that `P` is normal in `G`" — compressed; the mechanism:
`⟨x⟩ ≤ C_G(P) ≤ N_G(P)` gives `n_3 = [G : N_G(P)] ∈ {1, 2}` (dividing
`[G : ⟨x⟩] = 2`), and the Sylow count `n_3 ≡ 1 (mod 3)` forces
`n_3 = 1` — again parity-free by the tighter count. **If** some `y ∈ G ∖ ⟨x⟩` also has index 2, then
likewise `y ∈ C_G(P)`, and `G = ⟨x, y⟩` generated by centralizers forces
`P ≤ Z(G)`; then `G = P × Q` with `Q` a non-cyclic Sylow 2-subgroup, and
**the `p = 2` case is consumed** on `Q`:
`ψ(G) = ψ(P)ψ(Q) ≤ ψ(P)·(7/11)ψ(C_{|Q|}) = (7/11)ψ(C_n)` — wait — the
consumption is the *bound* form of the `p = 2` case, and equality-strictness
matters again — contradiction with the strict `>` hypothesis. **Otherwise**
every `y ∈ G ∖ ⟨x⟩` has `o(y) ≤ n/3` (orders divide `n`; the divisors of
`n` below `n/2` are at most `n/3`; and `o(y) ≠ n` since `G` non-cyclic,
`o(y) ≠ n/2` because — careful — an element of order exactly `n/2` would
generate an index-2 cyclic subgroup, the excluded case) — the final
certificate (p. 15, transcribed verbatim from the rendered page):

```
ψ(G) ≤ ψ(C_{n/2}) + (n/2)(n/3) = ψ(C_{2^{a−1}})ψ(C_{3^b}) + n²/6
     = ((2^{2a−1}+1)/3)((3^{2b+1}+1)/4) + n²/6
     = (1/6)(3/4)2^{2a}3^{2b} + (1/24)2^{2a} + (1/4)3^{2b} + 1/12 + (1/6)2^{2a}3^{2b}
     = (7/24)2^{2a}3^{2b} + (1/24)2^{2a} + (1/4)3^{2b} + 1/12
     = (7/22)2^{2a}3^{2b} + (7/66)2^{2a} + (7/44)3^{2b} + 7/132
       + (7/24 − 7/22)2^{2a}3^{2b} + (1/24 − 7/66)2^{2a} + (1/4 − 7/44)3^{2b} + (1/12 − 7/132)
     < (7/11)ψ(C_n) − (7/264)2^{2a}3^{2b} + (1/11)3^{2b} + 4/132
     ≤ (7/11)ψ(C_n) − (7/66)3^{2b} + (6/66)3^{2b} + 2/66 < (7/11)ψ(C_n)
```

*Extraction notes*: (i) the splitting `ψ(C_{n/2}) = ψ(C_{2^{a−1}})ψ(C_{3^b})`
uses `a ≥ 1` essentially — the `2^{a−1}` exponent must be a natural —
the printed `(2^{2a−1}+1)` numerator is the `2·(2^{a−1})²+1` shape of
Lemma 2.9(1) at `p = 2`; (ii) the error-term comparisons
(`(7/24−7/22) = 7/264` negative-signed as `−(7/264)·…` in the bound, then
absorbing `+2^{2a}` terms against `3^{2b}` terms via `2^{2a}3^{2b} ≥ …`) —
the paper compresses two absorptions; each is a positive-term domination,
certificate-grade, verified against the rendered page; (iii) the final
`<` uses `b ≥ 1` (so `3^{2b} ≥ 9`) — the printed chain is correct.

**Subcase `[G : ⟨x⟩] = 3`.** Now *every* `y ∈ G` has `o(y) ≤ n/3` (the
maximal order is `≤ n/3`: no element of order `n` or `n/2` — the index-2
exclusion from the previous subcase carries over — "by the previous
arguments we may assume that no element of `G` is of order `n/2`"). Elements
inside `⟨x⟩` (cyclic of order `n/3`) contribute `≤ ψ(C_{n/3}) = ψ(C_{2^a})ψ(C_{3^{b−1}})`
— using `b ≥ 1` essentially — and the `2n/3` outside elements contribute
`≤ (2n/3)(n/3) = 2n²/9`:

```
ψ(G) ≤ ψ(C_{2^a})ψ(C_{3^{b−1}}) + 2n²/9
     = ((2^{2a+1}+1)/3)((3^{2b−1}+1)/4) + (2/9)2^{2a}3^{2b}
     = (1/18)2^{2a}3^{2b} + (1/6)2^{2a} + (1/36)3^{2b} + 1/12 + (2/9)2^{2a}3^{2b}
     = (5/18)2^{2a}3^{2b} + (1/6)2^{2a} + (1/36)3^{2b} + 1/12
     = [target expansion] + (5/18 − 7/22)2^{2a}3^{2b} + (1/6 − 7/66)2^{2a} + (1/36 − 7/44)3^{2b} + (1/12 − 7/132)
     < (7/11)ψ(C_n) − (4/99)2^{2a}3^{2b} + (2/33)2^{2a} + 1/33
     ≤ (7/11)ψ(C_n) − (36/99)2^{2a} + (6/99)2^{2a} + 1/33 < (7/11)ψ(C_n)
```

—the absorption `(4/99)2^{2a}3^{2b} ≥ (4/99)·9·2^{2a} = (36/99)2^{2a}` uses
`b ≥ 1`; the final numeral comparison is exact. Verified against the
rendered page: correct as printed.

**Case `p > 3`** (pp. 15–16). `11(p+1)/14 ≤ p` for `p ≥ 5` (the paper writes
`≤`; strictly it is `<` for `p ≥ 5`), so `[G : ⟨x⟩] < p` and **exactly the
Theorem-3 machinery replays**: `⟨x⟩` contains a cyclic Sylow `P`,
`⟨x⟩ ≤ N_G(P)`, the Sylow count forces `P ⊲ G` — the paper compresses
identically ("Since `⟨x⟩ ≤ N_G(P)`, it follows that `P` is a cyclic normal
subgroup of `G`") — parity-free as before. Proposition 2.10:
`ψ(P)ψ(G/P) ≥ ψ(G) > (7/11)ψ(C_{p^r})ψ(C_{n/p^r})`; cancel `ψ(P)`:
`ψ(G/P) > (7/11)ψ(C_{n/p^r})`. The maximal prime of `n/p^r` is `< p`, so
the induction hypothesis (on `p`) applies to `G/P`: since its ratio
strictly exceeds `7/11`, `G/P` **must be cyclic** — the induction is the
contrapositive form throughout. Then `G = P ⋊ F` as in Theorem 3's step 4,
`ψ(C_n) = ψ(P)ψ(F)`. If `C_F(P) = F` then `G` cyclic — contradiction.
Else `Z < F` and Lemma 2.2(5) again:

```
ψ(G) < ψ(C_n)(ψ(Z)/ψ(F) + |P|/ψ(P))
```

with the two bounds, verbatim from the rendered page 16:
- `|P|/ψ(P) = |P|(p+1)/(p|P|²+1) < (p+1)/(p|P|) ≤ (p+1)/p² ≤ 6/25 < 1/4`
  — the `6/25` evaluated at `p = 5` (`(p+1)/p²` decreasing in `p`).
- `ψ(Z)/ψ(F) ≤ (r^{2(s−1)+1}+1)/(r^{2s+1}+1) ≤ 1/(r+1) ≤ 1/3` — the middle
  inequality "equivalent to `1 ≤ r^{2s−2}(r²−r−1)`" (verbatim hint, verified:
  `r^{2s+1}+1 − (r+1)(r^{2s−1}+1) = r^{2s+1} − r^{2s} − r^{2s−1} − r = r·(r^{2s−2}(r²−r−1) − 1)`,
  so the cross-multiplied inequality is exactly `r^{2s−2}(r²−r−1) ≥ 1` —
  true since `r ≥ 2`, `s ≥ 1` give `r²−r−1 ≥ 1` and `r^{2s−2} ≥ 1`); the
  final `≤ 1/3` at `r ≥ 2`.
- Assembly: `ψ(G) < ψ(C_n)(1/3 + 1/4) = (7/12)ψ(C_n) < (7/11)ψ(C_n)` —
  `7/12 < 7/11` by `12 > 11`. ∎

**Strictness accounting, Theorem 1**: the endgame's outer `<` is Lemma
2.2(5)'s strictness; the inner bounds are nonstrict (the `1/3`, `1/4`
dominations) — no strictness propagation needed inside the assembly, unlike
Theorem 3. The `p = 2`/`p = 3` certificates are strict inequalities of
rationals once the boundary cases (`n = 4` equality!) are handled exactly.
No step uses parity: the `p = 2` case *is* the even case, and the whole
theorem is parity-uniform — this is precisely why it is the `q = 2`
consumption source for the mission, and why the odd-order machinery of the
frozen track cannot substitute for it.

### 3.4. Proposition 2 (p. 16): attainment — two lines

```
ψ(C_n) = ψ(C_{4k}) = ψ(C₄)ψ(C_k) = ((2·4²+1)/(2+1))·ψ(C_k) = 11·ψ(C_k)
```

(the printed compressed form reads `(32+1)/(2+1)` — i.e.
`ψ(C₄) = (2·4²+1)/(2+1) = 33/3 = 11`) — so
`ψ(C_n) = 11·ψ(C_k)` (coprime split `(4, k) = 1` since `k` odd); and
`C_{2k} × C₂ ≅ C_k × C₂ × C₂` (since `(k, 2) = 1` the 2-part splits), so
`ψ(C_{2k}×C₂) = ψ(C_k)·ψ(C₂×C₂) = 7·ψ(C_k)` — `ψ(C₂×C₂) = 1+2+2+2 = 7` —
the ratio `7/11`. Machine-checked status: `psi_prod_of_coprime` covers the
multiplicativity; the numerals `ψ(C₄) = 11`, `ψ(C₂×C₂) = 7` are
computation-grade — the project has `psiC` evaluable by `decide`/`norm_num`
at concrete values. Note `ψ(C₂×C₂)` is *not* a `psiC` value — it needs the
ψ-of-direct-product machinery on a non-cyclic group — small but real;
priced in §5.

**Attainment-only caveat, per the spec**: Proposition 2 exhibits groups
attaining `7/11`; it does **not** classify the extremal groups. The intro's
"see also [11]" is a cross-reference to Shen–Chen–Wu's second-maximal
computations, not a classification theorem of this paper. No future brief
may claim an equality classification from this source — the equality
content of the `7/11` theorem is exactly the one family
`C_{2k} × C₂`, nothing more.

---

## 4. The solvability stratum, at statement level — out of formalization scope

All statements verbatim from the rendered pages; `G″` is the second derived
subgroup throughout (verified — `pdftotext` flattens the primes).

> **Theorem 6** (p. 4). Let `G` be a finite group of order `n`, `q` and `p`
> the smallest and largest prime divisors of `n`, and suppose
> `ψ(G) ≥ (1/(2(q−1)))ψ(C_n)`. Then `G` is solvable, the Sylow
> `p`-subgroups of `G` contain a cyclic subgroup of index `p`, and one of:
> (i) the Sylow `p`-subgroup `P` is cyclic and normal in `G`;
> (ii) the Sylow `q`-subgroups are cyclic, `G` is `q`-nilpotent and
> `G″ ≤ Z(G)`;
> (iii) the Sylow `p`-subgroups are cyclic, `G` is `p`-nilpotent and
> `G″ ≤ Z(G)`.

> **Corollary 7** (p. 4). The conclusions hold if `ψ(G) ≥ (1/q)ψ(C_n)`.
> Proof: `q ≤ 2(q−1)`.
> **Corollary 8** (p. 4). The conclusions hold for `G` of odd order with
> `ψ(G) ≥ (1/(q+1))ψ(C_n)`. Proof: `q + 1 ≤ 2(q−1)` at `q ≥ 3`.
> **Corollary 9** (p. 4). If `G` is non-solvable or a Sylow `p`-subgroup
> contains no cyclic subgroup of index `p`, then
> `ψ(G) < (1/(2(q−1)))ψ(C_n) ≤ (1/q)ψ(C_n)`.

> **Theorem 10** (p. 5). If `ψ(G) ≥ (3/5)nφ(n)` then `G` is solvable and
> `G″ ≤ Z(G)`. Sharpness context printed with the statement:
> `ψ(C₂×C₂×C₂) = 15 < (3/5)·8·4` (the condition is not necessary), and
> `ψ(A₅) = 211 > (1/5)nφ(n) = 192` at `n = 60` — the simple group `A₅`
> beats the `1/5` threshold, marking the boundary the `3/5` constant sits
> above.

> **Theorem 11** (p. 5). If `ψ(G) ≥ (1/q)nφ(n)` then either `G` has a
> normal cyclic Sylow `p`-subgroup or it is solvable with a cyclic maximal
> subgroup of index either `p` or `p + 1`.

**Dependency detail** (enough that a future decision is informed; no
line-by-line extraction):

* **Theorem 6** (proof pp. 17–18): Lemma 2.1 + averaging give `[G : ⟨x⟩] < 2p`;
  solvability first by induction on the number of primes — the index-`p`
  case through Proposition 2.4 (hence Herstein), the non-normal case
  through `[G : N_G(P)] = p + 1`, `[N_G(P) : ⟨x⟩] < 2p/(p+1) < 2` forcing
  `N_G(P) = ⟨x⟩` cyclic maximal, again 2.4. Then Proposition 2.5 gives the
  trichotomy skeleton; case (ii) cites **"Theorem 10.1.9 in [5]"** for the
  `q`-nilpotence of groups with cyclic Sylow `q`-subgroups at the smallest
  prime — *extraction anomaly, recorded honestly*: internal [5] is the
  Jafarian Amiri–Amiri JPAA 2014 article, whose theorems are not numbered
  in chapter-decimal style; a reference of the form "Theorem 10.1.9" is
  textbook numbering, and the standard source is Robinson [10], whose
  10.1.9 is exactly this smallest-prime cyclicity-nilpotence theorem.
  Almost certainly a bibliographic slip for [10]; either way it is an
  external input, and the theorem itself (cyclic Sylow at the smallest
  prime ⟹ nilpotent complement exists) is classical. Case (iii) closes
  through `N_G(P) = C_G(P)` and **Burnside's `p`-nilpotence theorem** —
  machine-checked nowhere in the project, though mathlib has the normal
  complement machinery in parts.
* **Corollaries 7–9**: numeral comparisons only.
* **Theorem 10** (proof pp. 18–20): Lemma 2.1 + averaging + Proposition 2.5
  iterated through a tower `G = P₁ ⋊ (P₂ ⋊ (⋯ (P_t ⋊ K)))` of normal
  cyclic Sylow subgroups at decreasing primes `p₁ > p₂ > ⋯ > p_t > 3`,
  with the multiplicative error control
  `∏ (pᵢ²−1)/(pᵢ²+1) > 5/6` — **exactly the Ramanujan stratum** (Lemma 2.8,
  hence Proposition 2.7, hence the infinite Euler product `= 5/2` cited
  through Le Lionnais [8]). The terminal `K` is a `(2,3)`-group handled by
  Propositions 2.4 and 2.6 — hence Herstein and the Robinson 2-group
  classification both enter here. The final centrality induction closes
  `G″ ≤ Z(G)` through the nested semidirect structure (the printed chain:
  `G' = H'[P₁, H]` with `H″ ≤ Z(H)` inductively and `[P₁, H] ≤ C_G(P₁)`
  since `P₁` is cyclic, both factors central).
* **Theorem 11** (proof p. 20, five lines): Lemma 2.1 + averaging +
  Proposition 2.5 directly — `[G : ⟨x⟩] < (q/(q−1))p ≤ 2p` since
  `q/(q−1) ≤ 2`.

**Why this stratum is orphaned for the project** — one honest paragraph:
nothing in the mission or the completeness programme consumes any of it
(the `7/11` core does not touch it, as verified line by line in §3); its
external inputs are the heaviest in the paper (Herstein's 1958 theorem, the
Robinson 2-group classification, Burnside's normal-complement theorem,
and — worst of all — an analytic infinite Euler product with no
finite-certificate reduction anywhere in the literature chain the paper
uses); and the results themselves are solvability criteria, a different
mathematical genre from the ψ-extremal bounds the project formalizes. The
Ramanujan product alone would be an analytic-number-theory formalization
project larger than the entire upper-bound core. **Marked out of
formalization scope, permanently unless the project's scope changes.**

---

## 5. The consumption map, reuse inventory, costing, and gap list

### 5.1. The consumption driver, typed

The unscoped statement exists verbatim in `General/Statements.lean` (l. 46):

```
def Thm9Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    psiRatio H ≤ hlmF ((Fintype.card H).minFac : ℚ)
```

— **no parity hypothesis**: the inequality of [4]'s Theorem 9 claimed for
*all* finite groups. This is what [4]'s Proposition 6 needs at the `q = 2`
exclusion step, and it is currently unproved in the project — the mission
proved only `Thm9StatementOdd` (the odd-order form, frozen as
`thm9StatementOdd_proved`).

**The assembly arithmetic, verified against the code**: `hlmF` is defined
at `General/CyclicArithmetic.lean` l. 597 as
`hlmF x = (x⁴ + x³ − x² + 1)/(x⁵ + 1)`. At `x = 2`:
`(16 + 8 − 4 + 1)/(32 + 1) = 21/33 = 7/11` — **exactly** the `7/11` of
Theorem 1. So the unscoped statement decomposes:

* `minFac = 2` (even order): `hlmF 2 = 7/11`, and the required bound
  `psiRatio H ≤ 7/11` is **exactly Theorem 1** of this paper, restated in
  ratio form — since `psiRatio H = psi H / psiC n`, the paper's
  `ψ(G) ≤ (7/11)ψ(C_n)` is the project inequality verbatim. One
  `norm_num`-grade certificate (`hlmF_two : hlmF 2 = 7/11`) plus the
  rewrite.
* `minFac` odd (odd order): `thm9StatementOdd_proved`, machine-checked,
  frozen at `gt-brief-02` — applies verbatim.

The case split `2 ∣ n ∨ ¬ 2 ∣ n` is exhaustive and decidable, and
`minFac n = 2` exactly when `2 ∣ n` for `n ≥ 2`; the small orders are no
exception because a non-cyclic `H` has `n ≥ 4`, so `minFac` is
well-defined throughout. The assembly is therefore:

**Target, paper-level scoping only** (no Lean registration here):
with `Hlm711Statement : Prop` defined as
`∀ {H} [Group H] [Fintype H], ¬ IsCyclic H → psiRatio H ≤ 7/11`
(Theorem 1 in ratio form), the unscoped `Thm9Statement` is
`minFac`-case-split assembly: even case `hlmF_two ▸ hlm711`, odd case
`thm9StatementOdd_proved`. Priced at roughly 30–80 lines of glue *after*
the `7/11` theorem exists — the gt-brief-04 assembly analogue (106 lines
for a harder decomposition) is the calibration. **This is the entire point
of formalizing the paper**: the unscoped `Thm9Statement` is the mission's
only known incomplete honesty surface, and this paper is exactly its
missing input.

### 5.2. The reuse inventory — machine-checked status, verified against the codebase

Every entry verified by direct inspection at the gt-brief-05 freeze, not
memory. "MC" = machine-checked and frozen.

| Core ingredient | Status | Location / gap |
|---|---|---|
| ψ-multiplicativity over coprime direct products | **MC, parity-free** | `psi_prod_of_coprime`, `General/EqualityTools.lean` l. 82 |
| Prime-power ψ formula `(p+1)ψ(C_{p^a}) = p^{2a+1}+1` | **MC, all primes incl. 2** | `psiC_prime_pow`, `CyclicArithmetic.lean` l. 19 |
| `ψ(C_n) ≥ (2/(p+1))n²` (Lemma 2.9(2)) | **MC sharper, parity-free** — `minFac·n²/(maxPrimeFac+1) ≤ psiC n` | `psiC_lower`, `CyclicArithmetic.lean` l. 392 |
| The telescoping `∏ pᵢ/(pᵢ+1) ≥ …` | **MC, sharper minFac form** | `minFac_div_maxPrimeFac_succ_le_prod_prime_ratio`, l. 105 |
| AAI Corollary B with equality-iff-central (Prop. 2.10) | **MC, parity-free** | `psi_le_mul_complement_and_eq_iff_centralizer`, `CyclicMaximality.lean` l. 105 |
| Lemma 2.2(5)'s exact identity | **MC, parity-free** | `psi_eq_of_prime_power_complement`, `CoprimeActions.lean` l. 680 |
| Lemma 2.2(1) trivial-or-fixed-point-free dichotomy | **MC** — the Gorenstein input already discharged internally | `conj_action_fixedPointFree_of_not_mem_centralizerIn` |
| Lemma 2.2(5)'s *strict* packaging `ψ(G) < ψ(P)ψ(Z) + |P|ψ(F)` | **gap — packaging only**: strictness is positivity over a proper difference on top of the MC identity | small lemma, est. 30–60 lines |
| Schur–Zassenhaus complement extraction | **MC, parity-free** | `Subgroup.exists_right_complement'_of_coprime` usage chain, gt-brief-03/05 |
| The Sylow normality argument at index `< p` | **gap — reassembly, not new mathematics**: all pieces MC (`Sylow.card_eq_index_normalizer`, `card_sylow_modEq_one`, `le_normalizer_of_le_of_isCyclic`, `normalizer_eq_top_iff`) but the packaged machine `sylow_normal_of_le_zpowers_small_index` has the wrong shape (`< 2r` bound, oddness hypothesis — see §5.4) | est. 40–80 lines |
| `ψ(C_n) > nφ(n)` (counting generators) | **gap — new, elementary** | small, est. 20–40 lines |
| Lemma 2.1 (`φ(n) ≥ ((q−1)/p)n`) | **gap — new, elementary** | induction on prime divisors, est. 80–150 lines |
| The `p = 2`/`p = 3` rational certificates | **gap — new, certificate-grade** | exactly the gt-brief-05 certificate character, est. 150–300 lines |
| The `1/(r+1)` and `1/(q(q−1))` polynomial bounds | **gap — new, certificate-grade** | §3.1 step 5, §3.3 — est. 60–120 lines |
| `ψ(C₂×C₂) = 7`, `ψ(C₄) = 11` numerals | **partially MC** — `psiC` numerals are computation-grade; `ψ(C₂×C₂)` needs the direct-product machinery on a non-cyclic group | small, est. 20–50 lines |
| The induction-on-`p` / induction-on-`k` scaffolding | **pattern exists** — the gt-brief-03/05 descent architectures are direct templates | reuse by analogy |

### 5.3. Orphan accounting — what the extraction leaves behind

Per the gt-brief-01 precedent: **Herstein's theorem** ([7], via Proposition
2.3), **the Robinson 2-group classification** (Theorem 5.3.4 of [10], via
Proposition 2.6), **Burnside's `p`-nilpotence theorem** (Theorem 6 case
(iii)), **the Ramanujan product** (Proposition 2.7 via Le Lionnais [8]),
and **the smallest-prime cyclicity-nilpotence theorem** ("Theorem 10.1.9 in
[5]", almost certainly a slip for Robinson [10]) are **all orphaned from
the `7/11` core** — verified line by line against the proofs of Theorems 3,
1 and Proposition 2: none of them is referenced. They live exclusively in
the solvability stratum, which is out of scope. **The core is
externality-free**: every input it consumes is either machine-checked in
the project already or elementary arithmetic. The Gorenstein citation in
Lemma 2.2(1) never materializes because the project discharged that
coprime-action fact internally in the gt-brief-02/03 chain.

### 5.4. The parity audit — required deliverable

Step-by-step, for Theorems 3 and 1:

1. **Averaging** (`ψ(C_n) ≥ (2/(p+1))n²` resp. the Lemma-2.1 chain):
   parity-free — `psiC_lower` has no parity hypothesis (verified line by
   line: the proof is factorization products and the telescope).
2. **The normality argument**: parity-free *in the paper's form* — the
   index bound is `< p` (Theorem 3) resp. `< 11(p+1)/14 ≤ p` (Theorem 1,
   `p ≥ 5`) resp. the `n_3 ∈ {1,2}` count at `p = 3` — in each case the
   Sylow count `≡ 1 (mod p)` has no survivor other than 1, so no parity
   exclusion is ever needed. **The project's packaged machine is not
   directly reusable**: `sylow_normal_of_le_zpowers_small_index`
   (`SylowSmallIndex.lean` l. 66) carries `hodd : ¬ 2 ∣ Nat.card G` — but
   verified by inspection, the oddness enters *only* in excluding the
   survivor `[G : N] = r + 1` that exists at the looser `< 2r` bound
   (`r+1` even divides the odd `|G|`, contradiction). At the paper's
   tighter bound the survivor never exists; the parity-free variant is a
   reassembly of the same machine-checked pieces, not new mathematics.
   This is the audit's central finding: **the reuse failure is a packaging
   mismatch, not an oddness dependency**.
3. **The `p = 2` base case of Theorem 1**: intrinsically even — 2-group
   orders, the index-2 maximal cyclic structure, the `ψ(C_{n/2}) + (n/2)²`
   split. Nothing in the frozen odd-order machinery applies; but nothing
   is needed beyond the cyclic arithmetic (parity-free MC) and elementary
   order-divides-n counting. The `n = 4` equality boundary is exact
   numerics (§3.3).
4. **The `p = 3` certificates**: intrinsically mixed-parity (`n = 2^a 3^b`)
   — pure rational arithmetic once the order-counting splits are in place.
5. **The descent scaffolding** (induction on `k` for Theorem 3, on `p` for
   Theorem 1): parity-uniform — the quotient never changes the smallest
   prime in Theorem 3 (since `P` is at the largest prime and `k > 1`), and
   Theorem 1's induction decreases the largest prime with no parity
   constraint.
6. **The endgame (Lemma 2.2(5) consumption)**: parity-free MC — the
   coprime-action machinery never assumed oddness (verified:
   `CoprimeActions.lean` quantifies over general coprime complements).

**Verdict**: the parity audit is *clean* — no hidden oddness anywhere in
the core's consumption chain; the only parity-sensitive artifact is the
project's own `< 2r` small-index machine, which the core does not need in
that shape. The widespread prior that "the HLM machinery is odd-order
machinery" is true of the *project's frozen theorems* but false of the
*underlying tools* — the tools are parity-free, and the 7/11 paper's use
of the same circle of ideas at even order is therefore consistent.

### 5.5. The decomposition into proof briefs — costed

Calibration actuals: gt-brief-02 = 1403 lines, gt-brief-03 = 2594,
gt-brief-05 = 1622. The extraction supports a **single-brief structure**
(analogous to gt-brief-03's shape) or a two-brief split at the Theorem-3 /
Theorem-1 boundary; the honest costing:

| Component | Estimate | Friction |
|---|---|---|
| Elementary arithmetic layer: `ψ(C_n) > nφ(n)`, Lemma 2.1, `hlmF_two`, the `1/(r+1)` / `1/(q(q−1))` certificates, the `p = 2`/`p = 3` rational certificates | 300–500 lines | the `p = 3` certificates are the heavy items — two-term absorptions of exactly the gt-brief-05 character; the `n = 4` boundary bookkeeping |
| Structural glue: parity-free small-index Sylow machine, Lemma 2.2(5) strict packaging, quotient-inheritance at the largest prime, `ψ(C₂×C₂)` numerals | 250–450 lines | the Sylow reassembly is the unpredictable item; complement extraction is templated from gt-brief-03/05 |
| Theorem 3 | 250–450 lines | induction on `k`, the endgame assembly — structurally a simplified Proposition-D analogue |
| Theorem 1 | 400–700 lines | induction on `p`, three case branches, the descent reusing Theorem 3 twice |
| Proposition 2 attainment | 50–100 lines | computation-grade modulo the `C₂×C₂` numeral |
| The unscoped-Thm9 assembly | 30–80 lines | the payoff — gt-brief-04-shaped glue |
| **Total** | **1300–2300 lines** | within the gt-brief-03 scale |

The elementary-attack check, per standing policy — one bounded step per
glued piece: (i) the strict Lemma 2.2(5) packaging: no shortcut, the
positivity argument is the content; (ii) the normality machine: no
shortcut, the Sylow count is the content; (iii) the certificates:
`nlinarith`/`polyrith`-style automation collapse risk is real but bounded
—the gt-brief-05 experience says guided positivity is cheaper than
debugging automated nonlinear search; (iv) the `n = 4` boundary: `decide`-grade.

### 5.6. The gap list, precise — named lemmas, not areas

1. `hlm711_theorem3 : ∀ {H} [Group H] [Fintype H], ¬ IsCyclic H → psiRatio H < 1/(minFac − 1)` — Theorem 3 in ratio form (statement shape to be fixed by a proof brief; the `minFac − 1` denominator wants the rational form `1/((minFac : ℚ) − 1)`).
2. `hlm711_theorem1 : ∀ {H} [Group H] [Fintype H], ¬ IsCyclic H → psiRatio H ≤ 7/11` — Theorem 1 in ratio form.
3. `hlm711_attainment` — Proposition 2, exact shape to be designed (`psiRatio` of `C_{2k} × C₂` at `n = 4k`, `k` odd — needs the group's type-level representation).
4. `totient_ge_minFac_sub_one_div_maxPrimeFac_mul` — Lemma 2.1.
5. `psiC_gt_card_mul_totient` — `ψ(C_n) > nφ(n)`.
6. `sylow_normal_of_index_lt_prime` — the parity-free small-index machine.
7. `psi_lt_prime_power_complement_strict` — the strict packaging of Lemma 2.2(5).
8. The certificate suite (unnamed individually — the `p = 2`/`p = 3` rational chains, the `1/(r+1)` and `1/(q(q−1))` bounds) — priced as a block in §5.5.

**External-input verdicts, explicit**: Herstein — **does not touch the
core** (solvability-stratum exclusive, verified); the Robinson 2-group
classification — **does not touch the core** (same); the Ramanujan
product — **does not touch the core** (Theorem-10-only); Burnside
`p`-nilpotence — **does not touch the core**; the smallest-prime
cyclicity-nilpotence theorem — **does not touch the core**; Gorenstein's
coprime-action theorem — *nominally* in the core via Lemma 2.2(1) but
**already discharged inside the project** — no conditionalization needed
anywhere. The core is fully unconditional: no named `Prop` hypotheses in
the project's conditional/unconditional pattern are required for any of
the core theorems.

### 5.7. The honest scope recommendation

**The evidence**: the upper-bound core is externality-free, parity-clean,
majority-reused (the heavy machinery — AAI Corollary B, the semidirect
arithmetic, the cyclic bounds — is machine-checked in sharper form than
the paper states it), and its residual cost is concentrated in
certificate-grade rational arithmetic of exactly the character the project
has machine-checked three times running. The payoff is not decorative:
the unscoped `Thm9Statement` is the mission's only known incomplete
honesty surface — [4]'s Proposition 6 as published consumes the `7/11`
bound at `q = 2`, the project formalized the odd-order path only, and
closing the gap requires exactly Theorem 1 of this paper. The solvability
stratum, by contrast, is orphaned, externality-heavy, and analytically
out of reach.

**The recommendation** (separated from the evidence, per the spec):
formalize exactly **Theorem 3 + Theorem 1 + Proposition 2 + the
unscoped-`Thm9` assembly** as one brief in the gt-brief-03 shape, est.
1300–2300 lines, and mark the solvability stratum out of scope
permanently. Corollary 4 is a two-line corollary that may be included or
not at zero marginal cost; it has no consumer. Anything less than Theorem
1 leaves the `7/11` theorem unproved and the unscoped statement open;
anything more is the solvability stratum, which this extraction prices as
not worth its cost at any currently visible horizon. The reviewer's prior
is confirmed by the extraction, with one sharpening: the extraction
additionally shows the core is *cheaper* than the prior feared, because
the external inputs it dreaded (Herstein, the 2-group classification) are
not in the core at all.

---

## 6. References, verbatim from the paper

```
[1]  H. Amiri, S.M. Jafarian Amiri, I.M. Isaacs, Sums of element orders in
     finite groups, Comm. Algebra 37 (2009), 2978–2980.
[2]  H. Amiri, S.M. Jafarian Amiri, Sum of element orders on finite groups
     of the same order, J. Algebra Appl. 10 (2) (2011), 187–190.
[3]  M. Garonzi, M. Patassini, Inequalities detecting structural properties
     of a finite group, arXiv:1503.00355v2 (2015).
[4]  S.M. Jafarian Amiri, Second maximum sum of element orders on finite
     nilpotent groups, Comm. Algebra 41 (6) (2013), 2055–2059.
[5]  S.M. Jafarian Amiri, M. Amiri, Second maximum sum of element orders on
     finite groups, J. Pure Appl. Algebra 218 (3) (2014), 531–539.
[6]  D. Gorenstein, Finite groups, Harper and Row, New York, 1968.
[7]  I.N. Herstein, A remark on finite groups, Proc. Amer. Math. Soc. 9
     (1958), 255–257.
[8]  F. Le Lionnais, Les nombres remarquables, Hermann, Paris, 1983.
[9]  D.V. Lytkina, V.D. Mazurov, Groups with given element orders, J.
     Siberian Federal University Math. 7 (2) (2014), 191–203.
[10] D.J.S. Robinson, A course in the theory of groups, 2nd edn., Springer,
     New York, 1996.
[11] R. Shen, G. Chen, C. Wu, On groups with the second largest value of
     the sum of element orders, Comm. Algebra 43 (6) (2015), 2618–2631.
```

*Disambiguation, repeated from the header*: this paper's `[4]`/`[5]` are
the Jafarian Amiri(-Amiri) papers, **not** the project's sources [4]/[5];
this paper is itself `[12]` inside the project's source [4]
(arXiv:1901.09662); its `[1]` is the AAI paper. The extraction's citations
of "Theorem 10.1.9 in [5]" (§4) refer to this internal numbering.
