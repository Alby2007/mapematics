import PsiQ2.General.CyclicArithmetic
import PsiQ2.General.PrimeIndexCase3
import PsiQ2.Parametric.PrimePrimeExtremal
import PsiQ2.General.NextPrime
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Complement

/-!
# Statement encodings for the prime-index inputs

This module contains the theorem-independent Lean encodings of the external
structural statements and of the residual bound proposition.  It deliberately
contains no assembly or numerical hypothesis arguments.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- **H_AAI.** Amiri, Jafarian Amiri and Isaacs (2009), as used in the draft:

"for every finite group `H`, `ψ(H) ≤ ψ(C_{|H|})`."

The equality case of the published theorem is not needed for the inequality
proved here and is therefore not included.  In Lean the quantification is over
groups in the same universe as the theorem being proved; this is sufficient for
all its uses here and does not add any extra mathematical hypothesis. -/
def AAIStatement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H],
    psi H ≤ psiC (Fintype.card H)

/-- **H_Thm9.** Herzog, Longobardi and Maj, the theorem numbered Theorem 9 in
arXiv:1905.12291 and there attributed to arXiv:1901.09662:

"`G` non-cyclic, smallest prime `q` ⇒ `ψ′(G) ≤ f(q)`, where
`f(x) = (x⁴+x³−x²+1)/(x⁵+1)`."

The Lean statement uses `(Fintype.card H).minFac` for the smallest prime
divisor.  Since the source theorem concerns non-cyclic finite groups, the
smallest prime divisor exists in every non-vacuous application.  Apart from
this notation, and packaging the displayed polynomial as `hlmF`, no
mathematical strengthening or weakening is intended. -/
def Thm9Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    psiRatio H ≤ hlmF ((Fintype.card H).minFac : ℚ)

/-- **H_Thm9_odd.** Herzog, Longobardi and Maj, arXiv:1901.09662, Theorem 4
(the inequality half; restated as Theorem 9 of arXiv:1905.12291), scoped to
odd-order groups:

"`G` non-cyclic of odd order, smallest prime `q` ⇒ `ψ′(G) ≤ f(q)`, where
`f(x) = (x⁴+x³−x²+1)/(x⁵+1)`."

The scoping to odd order is the consumption-driven contract of the
group-theory track: the `q = 2` case of the published theorem passes through
the `7/11` theorem of the 2018 exact-upper-bound paper (Theorem 1 of
arXiv:1901.09662, proved in [12] there), which is unformalized and never
consumed by the project.  The equality classification (Proposition 7 of
arXiv:1901.09662) is likewise not part of this statement.  Apart from the
odd-order scoping, the encoding matches `Thm9Statement` exactly: no
mathematical strengthening or weakening is intended. -/
def Thm9StatementOdd : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    psiRatio H ≤ hlmF ((Fintype.card H).minFac : ℚ)

/-- **Theorem A (1) at `q = 3`.** Herzog, Longobardi and Maj,
arXiv:1905.12291, Theorem A part (1) at `q = 3`, both halves — the `85/301`
bound with its equality classification:

"`G` non-cyclic of odd order, `|G| = 3m` with `(m, 3) = 1` ⇒
`ψ′(G) ≤ 85/301`, with equality if and only if `G` is the extremal
prime-prime configuration at `(3, 7)` times a cyclic coprime tail."

The exact-division hypothesis `¬ 9 ∣ Fintype.card H` — `n = 3m` with
`(m, 3) = 1` — is load-bearing, entering at the opening Burnside
decomposition and at the quotient inheritance inside the induction; its
failure at `9 ∣ n` is the subject of the project's own Theorem 1.  The
extremalness predicate `IsPrimePrimeExtremalAt 3 7` unpacks to
`H ≃* E.group × cyclicZMod m` with `E` a faithful `C₇ ⋊ C₃` configuration
and `m.Coprime (3 * 7)` — for the odd `m` at hand exactly the paper's
`(m₁, 42) = 1`.  Non-cyclicity, not non-nilpotence, is the theorem's own
hypothesis.  Theorem A part (2), Corollaries B/C, and the `q > 3` material
are not part of this statement. -/
def HlmTheoremAQ3Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    (Fintype.card H).minFac = 3 →
    ¬ 9 ∣ Fintype.card H →
    psiRatio H ≤ 85 / 301 ∧
      (psiRatio H = 85 / 301 ↔ IsPrimePrimeExtremalAt 3 7 H)

/-- **H_Cor2.** Corollary 2 of the project paper, both halves, assembled from
machine-checked inputs: the paper's own Theorem 1 (`main_sharp`), the
second-maximal inequality of [4] at odd `q` (`thm9StatementOdd_proved`), and
Theorem A part (1) of [5] at `q = 3` (`hlmTheoremAQ3Statement_proved`).
The first conjunct is the strict-inequality nilpotence conclusion; the second
is the equality classification, with `IsPrimePrimeExtremalAt 3 7 H` encoding
exactly the paper's `H ≅ (C₇ ⋊ C₃) × C_m`, `(m, 42) = 1` within odd order
(`m = 1` permitted).  It is not Theorem A part (2), not the `q > 3` material,
and not Corollaries B/C of [5]. -/
def HlmCorollary2Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ 2 ∣ Fintype.card H →
    ((85 / 301 : ℚ) < psiRatio H → Group.IsNilpotent H) ∧
      (¬ Group.IsNilpotent H → psiRatio H = 85 / 301 → IsPrimePrimeExtremalAt 3 7 H)

/-- **H_ThmA_qgt3_ineq.** Herzog, Longobardi and Maj, arXiv:1905.12291,
Theorem A part (2), the **inequality content only**:

"`G` non-cyclic of odd order `n = qm`, `q` the smallest prime divisor of `n`,
`(m, q) = 1`, `q > 3`  ⇒  `ψ(G)/ψ(C_n) ≤ f(p)`, where `p` is the smallest
prime bigger than `q` and `f(x) = (x⁴+x³−x²+1)/(x⁵+1)`."

The exact-division hypothesis `n = qm` with `(m, q) = 1` is encoded uniformly
in `q` as `¬ minFac² ∣ card`, exactly as in the paper's setup; `hlmF` is the
project's encoding of the paper's `f`; `Nat.nextPrime` is the least prime
strictly above the argument, anchored by its three characterization lemmas.
The equality half of Theorem A part (2) is **not** part of this statement:
it is Tier-2 material through Proposition E at `q > 3` and is deliberately
excluded here. -/
def HlmTheoremAQGt3IneqStatement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    3 < (Fintype.card H).minFac →
    ¬ (Fintype.card H).minFac ^ 2 ∣ Fintype.card H →
    psiRatio H ≤ hlmF ((Fintype.card H).minFac.nextPrime : ℚ)

/-- **H_CorB_ineq.** Herzog, Longobardi and Maj, arXiv:1905.12291,
Corollary B, the **inequality content only**: the uniform numerals of the
exact-division second-maximal bound,

"`G` non-cyclic of odd order `n = qm` as above  ⇒  `ψ(G)/ψ(C_n) ≤ 85/301`
if `q = 3` and `ψ(G)/ψ(C_n) ≤ 337/2101` if `q > 3`."

The equality characterizations of Corollary B are **not** part of this
statement: the part-(2) equality case consumes Proposition E at `q > 3` and
is Tier-2 material; the part-(1) equality case is already machine-checked as
the equality half of `HlmTheoremAQ3Statement`. -/
def HlmCorollaryBIneqStatement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    ¬ (Fintype.card H).minFac ^ 2 ∣ Fintype.card H →
    ((Fintype.card H).minFac = 3 → psiRatio H ≤ 85 / 301) ∧
      (3 < (Fintype.card H).minFac → psiRatio H ≤ 337 / 2101)

/-- **H_Thm31.** Herzog, Longobardi and Maj, Comm. Algebra 47 (2019),
Theorem 3.1, as invoked in the draft:

"if `r` is the largest prime divisor of `|G|` and `G` has a cyclic subgroup of
index `r`, then `G = P ⋊ F` with `P` a normal Sylow `r`-subgroup and `F`
cyclic, and either (i) `P` is cyclic, (ii) `G` is nilpotent, or (iii)
`G = (⟨a⟩×⟨b⟩) ⋊ ⟨y⟩` with `o(a)=r^(α−1)`, `α>1`, `o(b)=r`,
`(o(y),r)=1`, `a^y=a`, `b^y=b^k` and `k ≢ 1 (mod r)`."

The internal Lean encoding represents the semidirect product by a normal
subgroup/complement pair and case (iii) by `PrimeIndexCase3`; the direct
product notation is expanded into commutation and trivial-intersection
conditions.  Conjugation is written in the order `y * x * y⁻¹`; the opposite
convention only inverts the exponent `k`.  It does not assume solvability or
any additional conclusion beyond the quoted trichotomy. -/
def Thm31Statement : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G] {r : ℕ},
    (Fintype.card G).maxPrimeFac = r →
    ∀ x : G, (Subgroup.zpowers x).index = r →
      ∃ P : Sylow r G, ∃ F : Subgroup G,
        P.Normal ∧ Subgroup.IsComplement' (P : Subgroup G) F ∧ IsCyclic F ∧
          (IsCyclic P ∨ Group.IsNilpotent G ∨
            PrimeIndexCase3 r (P : Subgroup G) F)

/-- **H_Lemma24.** Herzog, Longobardi and Maj, arXiv:1905.12291, Lemma 2.4:

"Let `G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩`, where `p` is an odd prime number and
`o(a) = p^(α−1)` for some integer `α > 1`, `o(b) = p`, `(o(y), p) = 1`,
`a^y = a` and `b^y = b^r` for some integer `r` not congruent to `1` modulo
`p`. Then `ψ(G) < ψ(⟨a⟩ × ⟨b⟩) ψ(⟨y⟩)`."

In the internal encoding the two factors are exactly `P` and `F`, so the right
hand side is `psi P * psi F`; the prime is named `r` rather than `p`, while the
source's exponent is the variable `k` here.  No stronger arithmetic or
structural conclusion is included. -/
def Lemma24Statement : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G] {r : ℕ}, r.Prime → r ≠ 2 →
    ∀ {P F : Subgroup G}, PrimeIndexCase3 r P F →
      psi G < psi P * psi F

/-- The target proposition for one finite group. -/
def ResidualQ2Statement (G : Type u) [Group G] [Fintype G] : Prop :=
  ¬ 2 ∣ Fintype.card G →
  (Fintype.card G).minFac = 3 →
  9 ∣ Fintype.card G →
  ¬ Group.IsNilpotent G →
  psiRatio G ≤ 679 / 2623

/-- **H_711_Theorem3.** Herzog, Longobardi and Maj, arXiv:1610.03669v1,
Theorem 3 (p. 3): for `G` non-cyclic of order `n` with smallest prime
divisor `q`, `ψ(G) < (1/(q−1))ψ(C_n)` — the strict bound, uniform in `q`
**including `q = 2`** (where it degenerates to `ψ(G) < ψ(C_n)`).

In ratio form: `ψ′(G) < 1/(q−1)`, the subtraction in `ℚ` after casting —
no natural-subtraction truncation.  Strict, and not the `7/11` theorem.
No parity hypothesis anywhere: even-order groups are in scope. -/
def Hlm711Theorem3Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    psiRatio H < 1 / (((Fintype.card H).minFac : ℚ) - 1)

/-- **H_711_Theorem1.** Herzog, Longobardi and Maj, arXiv:1610.03669v1,
Theorem 1 (p. 2): for `G` non-cyclic of order `n`,
`ψ(G) ≤ (7/11)ψ(C_n)` — the exact upper bound, best possible.

In ratio form: `ψ′(G) ≤ 7/11`.  Inequality only — no equality
classification exists in the source beyond the attainment family of
Proposition 2, and nothing stronger is encoded here. -/
def Hlm711Theorem1Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    psiRatio H ≤ 7 / 11

/-- **H_711_Proposition2.** Herzog, Longobardi and Maj, arXiv:1610.03669v1,
Proposition 2 (p. 2): for `n = 4k` with `k` odd, the group `C_{2k} × C₂`
attains the `7/11` bound — `ψ(C_{2k} × C₂) = (7/11)ψ(C_n)` exactly.

The odd positive integer `k` is parametrized as `2k+1` (so `2k` in the
source notation is `2(2k+1)` here); this is the same quantification —
`k = 1, 3, 5, …` in the source is `2·0+1, 2·1+1, 2·2+1, …` here — with
the `NeZero` instances carried by construction rather than by hypothesis.
Attainment **only**: nothing about uniqueness or classification is
encoded, because none exists in the source. -/
def Hlm711Proposition2Statement : Prop :=
  ∀ k : ℕ, psiRatio (cyclicZMod (2 * (2 * k + 1)) × cyclicZMod 2) = 7 / 11

end PsiQ2
