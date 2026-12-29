# GT Track: Brief 18

The threshold when 2q − 1 is prime

This is a **short proof brief**: a corollary of `supersolvable_threshold`. It adds one Lean file and does not touch the paper. There is one checkpoint, at the end.

Read `AGENTS.md` first, especially *No proof artifacts, ever*, *Frozen means frozen*, *Honesty framing* and *Git discipline*. Save this brief as `specs/gt-brief-18.md`.

## Start

Create the local branch `gt-brief-18-work` from `003beb1` (`master`, tag `gt-brief-17`). Check that the tree is clean first. Nothing is pushed, tagged or merged.

## Aim

Let q be an odd prime with 2q − 1 prime, and v = g(2q − 1, 2, q) = `thresholdVal (2*q-1) 2 q`. Then v is the threshold at q, the pair (2q − 1, q) is the only one that attains it, and so the only extremal groups are (C_{2q−1}² ⋊ C_q) × C_m with (m, q(2q − 1)) = 1. As q is the smallest prime divisor of |G|, every prime of m is then larger than q.

**Status of the mathematics.** Written by one Claude (`/mnt/project-files/exact-threshold-2q-1/proof.md`) and checked by a second (`review.md` there). No specialist has read it. Treat it as a claim to be tested.

## Target statements

In `namespace PsiQ2`, new file `lean/PsiQ2/GeneralQ/ThresholdTwoMinusOne.lean`. Adjust binders, casts and universes freely, but not content. `2*q-1` is natural-number subtraction, harmless since q ≥ 3.

```lean
/-- Every other competing pair has a strictly smaller value. -/
theorem thresholdVal_lt_of_ne_two_mul_sub_one {q p ℓ : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hp0 : (2 * q - 1).Prime) (h : IsThresholdPair q p ℓ)
    (hne : ¬ (p = 2 * q - 1 ∧ ℓ = q)) :
    thresholdVal p (orderOf (p : ZMod ℓ)) ℓ < thresholdVal (2 * q - 1) 2 q

theorem isThresholdMax_two_mul_sub_one {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hp0 : (2 * q - 1).Prime) :
    IsThresholdMax q (thresholdVal (2 * q - 1) 2 q)

theorem supersolvable_threshold_two_mul_sub_one {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hp0 : (2 * q - 1).Prime)
    (G : Type u) [Group G] [Fintype G] (hsol : Group.IsSolvable G)
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hns : ¬ IsSupersolvable G) :
    psiRatio G ≤ thresholdVal (2 * q - 1) 2 q ∧
      (psiRatio G = thresholdVal (2 * q - 1) 2 q ↔ IsThresholdGroup (2 * q - 1) q G)
```

Attainment needs no new theorem: it is `exists_threshold_attained` with `isThresholdMax_two_mul_sub_one`. Do not add a claim that there are infinitely many such q.

## Proof

**q = 3** is already proved: use `thresholdVal_lt_of_ne_five_three` and `thresholdVal_five_two_three`. **q = 5** is vacuous (9 is not prime). Now let q ≥ 7, p₀ = 2q − 1, L = ℓ² − ℓ + 1 and e = ord_ℓ(p).

- **N0.** (p₀, q) is a competing pair and ord_q(p₀) = 2, since p₀ ≡ −1 (mod q) and q > 2.
- **N1.** v > 1/(4q²). Drop the second term of the bracket: v > (p₀ + 1)p₀²/(p₀⁵ + 1) > 1/(p₀ + 1)², because (p₀ + 1)³p₀² > p₀⁵ + 1.
- **N2 (e ≥ 3).** Here p, ℓ ≥ q. Then g < p^{−e}(1 + 1/p) + (p² − 1)p^{−e−1}/L ≤ q^{−3}(1 + 1/q) + q^{−2}/(q² − q + 1). Times 4q² this is 4(1 + 1/q)/q + 4/(q² − q + 1), which is at most its value at q = 7, about 0.746. So g < 1/(4q²) < v.
- **N3 (e = 2).** ℓ divides p² − 1 and not p − 1, so ℓ ∣ p + 1. p is odd as p ≥ q ≥ 7, and ℓ is odd, so 2ℓ ∣ p + 1 and p ≥ 2ℓ − 1.
- **N4.** g(x, 2, ℓ) = (x + 1)x²/(x⁵ + 1) + (x² − 1)²/(L(x⁵ + 1)). Both fractions are strictly decreasing in x for x ≥ 3, and the second term decreases in L. So, with p ≥ 2ℓ − 1 ≥ p₀,
  g(p, 2, ℓ) ≤ g(p₀, 2, ℓ) ≤ g(p₀, 2, q).
  The second step is strict if ℓ > q. If ℓ = q then p ≠ p₀, so p > p₀ and the first step is strict.

For the last theorem, apply `supersolvable_threshold` with c = v. In the equality clause, N-strictness forces (p, ℓ) = (p₀, q) in one direction, and N0 gives the pair in the other.

## Freeze and verify

Follow the pattern of `gt-brief-17`: import in `PsiQ2.lean`; the three theorems in `AxiomAudit.lean`; `Audit/ObligationAuditGt18.lean` extending the gt-17 list, with `scripts/obligation_audit.lean` pointed at it; a deliberately regenerated `OBLIGATIONS_baseline.txt`; `ARCHITECTURE.md`; `FINGERPRINT_gtbrief18.txt` and its `--extended` line in `check.sh`. Build only the new module while working, and run the full `check.sh` once, at the end.

## Rules

- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `debug.skipKernelTC` or `set_option` overrides, even temporarily in a commit.
- Do not push, tag, merge, rewrite history or delete branches.
- In every file and commit message write "the owner", never an account name.
- Do not edit frozen documents, frozen statements or anything in `paper/`. The only existing files you may change are those named under *Freeze and verify*, additively apart from the regenerated baseline and the audit pointer.
- Do not weaken a target or add a hypothesis to it. Do not call the result new.

**Stop and report** if a step is wrong and cannot be repaired without changing a target, or a frozen fingerprint changes.

## Checkpoint (end)

Report: branch and commit hashes; the three statements as typechecked, with `#print axioms` (only `propext`, `Classical.choice`, `Quot.sound` allowed); `git diff --stat 003beb1`; the `check.sh` result; and any deviation from this brief. Then stop.
