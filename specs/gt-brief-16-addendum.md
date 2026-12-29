# GT Brief 16: addendum after Checkpoint A

**Valid only once the owner has approved it.** Commit it unchanged as `specs/gt-brief-16-addendum.md`. Do not edit `specs/gt-brief-16.md`. Where the two differ, this file wins.

## 1. Theorem B gains one clause

Replace the last line of the conclusion of `structure_of_inv_sq_le_psiRatio` by

```lean
      q ∣ Nat.card H ∧ IsTerminalShape q H
```

*Why.* Without it, H may be trivial. If every Sylow subgroup of G is cyclic, N = ⊤ and H = ⊥ satisfies the original statement and says nothing about q.

*Proof.* In the q-group case and in case (ii), H = ⊤ and q = minFac |G| divides |G|. In case (i), H is the image of H₁ ≤ F, so |H| = |H₁|, and q divides |H₁| by induction, since `minFac |F| = q`.

Keep the coprimality clause, although it follows from the comparison of primes.

`IsTerminalShape` does not change, and neither does Theorem A.

## 2. The lemma for q < r

S4 needs this, because `largest_prime_factor_prime_and_gt_minFac_pow` assumes that G is not nilpotent:

> Let q be prime with `minFac |G| = q`, let r = `maxPrimeFac |G|`, and suppose ¬ IsPGroup q G. Then r is prime and q < r.

*Proof.* |G| ≠ 1 because `minFac 1 = 1` is not prime, so r is prime and q ≤ r. If q = r, every prime dividing |G| is q, so G is a q-group. ∎

Add it to `GeneralQ/InvSqStep.lean`. Do not change the existing lemma, whose proof contains the same argument.

## 3. Supporting statements

Those proposed at Checkpoint A are accepted as written, including `Group.IsSolvable` in place of the deprecated name. In S5, use the repository's local `Fintype.ofFinite` instance instead of `∃ _ : Fintype F` if that is easier. The content is the same.

Then run Workstream 1 and stop at Checkpoint B. The rules of the brief are unchanged: no push, tag or merge without the owner's word.
