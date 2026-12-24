# Release candidate (Brief 92)

A factual record of the state that the tag `brief-92` freezes, written for Alby.
It asserts only what `check.sh` checks, or what the commands below print.
**Nothing in this file has been posted, and nothing will be posted from it.** What
is released, and where, is Alby's decision.

## 1. What is frozen

- **Commit.** The commit tagged `brief-92` (`git rev-parse brief-92^{commit}`). The
  tag is local until Alby pushes it.
- **Lean.** `leanprover/lean4:v4.36.0` (`lean/lean-toolchain`).
- **mathlib.** Revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (`lean/lake-manifest.json`), obtained as a prebuilt cache, never built from
  source.

## 2. The endpoint

These lines were produced fresh by a scratch file under the gitignored `tmp/`,
which imports `PsiQ2.Analytic.SiegelWalfiszPi` and runs `#check`,
`#print axioms` and `#print` on the endpoint and its predicate. The output is
verbatim.

```
exists_prime_almostPrime_two_mul_add_one : ∀ (P₀ : ℕ), ∃ p, P₀ < p ∧ Nat.Prime p ∧ IsAlmostPrime 2 (2 * p + 1)
'PsiQ2.exists_prime_almostPrime_two_mul_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
def PsiQ2.IsAlmostPrime : ℕ → ℕ → Prop :=
fun k n => n ≠ 0 ∧ n.primeFactorsList.length ≤ k
```

In words: for every P₀ there is a prime p > P₀ such that 2p + 1 is nonzero and
has at most two prime factors counted with multiplicity. The theorem has no
hypotheses, and it uses only Lean's three standard axioms.

## 3. The gate

Recorded from `bash PsiQ2/check.sh`, run from `lean/` on the frozen commit
(the figures were also observed on the commit before the freeze):

| check | result |
|---|---|
| exit status | 0 (`CHECK_EXIT:0`); last line "PsiQ2 integrity checks passed" |
| forbidden artifacts (`sorry`, `admit`, `axiom`, `native_decide`, …) | none |
| frozen-statement fingerprint | 5663 entries, all unchanged |
| obligation audit baseline | 401 headline theorems, no difference from `OBLIGATIONS_baseline.txt` |
| documentation links | 0 broken, in 66 files |
| records, endpoint map, fidelity catalogue | up to date |

## 4. The paper

The paper at this commit is v48 (`paper/Sophie Germain primes and the arithmetic
input.md`, with its generated `.docx`). The reviewer's pending v49 changes, listed
in `docs/corrections.md` (2026-12-24, Brief 92), are:
- the remark after Theorem 38;
- the closing paragraph after Theorem 41;
- the reference list, which needs Garcia–Luca–Shi–Udell (2020).

All three concern citing *Opera de Cribro*, Theorem 25.11, for the endpoint.

## 5. Limitations, in plain words

- **The result is known.** It is the case (a, b, c) = (2, 1, 1) of
  Friedlander–Iwaniec's linear-form Chen theorem, *Opera de Cribro*, Theorem
  25.11, as reproduced by Garcia–Luca–Shi–Udell, J. Number Theory 208 (2020),
  Theorem 6. This assumes that the theorem's "at most two prime factors" counts
  with multiplicity. The 2020 paper does not say, and the primary source has not
  been opened on the project (`docs/fidelity_audit.md` §3.1.1). The project's
  contribution is the formalisation.
- **The constants are ineffective.** The proof rests on Siegel's theorem, so no
  numerical threshold for p follows.
- **The Lean endpoint and its count.** At `brief-92` the Lean endpoint stated
  infinitude only. Since Brief 93, `chenCount_lower` also states the count. For
  all large X, at least K·X/(log X)² primes p ∈ (X, 2X] have Ω(2p + 1) ≤ 2, with
  every prime factor of 2p + 1 at least X^{1/10}. Here K = vConst·2e^γ/1600, about
  3.6 × 10⁻⁸: the constant is explicit and tiny, while the threshold X₀ is
  ineffective. The size condition X^{1/10} is weaker than the t^{3/11} of the
  published theorem, which is not formalised.
- **The Sophie Germain conjecture remains open.** The endpoint says nothing about
  primes p for which 2p + 1 is itself prime. Every π_SG endpoint in the project
  is an upper bound.
- **Open obligations.** The entries that `docs/STATUS.md` §3.1 lists as open are
  off the critical path: class (a) is empty, and none is a premise of the
  endpoint.

## 6. Reproduction from a fresh clone

Requirements:
- elan, which installs the toolchain named in `lean/lean-toolchain`;
- Git Bash or another POSIX shell (on Windows);
- `python3` on PATH;
- network access for the mathlib cache.

```
git clone https://github.com/Alby2007/mapematics.git
cd mapematics
git checkout brief-92        # once the tag is pushed; until then, the frozen commit
cd lean
lake exe cache get           # prebuilt mathlib; never build mathlib from source
lake build
bash PsiQ2/check.sh; echo CHECK_EXIT:$?   # expect "PsiQ2 integrity checks passed", then CHECK_EXIT:0
```

**Expected time on this machine.**
- A full `lake build` of the project library (18713 jobs) in a fresh clone took
  about 18 minutes, measured in Brief 92 with the mathlib cache already present.
  The first run stopped after 384 s with two "failed to read file" errors on
  mathlib `.olean` files that exist. Running `lake build` again finished in
  718 s with no errors. If this happens, run `lake build` again.
- `lake exe cache get` adds the download time, which depends on the network and
  was not measured.
- `check.sh` rebuilds the library and then runs Lean for the audits and the
  fidelity catalogue. On an already-built tree it took 326 s, about 5.5 minutes.
