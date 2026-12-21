# The external linear-sieve formalization: inventory, fidelity audit, gap analysis, options

**Brief 46 — a research and audit brief. Nothing in this document is project mathematics;
no external code enters the project. Audit date: 2026-12-21.**

## 1. Workstream 1: inventory

### 1.1 Exact coordinates

- **Canonical repository**: `https://github.com/jasondavies/iwaniec-linear-sieve` — the
  standalone project. `LeanPool/lean-pool` is a multi-project collection that *vendors a
  snapshot* of the standalone at commit `c8d0154` (its copy lives at
  `LeanPool/IwaniecLinearSieve/` and names the source commit in its module header). The
  standalone repository is therefore canonical; the LeanPool copy is downstream of it.
- **Commit audited**: `84dfeff69393f31bbdcd126531f0ad8976069dad` (HEAD at clone time,
  2026-12-21). The Palomar-registered commit is `c8d0154` (version 1 of
  `PALOMAR-2026-10-22-000021`); HEAD differs from it by exactly one README-only commit
  (`84dfeff` "Record the Palomar registration in the README", 10 insertions in `README.md`,
  no Lean changes) — so the audited code content is exactly the registered content.
- **Lean toolchain**: `leanprover/lean4:v4.35.0` (`lean-toolchain`).
- **mathlib revision**: `v4.35.0` = `56a005855ea17e0b0958f73ec801ae140b0a1679` (from
  `lake-manifest.json`).
- **Further dependencies** (all from `lake-manifest.json`): the vendored `strong_pnt` path
  dependency (`vendor/strong-pnt`, itself requiring mathlib `v4.35.0`), plus mathlib's own
  transitive toolchain libraries at their v4.35.0-consistent revisions — batteries
  `66e46918`, aesop `4a174c49`, proofwidgets `df72b022`, plausible `dfa4f381`,
  LeanSearchClient `d6b4c7be`, importGraph `a41f0e9a`, Qq `dce0ad79`, Cli `c24fe607`.
- **Vendored upstream**: `PrimeNumberTheoremAnd` at revision
  `127b50e33f6033e2147921167a117af96d9ba4ea` (upstream Lean 4.35.0), recorded in
  `vendor/strong-pnt/UPSTREAM.json` with per-file upstream and post-rewrite sha256 hashes
  and the exact local patches (three added mathlib imports no longer re-exported under the
  module system, one tactic-level rewrite in `MediumPNT.lean`).
- **This project's machine pin for comparison**: our project uses Lean `v4.36.0` with
  mathlib `fc4f59e5`. The external project is one toolchain generation behind ours; it is
  **not** import-compatible with our tree as-is (different mathlib major revision).

### 1.2 Provenance and structure

- **Author**: Jason Davies. 108 commits, ending 2026-10-22 (HEAD commit date). Size: 83
  `.lean` files total — the library proper is 63 files / **16,360 lines** in
  `IwaniecLinearSieve/`; the vendored PNT closure is 16 files / **17,274 lines**; plus
  `Challenge.lean` (audit surface), `Solution.lean`, scripts.
- **Self-described production method** (`formalization.yaml`, quoted verbatim):
  "The initial Lean development (definitions, statements and proofs, including the port of
  the vendored PrimeNumberTheoremAnd files to Lean 4.35.0) was written entirely by
  GPT-6-Astra; the human author chose the papers and directed the work." A second agent
  (claude-opus-5-5) did "Palomar packaging only … No mathematical content was changed."
  A follow-up review pass by GPT-6-Astra (Codex) "strengthened the sieve statements to
  require the approximation only for squarefree divisors." Summary line, verbatim:
  "**All Lean code in this repository, apart from the vendored PrimeNumberTheoremAnd files
  written by its contributors, was produced by AI agents.** The human author selected the
  sources and directed the agents. The results are checked mechanically by Lean's kernel,
  an axiom audit and lake comparator, which run in CI."
- **Review status** (`formalization.yaml`, verbatim): `status: "self-assessed"`,
  `reviewers: []`, "**Self-assessed by the author; there has been no independent human
  review.**" Mechanical checks: lake build, an axiom audit of every project and vendored
  declaration including private ones (only propext, Classical.choice and Quot.sound), and
  lake comparator with the Lean, nanoda and con-ron kernels. The vendored
  PrimeNumberTheoremAnd material is a different provenance class: a community project with
  many human contributors, though no independent review state is claimed for it either.

### 1.3 Licensing — what the files say

- **The repository itself**: Apache License 2.0 (`LICENSE`, full text verified — the
  standard Apache-2.0 terms: permissive, requires preservation of copyright/license
  notices and the NOTICE file if present, grants patent rights, requires stating changes).
- **The vendored copy**: `vendor/strong-pnt/LICENSE` is also Apache 2.0, and the upstream
  `AlexKontorovich/PrimeNumberTheoremAnd` repository license is Apache-2.0 (verified
  against the upstream repository metadata on the audit date).
- **mathlib and the remaining dependencies** (batteries, aesop, proofwidgets, plausible,
  LeanSearchClient, importGraph, Qq, Cli) are all Apache-2.0 in their upstreams; nothing in
  the dependency closure carries a copyleft or restrictive license.
- **What this does and does not permit, stated plainly.** The licensing facts are
  favorable: everything in the closure is permissively licensed, so copyright does not in
  principle prohibit reuse-with-attribution of implementation material. Three separate
  cautions remain, none of them legal advice, just what the files imply: (i) reuse of any
  copied material carries Apache-2.0 attribution/notice obligations that this project does
  not currently have machinery for; (ii) licensing is not the only acceptance gate this
  project applies — provenance, review state, and the project's own quality standards are
  independent questions, and this audit treats them separately; (iii) studying the
  mathematical ideas and independently formalizing published mathematics is always fine
  regardless of licensing — the papers, not the code, are the mathematics.

### 1.4 Isolation

All experiments took place inside `tmp/extern-audit/` in this repository — `tmp/` is
gitignored (verified in `.gitignore`). The clone used its own isolated elan home
(`tmp/extern-audit/elan-home/`) so the v4.35.0 toolchain install cannot touch the project's
toolchains; no symlinks, no shared source files, no path overlap with `lean/`. The clone is
incapable of contaminating the project's build. Nothing external is committed.

### 1.5 The build

Command sequence, run unmodified at the audited commit in the isolated environment:
`lake exe cache get` then `lake build`.

- `lake exe cache get`: downloaded 9,031 mathlib cache files — `CACHE_EXIT:0`.
- `lake build`: **the project builds as-is at its own pin on this machine** — outcome
  in §1.5.1.

#### 1.5.1 Build outcome

**Outcome: the build succeeds unmodified.** Exact sequence: fresh isolated elan home,
`lake exe cache get` (9,031 mathlib cache files, `CACHE_EXIT:0`), then `lake build` —
"Build completed successfully (9132 jobs)", `BUILD_EXIT:0`, zero errors. The build
includes the vendored PNT closure, the full library, `Challenge` (warnings only, the
deliberate `sorry`s of the audit-surface file) and `Solution`. Machine: this project's
Windows host, git-bash environment; no modification of anything in either project. Total
wall time dominated by the mathlib cache download; the library's own build after the
cache is of the order of tens of minutes single-project.

### 1.6 The theorem inventory

By declaration name, with exact statement shapes quoted from source. The audit-surface
file `Challenge.lean` states the advertised theorems as mathlib-only signatures with
`sorry` **by design** (the Palomar comparator pattern: `Solution.lean` proves each under
the same name, and `lake comparator` checks statement identity between the two modules);
the library theorems live in `IwaniecLinearSieve/`. The `sorry`s in `Challenge.lean` are
therefore not holes in the mathematics — verified: **zero** `sorry`/`admit` in
`IwaniecLinearSieve/` and in all of `vendor/` (lexical scan, both trees, audit date).

**The Rosser sieve supports D±** (`IwaniecLinearSieve/Rosser.lean`):

```lean
noncomputable def rosserSet (lower : Bool) (y z : ℝ) : Finset ℕ :=
  insert 1 ((rosserPrimes lower y z).attach.biUnion fun p ↦
    (rosserSet (!lower) (y / p.1) p.1).image (p.1 * ·))
```

`rosserSet true y z` is `D⁻`, `rosserSet false y z` is `D⁺` — "Equivalently `d = p₁ ⋯ p_l`
with `z > p₁ > ⋯ > p_l` prime and `p₁ ⋯ p_m p_m² < y` for every `m ≤ l` which is even (for
`D⁻`) or odd (for `D⁺`)" (the β = 2 Rosser construction, documented in-file). The general
truncation machinery (`truncSet`, arbitrary truncation functions `f : List ℕ → ℝ`, general
modulus `k`, depth `n`) is in `IwaniecLinearSieve/General/LemmaOne.lean`.

**The pointwise sieve property** (`General/LemmaOne.lean`, exact statements):

```lean
theorem siftedCount_le_sum (hn : Even n) (h : List ℕ) (M : Multiset ℤ) (z : ℝ) :
    (siftedCount k M z : ℤ) ≤
      ∑ d ∈ truncSet f k false n h z, μ d * (multiplesCount M d : ℤ)

theorem sum_le_siftedCount (hn : Odd n) (h : List ℕ) (M : Multiset ℤ) (z : ℝ) :
    ∑ d ∈ truncSet f k true n h z, μ d * (multiplesCount M d : ℤ) ≤
      (siftedCount k M z : ℤ)
```

with `lemma1_upper`/`lemma1_lower` the [I71, (2.1)/(2.2)] instances at depths `2r`/`2r−1`.
The underlying pointwise comparison `truncSieve_sift` is per-element over the multiset.

**The sieve functions f/F** (`Challenge.lean`/`Definitions.lean`, `SieveFunctions/`):
defined as series `fSieve s = ∑' n, g (2*n+2) s`, `FSieve s = ∑' n, g (2*n+3) s` over the
recursively defined `g` family (`g₂` explicit on `[2,4]`; `g_{n+1}(s) = ∫_s^∞ g_n(t−1)/(t−1) dt`),
clamped outside the paper's domains. The delay-differential structure is **proved**, not
encoded: `hasDerivAt_FSieve`, `hasDerivAt_fSieve_of_four_lt`, `hasDerivAt_fSieve_of_lt_four`,
`hasDerivAt_MSieve` exist as theorems; `f(2) = 2` is proved following Iwaniec's argument
(`SieveFunctions/LemmaFive.lean`), and `F(3) = 2e^γ − 3` is proved separately via Buchstab's
function in `EulerGamma/LemmaFive.lean`. The exact-formula theorems (part of
`theorem1_full`): `fSieve s = s − 2·exp(γ)·log(s−1)` on `[2,4]` and
`FSieve s = 2·exp(γ)·(1 + ∫₁^{s−2} log x/(x+1) dx) − s` on `[3,5]`.

**The main-term machine** (`LinearSieve/TheoremFour.lean`, exact statement):

```lean
theorem theorem4 {cR CR : ℝ} (hcR : 0 < cR)
    (hR : ∀ z ≥ 2, |R z * log z - cR| ≤ CR * pntE z) :
    ∃ c₇ : ℝ, 0 ≤ c₇ ∧ ∀ (r : ℕ) (lower : Bool) (y s : ℝ), 1 < y → sMin lower ≤ s →
      s ≤ xi y → fail lower r y (y ^ (1 / s)) ≤
        cR * (mainMaj lower s / log y +
          c₇ * ((r : ℝ) / (r + 1)) * delta s y * errMaj lower s / log y ^ 2)
```

The hypothesis `hR` is where the PNT-strength input enters: `R(z)·log z` converges to its
limit with error bounded by `pntE z = exp(−κ√log z)`. The support-size companion
(`LinearSieve/TheoremFive.lean`):

```lean
theorem theorem5 : ∃ c₇ : ℝ, 0 ≤ c₇ ∧ ∀ (r : ℕ) (lower : Bool) (y s : ℝ), 1 < y →
    sMin lower ≤ s → s ≤ xi y →
    (#{d ∈ rosserSet lower y (y ^ (1 / s)) | #d.primeFactors ≤ r} : ℝ) ≤
      c₇ * ((r + 1) / (r + 2)) * delta s y * errMaj lower s * y / Real.log y ^ 2
```

**The linear sieve upper/lower bound theorem itself** (`Main/TheoremOneFull.lean`; the
advertised signature from `Challenge.lean`):

```lean
theorem theorem1_full :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k : ℕ, 1 ≤ k → ∀ (M : Multiset ℤ) (y s : ℝ), 1 < y →
      (∀ d : ℕ, Squarefree d → d.Coprime k → |(multiplesCount M d : ℝ) - y / d| ≤ 1) →
      s ≤ log y / log (log (3 * y)) ^ (11 / 5 : ℝ) →
      (3 ≤ s → (siftedCount k M (y ^ (1 / s)) : ℝ) <
        y * Rk k (y ^ (1 / s)) * (1 + FSieve s / s +
          c₀ * (1 + s ^ 2 * log s ^ 5 / log y ^ 2) ^ (5 * s) * bigM s * log (log (3 * k)) /
            log y)) ∧
      (2 ≤ s → y * Rk k (y ^ (1 / s)) * (1 - fSieve s / s -
          c₀ * (1 + s ^ 2 * log s ^ 5 / log y ^ 2) ^ (5 * s) * bigM s * log (log (3 * k)) /
            log y) < siftedCount k M (y ^ (1 / s)))) ∧
    (∀ s ∈ Set.Icc (2 : ℝ) 4, fSieve s = s - 2 * exp eulerMascheroniConstant * log (s - 1)) ∧
    (∀ s ∈ Set.Icc (3 : ℝ) 5, FSieve s =
      2 * exp eulerMascheroniConstant * (1 + ∫ x in (1:ℝ)..(s-2), log x / (x + 1)) - s) ∧
    (∃ C s₀ : ℝ, ∀ s ≥ s₀, |log (bigM s) +
      s * (log s + log (log s) - 1 + log (log s) / log s)| ≤ C * s / log s)
```

plus `corollary_upper` / `corollary_lower` (the (1.3)/(1.4) forms, with the documented
`(3−s)⁺` correction and explicit `z` ranges), `theorem2` (Jacobsthal `C₀(r) ≪ r² log² r`
for the first `r` primes), `theorem3_fst`/`theorem3_snd` (the asymptotic forms (1.5)/(1.6)).

**The remainder form — the decisive structural fact.** There is no aggregate remainder
`Σ_{d≤D} |r_d|` anywhere in these theorems, and no well-factorability predicate anywhere in
the project (verified by textual search across the whole library). The remainder control is
entirely inside the **hypothesis** `(*)`: `∀ d, Squarefree d → d.Coprime k →
|multiplesCount M d − y/d| ≤ 1` — a *pointwise, per-divisor* uniform error ≤ 1. The
`linearSieveEstimate` used by the Jacobsthal application is the specialized Rosser-weight
form at level `y = C₀ z²` (main-term deficit `≤ R(z)(1 − c/log z)`, support `≪ z²/log² z`).

**The Jacobsthal application** (`Jacobsthal/Theorem.lean`, exact statements):

```lean
theorem iwaniec_theorem : ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → 2 ≤ #S →
    ∀ (x : ℤ) (X : ℕ), c * (∏ q ∈ S, (1 - (q : ℝ)⁻¹))⁻¹ * ((#S : ℝ) ^ 2 * log #S) ≤ X →
      #S ^ 2 ≤ #((range X).filter fun k : ℕ ↦ ∀ q ∈ S, ¬ (q : ℤ) ∣ x + k)

theorem iwaniec_corollary : ∃ C : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ≤ S.card →
    ∀ (x : ℤ) (m : ℕ), (∀ k < m, ∃ p ∈ S, (p : ℤ) ∣ x + k) →
      (m : ℝ) ≤ C * ((S.card : ℝ) * Real.log S.card) ^ 2
```

(`iwaniecBound` proves the corollary directly.) The application exercises the
**lower-bound** direction of the machine — the count of coprime survivors is bounded below
by `r²` — via the shifted sieve of [I78]: genuine end-to-end use of the lower-bound sieve.

### 1.7 Which paper it implements

Verified against the primary sources themselves (the publisher's PDF of [I71], read page by
page in this audit): the formalization implements **Iwaniec 1971**, *On the error term in
the linear sieve*, Acta Arith. 19, 1–30 — in full per its blueprint — plus **Iwaniec
1978**, *On the problem of Jacobsthal*, Demonstratio Math. 11, 225–231. It does **not**
implement or use Iwaniec's 1980 *A new form of the error term in the linear sieve*: the
well-factorable remainder form is entirely absent. The remainder shape is the 1971 paper's
own: the pointwise hypothesis `(*) |M_d − y/d| ≤ 1` for `(d,k) = 1` — which the
formalization strengthens to squarefree `d` only (a documented *strengthening* of the
theorems, since fewer hypotheses are demanded). The level enters as `y` with sieve
parameter `z = y^{1/s}`; the constraint `s ≤ log y/(log log 3y)^{11/5}` ties level to `z`
exactly as in the paper. Friedlander–Iwaniec *Opera de Cribro* is cited as background
guidance, not as a formalized source.

### 1.8 The dependency surface — logical, not just engineering

Direct imports: the library's own modules; mathlib at `v4.35.0`; the vendored
`IwaniecLinearSieveVendor.PrimeNumberTheoremAnd.StrongPNT` and `…/IEANTN/Mertens`. Only
three library files import the vendor directly (`PrimeSums/Error.lean`,
`EulerGamma/Mertens.lean`, `EulerGamma.lean`), but the dependency propagates:
`PrimeSums/Error.lean` defines `pntE` from `StrongPNT`, and `theorem4`'s hypothesis `hR` is
instantiated using it — **the main-term machine of the linear sieve at the sifting limit
rests on the de la Vallée Poussin prime number theorem** (as the README explains it must:
at the sifting limit the main term has size `1/log z`, so prime sums are needed with
relative error `o(1/log x)`, beyond elementary reach).

**Is the vendored input proved or assumed?** Verified by lexical scan of all 16 vendored
files: **zero** `sorry`/`admit`/`axiom`/`native_decide` in the vendor tree. `StrongPNT` is
a theorem — `∃ c > 0, (ψ − id) =O[atTop] fun x ↦ x * exp(−c·(log x)^{1/2})` — proved
in-file from `GenStrengthPNT` and `LogDerivZetaBoundedAndHolo12`, the latter itself a
proved lemma (zero-free-region machinery in the same vendored closure). The Mertens input
is likewise a proved theorem with the correct `e^{−γ}` constant. The only `set_option`
entries in the whole closure: one `maxHeartbeats 400000` in the vendored `MediumPNT.lean`
(a resource bound, not a soundness condition), plus elaboration-transparency and linter
options that do not affect kernel checking. No `implemented_by`, no `@[extern]`, no
`unsafe` in theorem positions anywhere. **Kernel-level confirmation, independently
re-run in this audit**: after the build of §1.5, the repository's own axiom-audit script
(`scripts/CheckAxioms.lean`, which imports every module including the vendored ones with
`import all` — hence including private declarations — and collects axioms over the whole
environment) was run unmodified against the built artifacts in the isolated environment.
Output, verbatim: "Audited 3795 declarations (1734 Iwaniec linear sieve, 2061 vendored
prime number theorem); only propext, Classical.choice and Quot.sound found."
(`CHECKAXIOMS_EXIT:0`.) What this does not cover: the three-kernel comparator run
(Lean + nanoda + con-ron re-checking the compiled oleans) claimed by the project's CI —
not re-run here (`nanoda`/`con-ron` availability on this machine not established); the
single-kernel axiom audit above is the standard of evidence this project applies to its
own library, so the comparison is like-for-like.

**Upstream state.** The vendored copy corresponds to PrimeNumberTheoremAnd at revision
`127b50e3`; what matters for this audit is the vendored content itself, scanned above.

## 2. Workstream 2: the fidelity audit

The kernel checks proofs; nothing checks that the statements mean what the literature
means. This section compares the actual formalized statements against the actual
literature statements, with definitions expanded first. **Method note**: the published
side is quoted from the publisher's scan of [I71] itself (Acta Arith. 19, impan.pl,
read page by page in this audit), not from any secondary summary — including this
project's own earlier audit notes.

### 2.1 Definition expansions

Before the table, every custom predicate expanded:

| Lean name | Expansion | Literature object |
|---|---|---|
| `multiplesCount M d` | `M.countP fun a ↦ (d : ℤ) ∣ a` — count of multiset terms divisible by `d` | `\|M_d\|` exactly |
| `siftedCount k M z` | `M.countP fun a ↦ ∀ p ∈ primesLTk k z, ¬(p:ℤ) ∣ a` where `primesLTk k z` = primes `p < z` (below `⌈z⌉₊`) with `p ∤ k` | `A_k(M; z)` exactly — the paper: "the number of elements of M not divisible by any prime `p < z`, `p ∤ k`" |
| `Rk k z` | `∏ p ∈ primesLTk k z, (1 − (p:ℝ)⁻¹)` | `R_k(z) = ∏_{p<z, p∤k} (1 − 1/p)` exactly |
| hypothesis `(*)` in Lean | `∀ d : ℕ, Squarefree d → d.Coprime k → |(multiplesCount M d : ℝ) − y/d| ≤ 1` | paper's `(*)`: `\|M_d − y/d\| ≤ 1` for `(d,k) = 1` — **all** positive `d`; Lean restricts to squarefree `d` |
| `xi y` | `log y / log(log(3y))^{11/5}` | the paper's constraint `s < log y/(log log 3y)^{11/5}` |
| `delta s y` | `(1 + s²log⁵s/log²y)^{5s}` | the compensation factor in the error, identical |
| `bigM` | solution of `𝔐'(s) = −s/(s−1)²·𝔐(s−1)` for `s > 3` with `𝔐(s) = 2 + 1/(s−1) − log(s−1)` on `[2,3]` | the paper's `𝔐` of §3, same delay equation |
| `fSieve`/`FSieve` | series `Σₙ g(2n+2, s)` / `Σₙ g(2n+3, s)` over the iterated-integral family `g` | the paper's `f = Σ g_{2i}`, `F = Σ g_{2i+1}` of (3.6)/(3.7) |
| `fail lower r y z` | the depth-`r` tail/deficit of the Rosser construction (recursive) | the deficit sums of §2–§4 |
| `rosserSet` | recursion = `D∓` with the constraint `p₁⋯p_m·p_m² < y` at even/odd depths | Rosser's `D±` with β = 2, identical |

One normalization fact needed below: the paper's main-term factors are `1 + F(s)/s` and
`1 − f(s)/s` — i.e. the *density* entering the bounds is `f(s)/s` (resp. `F(s)/s`), where
the modern normalization (Jurkat–Richert, [FI2010]) writes the lower-bound density as a
function `f_JR(s)` with `f_JR(s) = 2e^γ log(s−1)/s` on `[2,4]`. Since the paper's
`f(s) = s − 2e^γ log(s−1)` on `[2,4]`, one has `1 − f(s)/s = 2e^γ log(s−1)/s = f_JR(s)`:
**the paper's normalization and the modern one carry the same mathematical content**; the
formalization follows the paper's.

### 2.2 The comparison table

**Theorem pair 1: the linear sieve bounds** — [I71] Theorem 1 vs `theorem1_full`.

| Dimension | Formalised statement | Published statement | Assessment |
|---|---|---|---|
| Quantifiers | `∃ c₀ > 0, ∀ k ≥ 1, ∀ (M : Multiset ℤ) (y s : ℝ), 1 < y → (*) → s ≤ log y/log(log 3y)^{11/5} → (3 ≤ s → upper) ∧ (2 ≤ s → lower)` | "Let y > 1, s < log y/(log log 3y)^{11/5} and assume (*). There exists an absolute constant c₀ such that (1.1) … for s ≥ 3, (1.2) … for s ≥ 2" | equivalent: `s ≤` vs `s <` immaterial (strict interior constraint); `k` implicit in the paper's notation, explicit in Lean; multiset generalizes set (documented) |
| Density assumptions | `∀ d, Squarefree d → (d,k) = 1 → \|multiplesCount M d − y/d\| ≤ 1` | `(*) \|M_d − y/d\| ≤ 1` for `(d,k) = 1` — every positive `d` | the Lean hypothesis is **weaker** (fewer `d` demanded), so the theorem is **stronger**; the blueprint records the proof uses only squarefree divisors, as the sieve supports contain only squarefree numbers |
| Main term | `y·Rk k z·(1 + FSieve s/s + E)` / `y·Rk k z·(1 − fSieve s/s − E)`, `z = y^{1/s}`, `E = c₀·delta s y·bigM s·log(log 3k)/log y` | `yR_k(y^{1/s}){1 + F(s)/s + c₀(1 + s²log⁵s/log²y)^{5s} 𝔐(s) loglog3k/log y}` and the `1 − f(s)/s − …` lower form | identical, including the error shape, after expansion (`delta` is exactly the compensation factor) |
| Remainder | **none separate** — the per-divisor hypothesis `(*)` is the entire remainder control | **none separate** — identically, `(*)` is the entire remainder control | equivalent to each other — and see §2.3: jointly the classical form, not the well-factorable one |
| Uniformity | uniform in `y > 1`, `s` in `[2, ξ(y)]` (lower) / `[3, ξ(y)]` (upper), all `k ≥ 1`, all multisets `M` satisfying `(*)`; `c₀` absolute | uniform in the same ranges with `c₀` absolute | equivalent |
| Dependencies | proved in full; rests on the strong PNT (de la Vallée Poussin error) vendored and proved, instantiated into the `hR` hypothesis of `theorem4` | the paper's prime-sum inputs are the strong Mertens forms with error beyond the elementary `O(1/log x)` — i.e. the same PNT-strength input, standard in 1971 | equivalent in strength; the formalization makes explicit what the paper uses implicitly |

**Theorem pair 2: the pointwise sieve property** — [I71] §2 Lemma 1 vs `lemma1_upper`/`lemma1_lower` (+ the parity-general `siftedCount_le_sum`/`sum_le_siftedCount`).

| Dimension | Formalised statement | Published statement | Assessment |
|---|---|---|---|
| Quantifiers | for arbitrary truncation functions `f : List ℕ → ℝ`, every `r`, `z`, modulus `k`, multiset `M` | "Let `f_i(x₁,…,x_i)` be a real function of `i` real variables. For every `r ≥ 1` and every `z ≥ 2` we have (2.1)/(2.2)" | equivalent — Lean's `List ℕ → ℝ` packages the sequence `f₁, f₂, …` exactly |
| Shape | `A ≤ Σ_{d∈D⁺} μ(d)\|M_d\|` at even depth `2r`; `Σ_{d∈D⁻} μ(d)\|M_d\| ≤ A` at odd depth `2r−1` | (2.1) upper alternating sum to depth `2r`; (2.2) lower alternating sum to depth `2r−1` | identical — the paper's displayed expansions are the truncSet sums |
| Constraints | truncation constraints `p_{2i+1} < f_{2i}(p₁,…)` upper / `p_{2i} < f_{2i−1}(p₁,…)` lower, primes `< z`, `p ∤ k` | same constraints, printed in the sums of (2.1)/(2.2) | identical |
| Dependencies | finite algebra over multisets — no analytic input at all | finite algebra ("the obvious identity (2.3)", Buchstab iteration) | equivalent — and this layer is genuinely elementary on both sides |

**Theorem pair 3: the Corollary** — [I71] (1.3)/(1.4) vs `corollary_upper`/`corollary_lower`.

| Dimension | Formalised statement | Published statement | Assessment |
|---|---|---|---|
| Quantifiers | `∃ e₁ ≥ 0, ∀ k ≥ 1, ∀ M y z, 2 ≤ z → z ≤ y → (*) → …` (upper); `1 < y → 2 ≤ z →` (lower) | "Let y > 1 and assume (*). Then (1.3)/(1.4)" — no `z` range printed | the paper prints no range for `z`; the formalization supplies `2 ≤ z ≤ y` (upper) and adds the `(3−s)⁺` correction term where `F` is constant below 3 — a documented, necessary correction: as printed the corollary is ambiguous, and the Lean form is the honest disambiguation |
| Main term | `y·Rk k z·(1 + (F(s) + (3−s)⁺)/s + e₁loglog3k/log y)`, `s = log y/log z` | `yR_k(z){1 + F(logy/logz)/(logy/logz) + e₁loglog3k/log y}` | identical for `s ≥ 3`; corrected for `s < 3` as documented |
| Dependencies | the full Theorem-1 machine | deduced "easily" from Theorem 1 | equivalent |

### 2.3 The remainder shape — what the formalized form does and does not control

This is the row that matters most for the tier-2 route, so it is stated outside the table.

The 1971 remainder control is the hypothesis `(*)`: **each** divisor `d` (coprime to `k`,
squarefree in the Lean strengthening) must approximate the level exactly,
`|M_d − y/d| ≤ 1` — a *pointwise uniform* error of at most one element per divisor.
What this controls: sequences whose divisor distribution is exact up to lattice-point
error — intervals of consecutive integers (the Jacobsthal application, where `M_d` counts
multiples of `d` in an interval and the error really is `≤ 1`), and generally sequences of
integers in arithmetic-progression-free positions.

What it does **not** control, and cannot be made to control by any reshuffling of the
stated theorems: sequences whose level distribution is only known **on average** —
the Chen-type applications, where `M` is built from primes or almost-primes and
`|M_d − y/d|` is the error in the distribution of primes in arithmetic progressions.
Those errors are small only in aggregate `Σ_{d≤D} |r_d| ≤ x/log^A x` (Bombieri–Vinogradov);
individually they can be as large as `≈ y/d`. A theorem assuming `|r_d| ≤ 1` pointwise is
**inapplicable to prime-valued sequences as stated** — not because of a quantifier
technicality but because the hypothesis class is disjoint from what the distribution
estimates deliver. The well-factorable refinement ([Iwaniec1980], [FI2010] Theorems
12.19/12.20) exists precisely to close this gap: it re-forms the remainder as a sum over
well-factorable coefficient functions so that level-`1/2` distribution inputs apply. That
refinement is entirely absent here (verified textually: no well-factorability predicate
anywhere in the project), as expected — it is a different paper, which this project does
not claim to formalize.

### 2.4 The sieve functions

- Defined by the correct system: yes — `g` by the iterated integrals of [I71, (3.1)–(3.3)],
  `f`/`F` as the even/odd series of (3.6)/(3.7). The correctness of the delay structure is
  **proved**, not encoded: the derivative identities exist as `hasDerivAt_*` theorems, and
  the load-bearing evaluations are theorems, not definitions: `f(2) = 2` (proved by
  Iwaniec's argument through `MSieve` and the constant-`Q` device), `F(3) = 2e^γ − 3`
  (proved via Buchstab's function and its Laplace transform in `EulerGamma`), the exact
  formulas on `[2,4]` and `[3,5]` (proved, as conjuncts of `theorem1_full`).
- **The misprint correction, verified against the primary source**: page 2 of the scan
  prints `F(s) = s − 6 + 2e^γ(1 − ∫₁^{s−2} log x/(x+1) dx)` for `3 ≤ s ≤ 5`. The
  formalization states and proves `F(s) = 2e^γ(1 + ∫₁^{s−2} log x/(x+1) dx) − s`. The two
  agree at `s = 3` but differ in sign of the integral term; since `F` is the decreasing
  majorant the printed form cannot be right — the formalizers caught a genuine misprint in
  the published paper and document it openly. This is evidence of close reading, and it is
  also a deviation from the printed literature that any porter must know about: **the
  formalized `F` is the correct mathematics, not the printed formula.**
- Nothing about `f`/`F` is assumed rather than derived — with one honest boundary: the
  main chain (`theorem4`, `iwaniecBound`) uses only `f(2) = 2` and `F(3) ≥ 0` and works
  with the limit `cR` of `R(z)log z`; the identification `cR = e^{−γ}` is proved separately
  (it is Mertens' third theorem) in `EulerGamma`. That is architecture, not assumption.

### 2.5 What the Jacobsthal application demonstrates

`iwaniec_theorem` proves that every interval of length
`c·∏(1 − 1/q)⁻¹·r²log r` contains at least `r²` integers coprime to `r` given primes —
a **positive lower bound on a sifted count**, extracted from the lower-bound direction of
the machine at level `y = C₀z²` via `linearSieveEstimate`. This is end-to-end evidence of
the lower-bound half: the machine is not merely an upper-bound sieve with a vestigial
lower sign. It also demonstrates the machine's operating domain honestly: the application
is to intervals of integers — exactly the sequence class the `(*)` hypothesis fits.

### 2.6 Verdict

**Full-strength** — the statements are the linear sieve as the literature knows it, at
full strength for dimension 1 — **in the precise sense of Iwaniec's 1971 paper**: the
formalized `theorem1_full`, the corollaries, and Theorems 2–3 are faithful (in rows:
equivalent) to the printed theorems, with the deviations being corrections of genuine
misprints, strengthenings of hypotheses, or disambiguations the paper leaves open, each
one documented in the project's own blueprint and verified above against the primary
source. The functions `f`, `F`, `𝔐` are the correct ones, proved.

The verdict carries one qualification that is not a weakening of what was formalized but a
boundary on what the 1971 paper itself is: **the remainder form is the classical
per-divisor hypothesis `(*)`, not the well-factorable remainder of [Iwaniec1980] and
[FI2010] Theorems 12.19/12.20 — the form the Chen application requires.** "Full-strength
for dimension 1" here means full strength *for the 1971 machine*; the 1980 refinement is a
separate, absent layer, costed in Workstream 3.
