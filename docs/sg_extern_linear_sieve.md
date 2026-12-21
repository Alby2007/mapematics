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

## 3. Workstream 3: the gap analysis

Taking the best verdict of Workstream 2 — full-strength for the 1971 machine — what
remains missing for the tier-2 route? Layers kept separate throughout, against the route
document's missing-input list (`docs/sg_lower_bound_route.md` §4.5).

### 3.1 Layer by layer: what the external project actually covers

| Layer | Content | Covered externally? |
|---|---|---|
| (a) combinatorial sieve core | truncation inequalities, Rosser supports, Buchstab iteration, the sieve property | **Yes** — in more generality than the route needs (arbitrary truncation functions, general modulus, multisets), proved, elementary |
| (b) linear-sieve estimates | the `f`/`F` main-term bounds at the sifting limit, the defect estimates, the support-size bounds | **Yes** — full-strength for the 1971 form, at dimension 1 (the dimension the Chen application uses) |
| (c) distribution estimates | Bombieri–Vinogradov, in any form | **No** — nothing of the kind anywhere in the project or its dependency surface |
| (d) well-factorable remainder machinery | the 1980 refinement re-forming the remainder over well-factorable coefficient functions | **No** — entirely absent (Workstream 2, §2.3) |
| (e) Chen weighting and switched sums | the weighting device, the switching rule, the type-II instances | **No** — and note this project already has the weighting combinatorics in conditional form (Brief 44); it is not double-counted as missing |

The cost model therefore moves exactly at layers (a) and (b) — genuinely, if one accepts
the external work — and nowhere else.

### 3.2 BV remains the rock

**A successful audit of the sieve machine does not reduce the estimated cost of the
distribution estimates by anything.** Bombieri–Vinogradov is not in the external project,
not in its vendored dependencies, and not closer because of anything the project contains.
The large sieve and Siegel–Walfisz — the inputs even the Bombieri–Vinogradov satellite
takes as axioms — are untouched. The single most important line in this gap analysis is
this one: *the linear sieve was the centerpiece missing input of the route document only
among the sieve-theoretic items; the analytic inputs were always the larger cost, and they
are exactly where they were.*

### 3.3 Node by node

Against the route document's §4.5 list:

1. **The linear sieve** (missing input 1, "the natural center of gravity"): the external
   project covers it — machine, main terms, support bounds — at full 1971 strength, with
   the kernel-level evidence of Workstream 1. What it does **not** include: the modern
   remainder forms, and dimension ≠ 1 variants (not needed for Chen).
2. **The large sieve** (missing input 2): absent from the external project and its
   dependency surface. Unchanged: expert-scale.
3. **Siegel–Walfisz** (missing input 3): absent. Unchanged: expert-scale, plausibly the
   largest single item.
4. **Well-factorable BV** (missing input 4): absent on both sides of the split — neither
   base BV (the satellite's in-progress target) nor the well-factorable refinement
   (additional even when base BV lands). Unchanged.
5. **Type-II switched-sequence instances** (missing input 5): absent. Unchanged:
   months-scale once C1/C3 exist, trivial before.
6. **The weighting assembly, densities, SG-instance transfer, singular series**: the
   weighting assembly this project already holds in conditional form (Brief 44) — not
   missing at all; the rest remain weeks-scale elementary items, unaffected.

**Does the external dependency surface touch the analytic inputs at all?** Yes — in
exactly one place, and it matters for calibration: the vendored closure contains the *de
la Vallée Poussin* prime number theorem, fully proved (zero-free-region machinery, Perron
formulas, the works — 17,274 lines). Nothing in it is the large sieve, Siegel–Walfisz, or
BV; but it is proof-of-existence, in the same ecosystem and at a close-by mathlib pin,
that the analytic-input genus *is being* formalized to completion somewhere. The route
document's cost classes for the analytic inputs were calibrated on landmarks; this is one
more landmark, sitting inside the audited dependency closure.

### 3.4 The remainder-form gap, costed

The Chen application needs the sieve in the well-factorable remainder form (Hypothesis 6.3
of [MS2017], level 1/2). The external project provides only the 1971 classical form.
Closing exactly this gap is the content of Iwaniec's 1980 paper (Acta Arith. 37, 307–320,
~13 pages), which *re-uses* the 1971 machine and re-shapes the remainder term — it is a
refinement layer, not a rebuild. Honest estimate, in the route document's calibration:
the refinement is sieve-combinatorial, not analytic — it does not require any new
distribution input — but it is intricate (the well-factorable decomposition combinatorics
and the bilinear re-summation). In isolation: weeks-to-months-scale for an expert
formalization effort, small next to the analytic inputs, but strictly additional — and
worthless until the distribution inputs exist to feed it, since its entire content is the
interface to them.

### 3.5 The ecosystem state, re-examined (dated 2026-12-21)

- **mathlib PR #41394** (teorth, all three Mertens theorems): **still open**, last updated
  2026-12-09 — not merged. If it lands, the prime-form second theorem enters mathlib
  directly.
- **The BV satellite** (`amellendijk/lean-bombieri-vinogradov`): last pushed 2026-11-03.
  No change to the Brief-44 audit position (Vaughan's identity and type-I essentially
  done; Siegel–Walfisz and the large sieve axiomatic even in the target state).
- **PrimeNumberTheoremAnd**: active (last push 2026-11-26); the rev vendored by the
  audited project is from its Lean-4.35.0 era.
- **The audited linear-sieve repository itself**: unchanged since the Palomar-registered
  commit — remote HEAD at the audit date is the audited `84dfeff`. Nothing new in
  LeanPool affecting this assessment.
- **New since Brief 44's inventory, flagged without weight**: a repository
  (`muxkin/goldbach-asymmetric-eh-bv188-lean4`, first pushed within the last few weeks)
  claims zero-`sorry` Lean 4.36.0 formalizations of Chen-type results at exponents beyond
  the published literature — including "unconditional" theorems "via pure
  Bombieri–Vinogradov" — and contains what looks like large-sieve machinery
  (`AnalyticLargeSieve.lean`, 928 lines, with Parseval and Gallagher-type ingredients) at
  *this project's own mathlib pin* (`fc4f59e5`). The claims surpass published mathematics
  and are unreviewed, self-published, and machine-generated in appearance; whether the
  analytic inputs inside it are proved, hypothesized, or vacuous is **unverified** — a
  proper answer is its own audit brief, not a section here. It is recorded because it
  exists; it carries no evidentiary weight in this assessment, and nothing in the gap
  analysis or the options below relies on it.

### 3.6 The exponent-16 question

Does the external project contain anything that could help improve the project's
elementary prime-reciprocal input `primeReciprocalSum_le_eight_log_log_add_twenty` —
the input whose constant `8` forces the exponent `16` in Brief 45's endpoint?

**Yes — with specific evidence, and a boundary.**

Evidence: the vendored `IEANTN/Mertens.lean` (proved, axiom-audited in the closure) gives
Mertens' theorems in forms with explicit constant witnesses — notably
`E₃.abs_le : ∃ C, ∀ x, 2 ≤ x → |E₃ x| ≤ C / log x` whose proof instantiates the witness
as the closed-form expression `4 + (log 4 + 6 + E₁)`, and the prime-form second theorem
`Σ_{p≤x} 1/p = log log x + M + O(1/log x)` with the error chain explicit in the same
sense. A prime-reciprocal bound of the correct order — `Σ_{p≤z} 1/p ≤ log log z + B`
with `B` a small explicit constant — is exactly the input that would collapse the
project's exponent from `2·8 = 16` to `≈ 2` in the Brief-45 machine (the exponent is twice
the Mertens-input constant, by the mechanism documented in `docs/sg_brun_sieve.md` §6 D6).

Three honest boundaries:

1. **Provenance of the method, not the constant**: the proof method is Goldmakher's
   elementary partial summation from Chebyshev-type bounds — the file imports
   `Mathlib.NumberTheory.Chebyshev` and does **not** import `StrongPNT` or the zeta
   machinery (verified: its only project-internal imports are `EulerMaclaurin` and
   `Architect`; "needs only EulerMaclaurin and Architect besides Mathlib" per the vendored
   README). But the file *does* import mathlib L-series modules for other purposes, so
   "elementary" is established at the method level, not yet as a precise statement about
   the exact formal dependency closure of the specific explicit-bound declarations — the
   first question a future brief answering this would resolve.
2. **Witness extraction is work**: the theorem statements existentially quantify the
   constants; turning the proof witnesses into named, numerically bounded constants the
   project's explicit machine can consume is real (if modest) formalization work, and
   *re-deriving them independently* — the only route consistent with this project's
   no-copying constraint — means re-proving Goldmakher's chain, weeks-scale at project
   capability, not days.
3. **Not the point of the external project**: nothing about sieve theory is needed for
   this — the Mertens input is incidental cargo in the vendored PNT closure. Sieve
   machines and explicit Mertens inputs are different mathematics; the help exists, but
   it is orthogonal to what the repository is for.

Independent corroborating fact: mathlib PR #41394 (open) would put Mertens' theorems into
mathlib proper; and the project's own crude input was always a convenience, not a
mathematical necessity — the exponent-16 question was never blocked on anything deep,
only on nobody having done the explicit-constant bookkeeping in this project.

## 4. Workstream 4: the options document

The decision-framing section. Five options, presented without ranking, each costed in the
route document's calibration style. The document does not make the decision; it costs the
options. Throughout: "the sieve layer" means items (a)+(b) of Workstream 3 — the
combinatorial core and the 1971-form linear-sieve estimates — and "the analytic rock"
means the large sieve, Siegel–Walfisz, and Bombieri–Vinogradov in well-factorable form,
which **no option reduces**.

### 4.1 The five options

| Option | Approach | Principal consideration |
|---|---|---|
| 1 | **Ignore** — formalize the linear sieve in this project independently (the route document's original Brief B) | Preserves independence and existing architecture; cost estimate using Brief 45's calibration |
| 2 | **Reference-guided formalisation** — same theorem, own proofs, reading their structure where the mathematics is hard | Learn from the external implementation without importing its code; costs nothing in provenance |
| 3 | **Port** — copy implementation into the project | Gated absolutely on the licensing facts of Workstream 1; provenance and standards costs stated plainly |
| 4 | **Depend** — consume it as a library dependency | External dependency and its maintenance obligations; version-fragility and provenance costs stated honestly |
| 5 | **Defer** — continue with the existing programme until the ecosystem matures | What pausing costs and what it preserves |

### 4.2 Option 1 — Ignore

Independent formalization of the linear sieve, as the route document's Brief B proposed.
Evidence this audit adds to the cost estimate: the external implementation of exactly
this layer is **16,360 lines** of dense expert-written-in-appearance Lean (plus the
17,274-line vendored analytic input it rides on), spanning real analysis this project has
never needed — measure-theoretic integrals, delay-differential equations, Laplace
transforms, the Dickman function's asymptotics. Brief 45's cost retrospective measured
Brun's *pure* sieve — elementary finite combinatorics with no analysis at all — at one
brief at its upper end, with asymptotic bookkeeping dominating. The linear sieve has
strictly worse bookkeeping *plus* a genuinely new analysis genus for the project, *plus*
one fact this audit makes sharp: **operating the machine at the sifting limit requires a
PNT-strength Mertens input** (the main term there has size `1/log z`, so prime sums are
needed to relative error `o(1/log x)`). A weaker operation is possible with elementary
inputs — but then part of the point (the level `x^{1/2}`-scale operation the Chen
numerology wants) is exactly what is missing. Cost estimate: the route document's
"multi-month, 15–30k-line expert effort" is **corroborated by direct evidence** — the
external project is precisely that size — and the PNT-input entanglement makes the lower
end of that range implausible for full operation.

### 4.3 Option 2 — Reference-guided formalisation

Same theorem, own proofs, reading the external structure where the mathematics is hard:
the blueprint (`BLUEPRINT.md`, 66k, mapping every lemma to its Lean statement with every
deviation) is a mine of exactly the information a formalizer most needs — which arguments
are inductive on what, where the slack must be, which printed formulas are misprints.
Nothing in this option imports code; reading is unconstrained. Cost estimate: the design-risk
component of Option 1 largely disappears (the dead ends are already mapped, the misprints
already caught) but the volume component does not — proofs must still be written, and the
analysis genus is still new to the project. Honest estimate: **60–80% of Option 1's cost**,
in the same class; the provenance ledger stays clean for free. The licensing facts are
irrelevant here in the best possible way: mathematical ideas are free.

### 4.4 Option 3 — Port

Copy the implementation into the project. Licensing: **permitted in principle** —
Apache-2.0 throughout the closure, attribution/notice obligations apply and this project
currently has no machinery for them. The technical facts, plainly:

- The pins differ: external mathlib `v4.35.0` vs this project `fc4f59e5`/Lean 4.36.0.
  Mathlib does not mix versions in one build; the port is a *migration across a major
  revision*, not a copy — every mathlib-facing proof is exposed to upstream churn.
- The external project uses the Lean module system (`module`/`public import`/`@[expose]`)
  throughout; this project's library does not. Either the ported material is rewritten to
  the project's style (more churn) or the project adopts the module system locally (a
  decision about this project's own future, out of scope here).
- The vendored strong-PNT closure comes with the machine whether wanted or not — the
  main-term input `hR` is instantiated from it. Porting the sieve means porting or
  re-anchoring that input: **+17,274 lines or a redesign**.
- Provenance, stated plainly: the code is AI-written and self-assessed with no independent
  human review, however impressive its mechanical checks. This project's standard for its
  own theorems is that the mathematics is understood by the project — a ported
  16-thousand-line analytic machine fails that standard unless reviewed essentially line
  by line, and that review is a large fraction of the cost of having written it.

Cost estimate: migration + adaptation + the review the project's standards demand —
**weeks-to-months-scale, cheaper than Option 1 in volume, but not by an order of
magnitude, and it ends with the project maintaining code its own provenance rules would
not have produced**. The licensing permits it; everything else prices it.

### 4.5 Option 4 — Depend

Consume the external project as a library dependency. The version facts first, because
they are decisive at the audit date: the external project is pinned to mathlib `v4.35.0`
and this project to `fc4f59e5` (4.36.0) — **a lake dependency is impossible today**;
there is no build configuration in which both resolve. Depending therefore means one of:
(a) this project downgrades mathlib a generation — backwards motion for every other part
of the project; (b) the external project upgrades — outside this project's control, and
its repository has not moved since October; (c) fork-and-upgrade — which is Option 3 with
worse provenance. Even setting versions aside: depending imports the provenance wholesale
(AI-written, self-assessed) into the trusted base of every downstream theorem, adds a
permanent maintenance obligation to track upstream, and — unlike a paper citation —
cannot be partially accepted. Cost estimate: **infeasible at the audit date without
version-alignment work; if alignment ever becomes free, the integration itself is cheap
and the maintenance obligation is permanent**. Stated honestly: this is the option whose
headline cost is lowest and whose tail costs are least bounded.

### 4.6 Option 5 — Defer

Continue the existing programme; revisit when the ecosystem matures. What pausing costs:
time-to-tier-2 in the worlds where the ecosystem does not deliver — and nothing else;
tier 1 is delivered, the upper-bound track is finished, the route document is written,
and Brief 45's foundation stone is in place. What it preserves: independence, provenance
standards, and option value — the ecosystem state of §3.5 is genuinely moving (mathlib's
Mertens PR open and active; PNT+ active; the BV satellite in progress; the linear sieve
itself appeared within the last two months), and every option above gets cheaper or
clearer with time: a mathlib-merged Mertens, an upgraded external pin, a matured BV
satellite, or simply more review attention on the external project all rewrite this table
in the project's favor. Cost estimate: zero direct cost; the cost is purely the
opportunity cost of the tier-2 clock.

### 4.7 Updated tier-2 totals, by option

In the route document's calibration, respecting the Workstream-3 constraint — totals move
only where something is genuinely replaced. The invariant core, **same under every
option**: large sieve (expert-scale) + Siegel–Walfisz (expert-scale, plausibly largest) +
well-factorable BV (ecosystem-dependent, plus the refinement's own work) + type-II
instances (months once the rock moves) + the transfer/singular-series weeks. That core
was and remains **multi-year, landmark-scale** — the audit changes nothing about it.

| Option | Sieve-layer cost | Tier-2 total estimate |
|---|---|---|
| 1 — Ignore | multi-month, 15–30k lines, corroborated; plus the sifting-limit input entanglement | invariant core + full sieve cost — the route document's original total, unchanged |
| 2 — Reference-guided | 60–80% of Option 1 | invariant core + reduced sieve cost — the first genuinely cheaper total that keeps provenance clean |
| 3 — Port | weeks-to-months migration+review, plus the PNT-closure question | invariant core + migration cost + permanent provenance/maintenance drag |
| 4 — Depend | infeasible today (pin mismatch); if aligned: cheap integration, unbounded tail | not costable as a plan at the audit date |
| 5 — Defer | zero now | invariant core in full, deferred; with re-pricing events expected as the ecosystem moves |

**The single sentence version, for the decision-maker**: the audit moves the sieve layer
from "missing everywhere, multi-month" to "existing externally at full 1971 strength,
trustable as mechanics, usable in several differently-priced ways" — and leaves the
analytic rock exactly where it was, so the tier-2 decision was and remains a decision
about the distribution estimates, not about the sieve.
