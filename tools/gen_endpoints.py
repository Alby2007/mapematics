#!/usr/bin/env python3
"""Generate docs/ENDPOINTS.md, the endpoint map, from the obligation baseline.

For a curated list of headline endpoints of the Sophie Germain paper (the upper
bounds, the Brun survivor bound, the Bombieri–Vinogradov chain and the Chen
chain) the map gives the declaration, the paper's result number, the premises
exactly as ``lean/PsiQ2/OBLIGATIONS_baseline.txt`` records them (its
``HEADLINE`` lines), and whether the endpoint is current or superseded, and by
what. The premises are read from the baseline, never written by hand; the
curated list below supplies only the paper numbers and the current/superseded
classification.

Usage, from the repository root::

    python3 tools/gen_endpoints.py           # rewrite docs/ENDPOINTS.md
    python3 tools/gen_endpoints.py --check   # exit 1 if it would change

``check.sh`` runs the ``--check`` form, so the committed map always agrees with
the committed baseline. Standard library only.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASELINE = ROOT / "lean/PsiQ2/OBLIGATIONS_baseline.txt"
OUT = ROOT / "docs/ENDPOINTS.md"

CURRENT = "current"

# (short declaration name, paper result, status, what supersedes it)
CURATED: list[tuple[str, str, str, str]] = [
    # Upper bounds
    ("piSG_le_of_denominator_bound", "Theorem 11", CURRENT, ""),
    ("piSG_le_28_of_two_pow99_le", "Theorem 11", CURRENT, ""),
    ("piSG_le_46_of_two_le", "Corollary 12", CURRENT, ""),
    # The Brun survivor bound
    ("sg_brun_lower_bound_exp_two", "Theorem 15", CURRENT, ""),
    # The Bombieri–Vinogradov chain
    ("bombieriVinogradov_of_smallConductorInput", "Theorem 28", "superseded",
     "`bombieriVinogradov_of_siegelWalfisz` (Theorem 32), through Theorems 29–32"),
    ("smallConductorInput_of_corollary13_4", "Theorem 29", CURRENT, ""),
    ("bombieriVinogradov_of_corollary13_4", "Theorem 29", "superseded",
     "`bombieriVinogradov_of_siegelWalfisz` (Theorem 32)"),
    ("corollary13_4_of_theorem13_2", "Theorem 30", CURRENT, ""),
    ("bombieriVinogradov_of_theorem13_2_and_siegelWalfisz", "Theorem 30", "superseded",
     "`bombieriVinogradov_of_siegelWalfisz` (Theorem 32)"),
    ("exercise14_8_linear", "Theorem 31", CURRENT, ""),
    ("theorem13_2_kappa_zero", "Theorem 31", CURRENT, ""),
    ("pntLogPowerError_of_siegelWalfisz", "Theorem 32", CURRENT, ""),
    ("moebius_sum_le_of_pnt", "Theorem 32", CURRENT, ""),
    ("theorem13_2_obligation_of_siegelWalfisz", "Theorem 32", CURRENT, ""),
    ("bombieriVinogradov_of_siegelWalfisz", "Theorem 32", CURRENT, ""),
    # The Chen chain
    ("chenRemainder_sum_le_of_siegelWalfisz", "Theorem 33", CURRENT, ""),
    ("divisorWeighted_remainder_le_of_siegelWalfisz", "Theorem 33", CURRENT, ""),
    ("fundamental_lemma_lower", "Theorem 34", CURRENT, ""),
    ("chenType_positiveCount_of_siegelWalfisz", "Theorem 35", CURRENT, ""),
    ("exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz", "Theorem 35", CURRENT, ""),
    ("chenMargin_ge", "Theorem 36", CURRENT, ""),
    ("chenMain_lower", "Theorem 37", "superseded",
     "`linearSieve_proved` (Theorem 40) proves its premise `linearSieve_obligation` (Brief 74 endpoint)"),
    ("chenSmall_upper", "Theorem 37", "superseded",
     "`linearSieve_proved` (Theorem 40) proves its premise `linearSieve_obligation` (Brief 74 endpoint)"),
    ("chenMainSmall_combined", "Theorem 37", "superseded",
     "`linearSieve_proved` (Theorem 40) proves its premise `linearSieve_obligation` (Brief 74 endpoint)"),
    ("dyadic_positive", "Theorem 38", "superseded",
     "Theorems 39 and 40 prove its premises other than `siegelWalfisz_obligation` (Brief 75 endpoint)"),
    ("exists_prime_almostPrime_two_mul_add_one_of_linearSieve", "Theorem 38", "superseded",
     "`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` (Theorem 40; Brief 75 endpoint)"),
    ("switchedDistribution_of_siegelWalfisz", "Theorem 39", CURRENT, ""),
    ("exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz", "Theorem 39",
     "superseded",
     "`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` (Theorem 40; Brief 76 endpoint)"),
    ("linearSieve_proved", "Theorem 40", CURRENT, ""),
    ("exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz", "Theorem 40", "superseded",
     "`exists_prime_almostPrime_two_mul_add_one` (Brief 90): `siegelWalfisz_proved` proves its "
     "premise `siegelWalfisz_obligation`"),
    ("siegelWalfisz_proved", "Brief 90 (numbered at review)", CURRENT, ""),
    ("exists_prime_almostPrime_two_mul_add_one", "Brief 90 (numbered at review)", CURRENT, ""),
    ("dyadicWeighted_ge_quant_proved", "Brief 93 (numbered at review)", CURRENT, ""),
    ("chenCount_lower", "Brief 93 (numbered at review)", CURRENT, ""),
    ("chenCount_lower_plain", "Brief 93 (numbered at review)", CURRENT, ""),
    ("chenCountUpTo_lower", "Brief 93 (numbered at review)", CURRENT, ""),
    ("chenCountExp_lower", "Brief 94 (numbered at review)", CURRENT, ""),
    ("chenCountExp2_lower", "Brief 95 (not stated in the paper)", CURRENT, ""),
    ("chenCount8_lower", "Brief 100 (not stated in the paper)", CURRENT, ""),
    ("chenCount1396_lower", "Brief 102 (stated in paper v56 to v61 as Theorem 41)", "superseded",
     "`chenCount1394_lower` (Brief 116, paper v62's Theorem 41): same constant `K`, larger exponent `13/94`; "
     "`chenCount1394_le_chenCount1396` shows the `13/94` count is at most this one, so this statement is implied. "
     "Still proved, unchanged and unconditional"),
    ("chenCount1394_lower", "Brief 116 (stated in paper v62 as Theorem 41)", CURRENT, ""),
    ("chenCount748_lower", "Brief 116 (mentioned in paper v62's remark after Theorem 41, not numbered)", CURRENT, ""),
    ("chenCount8b_lower", "Brief 102 (not stated in the paper)", CURRENT, ""),
    ("chenCount311_lower_of", "Brief 110 (stated in paper v58 as Theorem 42)", "superseded",
     "`chenCount311_lower_of_bounded` (Brief 112): its premise `wellFactorableLevel_obligation` is false for "
     "every `θ` (`wellFactorableLevel_obligation_false`), so this theorem is vacuously true as stated; "
     "kept as a frozen record of the defect"),
    ("chenCount311_lower_of_bounded", "Brief 112 (not stated in the paper)", CURRENT,
     ""),
    ("chenCount311_lower_of_wf", "Brief 113 (not stated in the paper)", CURRENT, ""),
]

HEADER = """# The endpoint map

*Generated by `tools/gen_endpoints.py` from `lean/PsiQ2/OBLIGATIONS_baseline.txt`; do
not edit by hand. `lean/PsiQ2/check.sh` fails if regenerating changes this file.*

For each curated headline endpoint of the Sophie Germain paper
(`paper/Sophie Germain primes and the arithmetic input.md`): the Lean declaration,
the paper's result, the named hypotheses it assumes exactly as the
machine-checked obligation audit records them, and whether it is the current
endpoint or was superseded by a later one. A superseded endpoint is frozen and
still proved; it keeps the premises it was proved with, and the later
declaration proves the same conclusion, or its premises, on fewer hypotheses.

The current Chen endpoint, `exists_prime_almostPrime_two_mul_add_one` (Brief 90),
assumes nothing: `siegelWalfisz_proved` (Brief 90) proves `siegelWalfisz_obligation`,
the only premise of the Theorem 40 endpoint. It rests on Siegel's theorem, so its
implicit constants are ineffective, and it is an existence statement that gives no
explicit `p`. The result is a known theorem: the case (a, b, c) = (2, 1, 1) of
Friedlander–Iwaniec's linear-form Chen theorem [*Opera de Cribro*, Theorem 25.11], as
reproduced by Garcia–Luca–Shi–Udell (2020, Theorem 6), provided its "at most two prime
factors" counts with multiplicity (the primary source has not been opened; see
`docs/fidelity_audit.md` §3.1.1). Since Brief 93 the count is also proved, with no premises:
`chenCount_lower` gives, for all large `X`, at least `K·X/(log X)²` primes `p ∈ (X, 2X]` with
`Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at least `X^{1/10}`, with the explicit
(and tiny) `K = vConst·2e^γ/1600 ≈ 3.6 × 10⁻⁸` and an ineffective threshold `X₀`; the size
condition is `X^{1/10}` rather than the source's `t^{3/11}`. Brief 94's `chenCountExp_lower` raises
it to `X^{51/500}`, with `K = vConst·2e^γ/3200`, and Brief 95's `chenCountExp2_lower` to `X^{103/1000}`,
with `K = vConst·2e^γ/80000`; this weighting cannot reach `3/11` (notes §49, §50). Brief 100's
`chenCount8_lower` raises the size condition to `X^{1/8}`, the textbook sifting level, with the
same `K = vConst·2e^γ/1600` as `chenCount_lower` and the condition written out in its statement
(notes §55). Brief 102's `chenCount1396_lower` raises it to `X^{13/96}` with the same `K`,
and `chenCount8b_lower` gives the `X^{1/8}` count with `(3/2)·K` (notes §57). Brief 116's `chenCount1394_lower` raises it to `X^{13/94}` with the same `K`, and `chenCount748_lower` to `X^{7/48}` with the smaller constant `(21/100)·K` (notes §71). Brief 110's
`chenCount311_lower_of` states the count with every prime factor at least `X^{3/11}` and the same
`K`, **conditional on the open `wellFactorableLevel_obligation (29/50)`** (`H`), which this project
has not proved and for which no proof is known to us for the class `-2̄ mod q`; it is the only
endpoint in this map whose premise is such a hypothesis (notes §65). Brief 112 found that premise false for every `θ` (`wellFactorableLevel_obligation_false`), so `chenCount311_lower_of` is vacuous as stated and is listed as superseded; the live endpoint is `chenCount311_lower_of_bounded`, conditional on the open, corrected `wellFactorableLevelBounded_obligation (29/50)` (notes §67). Brief 113 adds `chenCount311_lower_of_wf`, conditional on the weaker, open `wellFactorableWeights_obligation (29/50)` (`H₂`, notes §68); `chenCount311_lower_of_bounded` stays valid, under the stronger premise `wellFactorableLevelBounded_obligation (29/50)`. The formalisation
does not prove that infinitely many Sophie Germain primes exist (the Sophie
Germain conjecture remains open), and every `piSG` endpoint is an upper bound. The full registry of named hypotheses is §3 of
`docs/STATUS.md`.

| declaration | result | premises (baseline) | status |
|---|---|---|---|
"""


def load_headlines() -> dict[str, tuple[str, str]]:
    """Map each short name to (full name, premises field) from the HEADLINE lines."""
    found: dict[str, list[tuple[str, str]]] = {}
    for line in BASELINE.read_text(encoding="utf-8").splitlines():
        if not line.startswith("HEADLINE "):
            continue
        fields = [f.strip() for f in line[len("HEADLINE "):].split("|")]
        full = fields[0]
        prem = next((f[len("premises="):] for f in fields if f.startswith("premises=")), "")
        found.setdefault(full.rsplit(".", 1)[-1], []).append((full, prem))
    return {k: v[0] for k, v in found.items() if len(v) == 1} | {
        k: ("", "AMBIGUOUS") for k, v in found.items() if len(v) > 1
    }


def render() -> str:
    heads = load_headlines()
    rows = []
    for short, result, status, by in CURATED:
        if short not in heads:
            raise SystemExit(f"gen_endpoints: {short} is not a headline in the baseline")
        full, prem = heads[short]
        if prem == "AMBIGUOUS":
            raise SystemExit(f"gen_endpoints: {short} names two headlines in the baseline")
        names = [p.strip() for p in prem.strip("[]").split(",") if p.strip()]
        prem_md = ", ".join(f"`{n.removeprefix('PsiQ2.')}`" for n in names) or "none"
        st = "current" if status == CURRENT else f"superseded by {by}"
        rows.append(f"| `{full.removeprefix('PsiQ2.')}` | {result} | {prem_md} | {st} |")
    n_cur = sum(1 for c in CURATED if c[2] == CURRENT)
    footer = (
        f"\n{len(CURATED)} endpoints: {n_cur} current, {len(CURATED) - n_cur} superseded.\n"
    )
    return HEADER + "\n".join(rows) + "\n" + footer


def main() -> int:
    text = render()
    if "--check" in sys.argv[1:]:
        old = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if re.sub(r"\r\n", "\n", old) != text:
            print("docs/ENDPOINTS.md is out of date: run python3 tools/gen_endpoints.py")
            return 1
        print(f"endpoint map: {len(CURATED)} endpoints, up to date")
        return 0
    OUT.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote docs/ENDPOINTS.md ({len(CURATED)} endpoints)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
