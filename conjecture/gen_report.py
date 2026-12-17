"""Generate findings-14.md and candidates_for_review.md from funnel outputs."""
import json, os, sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(__file__))


def fmt_conj(c):
    hyp = " & ".join(c.get("hyp", [])) or "true"
    if c["form"] == "B":
        op, a, b = c["feat"]
        feat = a if op == "id" else (f"{a}*{b}" if op == "prod" else
                                     f"{a}/{b}" if op == "ratio" else
                                     f"{op}({a}" + (f"*{b}" if b else "") + ")")
        rel = "<=" if c["direction"] == "le" else ">="
        m, bv = c["m"], c["b"]
        return f"under ({hyp}): {c['target']} {rel} {m}·{feat} + {bv}"
    if c["form"] == "D":
        op, a, b = c["feat"]
        feat = a if op == "id" else f"{op}(...)"
        return f"under ({hyp}): {c['a']} divides {feat}"
    return f"under ({hyp}): if {c['inv']} {'>' if c['direction']=='gt' else '<'} {c.get('c','?')} then {c['prop']}"


def candidate_sheet(kept_by_arm, summaries, comparison, calibration, fname):
    lines = ["# Brief 14 — candidate sheet",
             "",
             "All statements below are **candidates, pending expert review** — no claim of novelty.",
             ""]
    for arm in ["guided", "blind"]:
        lines.append(f"## {arm} arm — funnel")
        s = summaries[arm]
        lines.append("")
        lines.append("| stage | count |")
        lines.append("|---|---|")
        lines.append(f"| generated | {s['generated']} |")
        lines.append(f"| fitted on training | {s['fitted']} |")
        lines.append(f"| survived falsification | {s['survived_falsification']} |")
        lines.append(f"| survived triviality | {s['survived_triviality']} |")
        lines.append(f"| survived redundancy | {s['survived_redundancy']} |")
        lines.append("")
        kept = kept_by_arm[arm]
        ranked = sorted(kept, key=lambda c: -(c.get("touch") or 0))
        for rank, c in enumerate(ranked[:20], 1):
            lines.append(f"### {arm}-{rank}: {fmt_conj(c)}")
            lines.append("")
            lines.append(f"- form: {c['form']}, fitted on {c.get('n_fitted')} training rows")
            lines.append(f"- test scope: {c.get('test_scope')} rows, zero failures")
            lines.append(f"- touch number: {c.get('touch')}, near-tight: {c.get('near')}")
            if c.get("evidence"):
                lines.append(f"- atlas evidence: {json.dumps(c['evidence'])[:180]}")
            lines.append(f"- ledger tag: `candidate` (tested to order ~2000 sample + stress families)")
            lines.append("")
    with open(fname, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines))
    print(f"candidate sheet written: {fname}")


def review_sheet(kept_by_arm, fname):
    lines = ["# Candidates for expert review — Brief 14",
             "",
             "These conjectures about finite groups survived automated falsification on every",
             "group in a stratified sample of orders 256-2000 (8,747 groups) plus named stress",
             "families (symmetric/alternating to degree 8, dihedral, dicyclic, PSL(2,q),",
             "direct products). They were generated and filtered mechanically; nothing here",
             "is claimed new. Each entry notes what we know about its status.",
             ""]
    for arm in ["guided", "blind"]:
        kept = kept_by_arm[arm]
        ranked = sorted(kept, key=lambda c: -(c.get("touch") or 0))
        if not ranked:
            continue
        lines.append(f"## from the {arm} generator")
        lines.append("")
        for rank, c in enumerate(ranked[:10], 1):
            lines.append(f"{rank}. **{fmt_conj(c)}**")
            lines.append("")
            lines.append(f"   tested on {c.get('test_scope')} groups up to order 2000 with zero failures;")
            if c.get("touch"):
                lines.append(f"   equality achieved on {c.get('touch')} groups")
            lines.append("")
    with open(fname, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines))
    print(f"review sheet written: {fname}")
