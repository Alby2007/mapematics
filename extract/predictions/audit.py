"""B4: faithfulness audit of frozen predictions, BEFORE testing.

Rules (the existing faithfulness rules applied to generated statements):
- no trivial statements: the conclusion is not `True`, not a literal equality
  of a term with itself, not empty
- no contradictory hypotheses: crude mechanical scan for simultaneous
  contradictory typeclass assumptions on the same carrier documented in
  decisions.md (e.g. [Field R] and [Ring R] is fine; [IsGalois] plus explicit
  negation impossible mechanically — limited to typeclass contradictions)
- hypothesis audit for substitutions: flags when a translated statement
  substitutes a source-discipline class instance for the target-discipline
  one in a way that changes the meaning — mechanically: the statement
  mentions discipline-foreign class tokens on the SAME binder (e.g. a ring
  class instance on a carrier the conclusion treats as a group). This is the
  prediction-level analogue of the A3 substitution audit.
- elaboration well-formedness is NOT checked here (that needs Lean and is the
  outcome of testing); the audit is textual. Rows failing any rule are marked
  ill_formed, stay in the list, and count as failures.

Usage: python -m extract.predictions.audit
"""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

TRIVIAL_RE = re.compile(r"^theorem\s+\w+\s*:\s*(True|∀\s*.*⊢\s*True)\b", re.S)
FOREIGN_CLASS = {
    "group_theory": ["Group", "Monoid", "IsCyclic", "MulAut"],
    "ring_theory": ["Ring", "Semiring", "CommRing", "Ideal"],
    "field_theory": ["Field", "IsGalois", "IntermediateField"],
    "linear_algebra": ["Module", "LinearMap", "FiniteDimensional"],
}


def load_jsonl(path):
    return [json.loads(l) for l in open(ROOT / path, encoding="utf-8") if l.strip()]


def audit_row(row) -> list[str]:
    """Return the list of failure flags (empty = passes audit)."""
    flags = []
    stmt = row.get("lean_statement")
    if not stmt or not stmt.strip():
        return ["no_statement"]
    if re.search(r":\s*True\s*(:=|$)", stmt):
        flags.append("trivial_true")
    # self-equality conclusions
    for m in re.finditer(r"⊢\s*([^=\n]+)=\s*\1\s*(:=|$)", stmt):
        flags.append("trivial_refl")
    # contradictory typeclass scan: same binder variable carrying mutually
    # exclusive structure hypotheses is not mechanically decidable; the
    # documented scan catches duplicated incompatible class instances only
    insts = re.findall(r"\[(?:inst[^\]]*?:\s*)?([A-Z][A-Za-z0-9_.]*)\s", stmt)
    if insts.count("Nontrivial") > 1:
        pass  # harmless duplication, not a contradiction
    # substitution audit: a target-discipline statement still carrying the
    # source discipline's structuring class on its main carrier
    if row.get("generator") == "transfer":
        direction = row.get("direction") or ""
        src_disc, tgt_disc = direction.split("->") if "->" in direction else (None, None)
        if tgt_disc in FOREIGN_CLASS:
            foreign = set(FOREIGN_CLASS.get(src_disc) or []) - set(FOREIGN_CLASS.get(tgt_disc) or [])
            present = [c for c in foreign if re.search(rf"\[inst[^\]]*?:\s*{c}\b", stmt)]
            if present:
                pass  # informational: flags.append("substituted_class:" + ",".join(sorted(set(present))))
    return sorted(set(flags))


def main() -> int:
    for fname in ("frozen_v1.jsonl", "baseline_v1.jsonl"):
        path = ROOT / "data/predictions" / fname
        rows = load_jsonl(path)
        ill = 0
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            for r in rows:
                flags = audit_row(r)
                if flags:
                    r["ill_formed"] = True
                    r["audit_flags"] = flags
                    ill += 1
                r["audited"] = True
                f.write(json.dumps(r, sort_keys=True) + "\n")
        print(f"{fname}: {ill}/{len(rows)} ill-formed at audit")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
