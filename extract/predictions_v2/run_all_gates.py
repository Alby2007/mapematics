"""Run well-formedness gates over all authored batches; persist results."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "extract" / "predictions_v2"))
sys.path.insert(0, str(ROOT / "extract" / "predictions_v2" / "authored"))

from gates import run_gates, circularity_check

import batch1_kernel_hom, batch2_quotient_iso, batch3_subgroup_units, batch4_tier2a, batch5_tier2b

ALL = (batch1_kernel_hom.CANDIDATES + batch2_quotient_iso.CANDIDATES +
       batch3_subgroup_units.CANDIDATES + batch4_tier2a.CANDIDATES +
       batch5_tier2b.CANDIDATES)

seen = set()
dups = []
for c in ALL:
    if c["id"] in seen:
        dups.append(c["id"])
    seen.add(c["id"])
assert not dups, f"duplicate ids {dups}"
print(f"total candidates: {len(ALL)}")

res = run_gates(ALL, workers=6, timeout=600)
nok = sum(1 for r in res.values() if r["ok"])
print(f"\n{nok}/{len(res)} well-formed")
out = {}
for c in ALL:
    r = res[c["id"]]
    circ = circularity_check(c)
    out[c["id"]] = {**r, "pair_id": c["pair_id"], "circular": circ["circular"],
                    "circular_reason": circ.get("reason")}
json.dump(out, open(ROOT / "data/predictions_v2/gate_results.json", "w"), indent=1)
fails = [rid for rid, r in res.items() if not r["ok"]]
print("failures:", fails)
