"""Brief 16b: outcomes v3 — apply the 16b relabels on top of outcomes_v2.json
(v2 is never modified). Relabels:
- cp 5/21 => nil_class_le2 [odd_order, smallest_prime_3]: implied (Das-Nath 2011 Thm 4.3)
- orders_ratio 3/4 => cyclic [squarefree]: implied (elementary, proofs_16b.md Proof 2)
- z_ratio 1/12 => metabelian [all 4 variants]: implied (elementary, proofs_16b.md Proof 1)
- psi_ratio 85/301 => nilpotent: STAYS needs_review, narrowed to the q^2 case
  (HLM 2019 Thm A covers smallest-prime-exactly-once); narrowing recorded in annotations.
"""
import json, copy

V2 = "data/threshold_atlas/outcomes_v2.json"
V3 = "data/threshold_atlas/outcomes_v3.json"

data = json.load(open(V2))
out = copy.deepcopy(data)

RELABELS = [
    (lambda s: s["x"]=="cp" and s["prop"]=="nil_class_le2" and s["c"]=="5/21"
               and s["hyp"] in ("odd_order","smallest_prime_3"),
     "implied",
     "Brief 16b: implied by Das-Nath 2011 (arXiv:1103.6138) Theorem 4.3 — the complete "
     "classification of odd-order groups with cp >= 11/75; every row strictly above 5/21 "
     "has G' <= Z(G) (class <= 2); the 5/21 row itself is C7:C3, excluded by strictness. "
     "Supersedes the Martinez-based nilpotency note."),
    (lambda s: s["x"]=="orders_ratio" and s["prop"]=="cyclic" and s["c"]=="3/4"
               and s["hyp"]=="squarefree",
     "implied",
     "Brief 16b: elementary proof in conjecture/proofs_16b.md (Proof 2): squarefree "
     "metacyclic structure forces a missing quarter of the divisor spectrum whenever G "
     "is non-cyclic. GAP-verified over all squarefree orders <= 255 (0 exceptions, "
     "boundary exactly 3/4) plus the full data tables (1498 non-cyclic squarefree groups, "
     "0 above 3/4)."),
    (lambda s: s["x"]=="z_ratio" and s["prop"]=="metabelian" and s["c"]=="1/12",
     "implied",
     "Brief 16b: elementary proof in conjecture/proofs_16b.md (Proof 1): |G:Z| <= 11 case "
     "analysis — abelian quotient gives class <= 2; D8/Q8 give class <= 3 hence "
     "[gamma2,gamma2] <= gamma4 = 1; S3/D10 give G' cyclic modulo central, hence abelian. "
     "GAP-verified over all orders <= 255 (0 exceptions) plus the data tables (4253 groups, "
     "0 exceptions). Sharp: SL(2,3) at exactly 1/12, derived length 3."),
]

n_rel = 0
for s in out["statements"]:
    if s["v2"]["outcome"] != "needs_review":
        continue
    for pred, label, how in RELABELS:
        if pred(s):
            s["v2"] = {"outcome": label, "how": how, "source": "brief-16b"}
            n_rel += 1
            break

# entry 5 annotation (not a relabel — the family stays open, narrowed)
annot = out.setdefault("annotations_16b", [])
annot.append({
    "family": "psi_ratio 85/301 => nilpotent [odd_order]",
    "note": "Narrowed in Brief 16b: by HLM 2019 (arXiv:1905.12291) Theorem A the statement "
            "is KNOWN whenever the smallest prime divides |G| exactly once (even with "
            "'cyclic' in place of 'nilpotent'). The residual open case is: odd order, "
            "q^2 | |G| for the smallest prime q. Data check (conjecture/q2_case_top10.json): "
            "no non-nilpotent q^2-case group in the extended data exceeds 679/2623 = 0.2589 "
            "(extremal family C7:C9 times coprime cyclic), a wide margin below 85/301 = 0.2824.",
})

# recompute family consolidation with the same precedence rules as v2:
# refuted dominates, then known, then implied, otherwise needs_review
fam_map = {}
for s in out["statements"]:
    key = (s["x"], s["prop"], s["c"])
    fam_map.setdefault(key, []).append(s["v2"]["outcome"])

PREC = ["refuted", "known", "implied"]
n_fam_change = 0
for f in out["families"]:
    key = (f["x"], f["prop"], f["c"])
    outs = fam_map.get(key, [])
    if not outs:
        continue
    new = "needs_review"
    for p in PREC:
        if p in outs:
            new = p
            break
    if f["v2"]["outcome"] != new:
        f["v2"] = {"outcome": new, "how": "Brief 16b family consolidation after statement relabels"}
        n_fam_change += 1

out["version"] = 3
out["brief"] = "16b"
out["base"] = "outcomes_v2.json plus Brief-16b relabels (never modified in place)"
json.dump(out, open(V3, "w"), indent=1)

from collections import Counter
print("statements relabeled:", n_rel, "families updated:", n_fam_change)
print("v3 statements:", Counter(s["v2"]["outcome"] for s in out["statements"]))
print("v3 families:", Counter(f["v2"]["outcome"] for f in out["families"]))
