"""Absence-claim protocol for the guided mapping correction (reviewer-caught).

For every `null` and every loose ('nearest node') entry in the original mapping,
search the concept inventories by name, alias and description tokens.
Searches recorded verbatim in conjecture/absence_report.md.
"""
import json, os

SEARCH_FILES = [
    "data/concepts/v3/concepts.jsonl",
    "data/concepts/v3.1/concepts.jsonl",
    "data/concepts/concepts.jsonl",
    "data/concepts/judson_concepts.jsonl",
]

# entries to check: invariant -> (original mapping value, search terms)
ENTRIES = [
    ("k", "null", ["conjugacy class", "conjugacy", "class equation", "number of classes"]),
    ("comm_prob", "null", ["commuting probability", "conjugacy", "centralizer", "centraliser", "class equation"]),
    ("d_g", "null", ["generating set", "minimal generators", "generators", "rank of group"]),
    ("frattini_order", "null", ["frattini", "non-generator"]),
    ("fitting_order", "null", ["fitting", "fittings subgroup", "nilpotent radical"]),
    ("perfect", "null", ["perfect group", "perfect"]),
    ("nilpotent", "null", ["nilpotent", "nilpotency class", "upper central series", "lower central series"]),
    ("gprime", "quotient-group (loose)", ["commutator subgroup", "commutator", "derived subgroup"]),
    ("derived_length", "solvable-group (loose)", ["derived series", "derived length", "solvable series", "soluble"]),
    ("supersolvable", "solvable-group (loose)", ["supersolvable", "supersoluble"]),
    ("even_order", "finite-group (loose)", ["even order", "order parity", "involution", "cauchy theorem"]),
    ("nr_cyclic_subgroups", "cyclic-theorem-6 (loose)", ["cyclic subgroup", "cyclic"]),
    ("n", "finite-group", ["finite group", "order of group", "group order"]),
    ("sylow_min", "first-sylow-theorem", ["sylow"]),
    ("psi", "order-of-element", ["sum of element orders", "element orders"]),
]


def load_concepts():
    seen = {}
    for path in SEARCH_FILES:
        if not os.path.exists(path):
            continue
        with open(path, encoding="utf-8") as f:
            for line in f:
                try:
                    r = json.loads(line)
                except json.JSONDecodeError:
                    continue
                rid = r.get("id") or r.get("name")
                if rid and rid not in seen:
                    r["_file"] = path
                    seen[rid] = r
    return list(seen.values())


def search(concepts, term):
    t = term.lower()
    hits = []
    for r in concepts:
        hay = " ".join([
            str(r.get("id", "")), str(r.get("name", "")),
            " ".join(str(a) for a in (r.get("aliases") or [])),
            str(r.get("description", ""))[:200],
        ]).lower()
        if t in hay:
            hits.append((r.get("id"), r.get("name"), r["_file"]))
    return hits


def main():
    concepts = load_concepts()
    lines = ["# Absence-claim protocol — guided mapping correction",
             "",
             "Reviewer-caught pre-freeze correction. Every `null` and loose entry in the original",
             "guided_mapping.yaml searched against concept inventories by id, name, alias and",
             "description substring. Files searched:",
             "",
             "```",
             *SEARCH_FILES,
             "```",
             ""]
    for inv, orig, terms in ENTRIES:
        lines.append(f"## {inv} (original: {orig})")
        lines.append("")
        found_any = False
        for t in terms:
            hits = search(concepts, t)
            lines.append(f"- search `{t}`: {len(hits)} hits" +
                         (" — " + ", ".join(f"`{h[0]}`" for h in hits[:6]) if hits else ""))
            if hits:
                found_any = True
        lines.append("")
        lines.append(f"verdict: {'CONCEPTS EXIST — mapping must be corrected' if found_any else 'absence confirmed'}")
        lines.append("")
    with open("conjecture/absence_report.md", "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines))
    print("report written to conjecture/absence_report.md")


if __name__ == "__main__":
    main()
