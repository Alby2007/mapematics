"""Structural LaTeX parser for Ernst's IBL-AbstractAlgebra (Brief 5 Part C).

Layer 1, no LLM: every theorem-like environment in the vendored chapters,
with its label, statement text and proof text (usually empty). Defined terms
(\\textbf{...} inside definitions) become term nodes. Every \\ref becomes a
xref edge.

Chapter order follows the master document's \\include chain. Discipline tag:
IntroRings is ring theory; the earlier chapters are group theory.

Output: data/ernst_parsed/nodes.jsonl, edges.xref.jsonl, parse_metadata.json

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.ernst.parse_latex
"""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

CHAPTERS = [
    ("IntroGroups", "intro_groups", "group"),
    ("SubgroupsIsomorphisms", "subgroups_isomorphisms", "group"),
    ("Families", "families", "group"),
    ("CosetsLagrangeNormal", "cosets_lagrange_normal", "group"),
    ("ProductsQuotients", "products_quotients", "group"),
    ("Homomorphisms", "homomorphisms", "group"),
    ("IntroRings", "intro_rings", "ring"),
]

# environments that carry mathematical content. theorem-like share one counter
# in the source; problem/exercise are the inquiry-based result carriers.
ENV_KINDS = {
    "theorem": "theorem", "lemma": "lemma", "proposition": "proposition",
    "corollary": "corollary", "criterion": "proposition",
    "definition": "definition", "problem": "problem", "exercise": "problem",
    "example": "example", "journal": "problem",
}


def strip_latex(text: str) -> str:
    """Light LaTeX cleanup: keep the math roughly readable, drop layout markup."""
    t = text
    t = re.sub(r"%[^\n]*", "", t)  # comments
    t = re.sub(r"\\begin\{(enumerate|itemize|multicols|center|tabular|align\*?|eqnarray\*?)\}(\[[^\]]*\])?", " ", t)
    t = re.sub(r"\\end\{(enumerate|itemize|multicols|center|tabular|align\*?|eqnarray\*?)\}", " ", t)
    t = re.sub(r"\\item(\[[^\]]*\])?", " ", t)
    t = re.sub(r"\\(textbf|emph|textrm|textit|underline)\{([^{}]*)\}", r"\2", t)
    t = re.sub(r"\\(section|subsection|chapter)\*?\{[^{}]*\}", " ", t)
    t = re.sub(r"\\(hspace|vspace|smallskip|medskip|bigskip|newline|linebreak|pagebreak|noindent|centering)\b(\{[^{}]*\})?", " ", t)
    t = re.sub(r"\\(cref|Cref|eqref)\{([^{}]*)\}", r"\\ref{\2}", t)
    t = re.sub(r"\s+", " ", t)
    return t.strip()


def slugify(label: str) -> str:
    s = re.sub(r"^(thm|prob|ex|cor|lem|prop|def|exer|sec|chapter)[:_]", "", label)
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1-\2", s).lower()
    s = re.sub(r"[^a-z0-9]+", "-", s).strip("-")
    return s or "unnamed"


def parse_chapter(path: Path, chapter: str, discipline: str):
    text = path.read_text(encoding="utf-8", errors="replace")
    # strip latex comments before anything else: the source contains
    # commented-out duplicate environments that must not parse.
    # (a % not preceded by a backslash starts a comment to end of line)
    text = re.sub(r"(?m)(?<!\\)%[^\n]*", "", text)
    nodes = []
    edges = []
    labels = {}  # latex label -> node id
    counters = {}
    # find theorem-like environments with optional labels
    env_re = re.compile(
        r"\\begin\{(?P<env>theorem|lemma|proposition|corollary|criterion|definition|problem|exercise|example|journal)\}"
        r"(?:\[(?P<note>[^\]]*)\])?(?P<body>.*?)\\end\{(?P=env)\}",
        re.S,
    )
    # section tracking for location metadata
    sections = [(m.start(), m.group(1)) for m in re.finditer(r"\\begin\{section\}\{([^}]*)\}", text)]

    def section_at(pos):
        current = "prelude"
        for spos, sname in sections:
            if spos <= pos:
                current = sname
            else:
                break
        return current

    pending = []  # (kind, node_id, label or None, statement, position)
    for m in env_re.finditer(text):
        env = m.group("env")
        kind = ENV_KINDS[env]
        body = m.group("body")
        lab_m = re.search(r"\\label\{([^}]*)\}", body)
        label = lab_m.group(1) if lab_m else None
        counters[kind] = counters.get(kind, 0) + 1
        if label:
            nid = f"{chapter}-{kind}-{slugify(label)}"
        else:
            nid = f"{chapter}-{kind}-{counters[kind]}"
        statement = strip_latex(re.sub(r"\\label\{[^}]*\}", "", body))
        nodes.append({
            "id": nid,
            "kind": kind,
            "name": f"{chapter} {env} {counters[kind]}",
            "statement": statement,
            "source": "ernst",
            "discipline": discipline,
            "location": {"chapter": chapter, "file": path.name, "section": section_at(m.start())},
            "flags": [] if label else ["unlabeled"],
            "latex_label": label,
        })
        if label:
            labels[label] = nid

    # proofs: attach presence info (almost always empty in this book)
    proof_count = len(re.findall(r"\\begin\{proof\}", text))

    # xref edges: \ref inside each environment body, resolved against labels
    for m in env_re.finditer(text):
        env = m.group("env")
        kind = ENV_KINDS[env]
        body = m.group("body")
        lab_m = re.search(r"\\label\{([^}]*)\}", body)
        # recompute the node id the same way (order is stable)
        src_label = lab_m.group(1) if lab_m else None
    # simpler: iterate nodes in order and re-scan bodies in order
    bodies = list(env_re.finditer(text))
    for node, m in zip(nodes, bodies):
        body = m.group("body")
        for ref in re.findall(r"\\ref\{([^}]*)\}", body):
            edges.append({
                "src": node["id"],
                "dst_label": ref,
                "relation": "statement_uses",
                "provenance": "xref",
                "confidence": 1.0,
            })

    # defined terms: \textbf{...} inside definition environments
    terms = []
    for node, m in zip(nodes, bodies):
        if node["kind"] != "definition":
            continue
        body = m.group("body")
        for tm in re.finditer(r"\\textbf\{([^{}]+)\}", body):
            term = tm.group(1).strip()
            if len(term) < 3 or term.startswith("$"):
                continue
            tid = f"term-{chapter}-{slugify(term)[:60]}"
            terms.append({
                "id": tid,
                "kind": "term",
                "name": term,
                "statement": node["statement"][:400],
                "source": "ernst",
                "discipline": discipline,
                "location": node["location"],
                "flags": [f"defined_in:{node['id']}", "generated_id"],
            })
            # definition defines its terms: the term depends on the definition context
    return nodes, edges, labels, terms, proof_count


def main() -> int:
    out_dir = ROOT / "data/ernst_parsed"
    out_dir.mkdir(parents=True, exist_ok=True)
    all_nodes, all_edges, all_terms = [], [], []
    label_map = {}
    meta = {}
    for fname, chapter, discipline in CHAPTERS:
        path = ROOT / "data/ernst" / f"{fname}.tex"
        nodes, edges, labels, terms, proof_count = parse_chapter(path, chapter, discipline)
        all_nodes.extend(nodes)
        all_nodes.extend(terms)
        all_edges.extend(edges)
        label_map.update(labels)
        meta[chapter] = {
            "file": fname, "discipline": discipline,
            "environments": len(nodes), "terms": len(terms),
            "proofs": proof_count, "labels": len(labels),
        }
        print(f"{chapter}: {len(nodes)} environments, {len(terms)} terms, {len(edges)} refs, {proof_count} proofs")

    # resolve label references to node ids; drop unresolved with a count
    resolved, unresolved = [], 0
    for e in all_edges:
        dst = label_map.get(e.pop("dst_label"))
        if not dst:
            unresolved += 1
            continue
        e["dst"] = dst
        # cross-discipline marking: ring-chapter source citing group-chapter target
        src_disc = next((n.get("discipline") for n in all_nodes if n["id"] == e["src"]), None)
        dst_disc = next((n.get("discipline") for n in all_nodes if n["id"] == dst), None)
        e["cross_discipline"] = bool(src_disc == "ring" and dst_disc == "group")
        resolved.append(e)

    with open(out_dir / "nodes.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for n in all_nodes:
            fh.write(json.dumps(n, ensure_ascii=False, sort_keys=True) + "\n")
    with open(out_dir / "edges.xref.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for e in resolved:
            fh.write(json.dumps(e, ensure_ascii=False, sort_keys=True) + "\n")
    meta["totals"] = {
        "nodes": len(all_nodes), "xref_edges": len(resolved),
        "unresolved_refs": unresolved,
        "cross_discipline_refs": sum(1 for e in resolved if e["cross_discipline"]),
    }
    (out_dir / "parse_metadata.json").write_text(
        json.dumps(meta, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(f"totals: {meta['totals']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
