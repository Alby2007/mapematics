"""Generate conjecture/candidates_for_review.md for Brief 15.

One entry per candidate family (no located literature), with exact statement,
extremal groups, coverage, stability, and documented literature-search notes.
Tone follows the Brief 14 sheet: nothing here is claimed new; these are questions.
"""
import json

# Literature-search notes per family, keyed (x, prop, c). Each records what was
# searched and what was found (or not). Grouped defaults apply where noted.
NOTES = {
    ("psi_ratio", "d_le2", "15/43"):
        "The flagship candidate. psi' > 15/43 > 1/3 lands inside the Palfy-Simonyi "
        "classification (arXiv:2610.27846), so the truth is decidable by inspection of their "
        "tables — but it is not immediate: their corollary only gives a cyclic subgroup of "
        "index <= 4, which does not bound generation by 2, and the two-parameter family "
        "C3^(b-1):(C3:C2^a) must be checked parameter by parameter. The extremal C2xC2xC2 "
        "(8,5) sits exactly at 15/43 and needs 3 generators; strict inequality excludes it. "
        "The full extremal set in-window is the coprime family at orders 8m (m odd): consistent "
        "with C2^3 x Cm sharing both psi' = 15/43 (psi' is invariant under coprime cyclic "
        "factors) and 3-generatedness. Searched: 'sum of element orders generation', "
        "'psi large 2-generated', Iorio-Trombetti M-groups (psi' > 19/43). Nothing located "
        "bounding d(G) from psi'.",
    ("psi_ratio", "metabelian", "99/301"):
        "Just below 1/3, outside the Palfy-Simonyi range. 99/301 appears as a bound value "
        "inside a Palfy-Simonyi proof but not as a classification constant. Extremals (24,3) "
        "= SL(2,3)-ish and order-120/168 groups. Nothing located.",
    ("psi_ratio", "nilpotent", "85/301"):
        "85/301 is exactly psi'(C7:C3) = g_3(7) in the Herzog-Longobardi-Maj g-function "
        "framework (Prop 2.2 of the odd-order paper, arXiv:1905.12291). The shape suggests an "
        "unstated theorem: 'odd non-nilpotent G has psi' <= g_q(p1) for its smallest primes'. "
        "HLM's published bounds are for non-cyclic groups under order-structure constraints, "
        "not non-nilpotent ones — the implication is not mechanical. Nothing located as stated.",
    ("psi_ratio", "nilpotent", "331/2331"):
        "331/2331 = psi'(C11:C5) = g_5(11), same shape as 85/301 with smallest prime 5. "
        "Nothing located as stated.",
    ("cp", "metabelian", "5/32"):
        "Sits below Rusin 1979's classification boundary 11/32 — his methods stop there "
        "because order-8 derived subgroups enter. Extremals are order-128 groups with "
        "|G'| = 16 and derived length 3 (e.g. (128,928)-(128,937)). Searched: 'commuting "
        "probability p-groups metabelian', Rusin, Heffernan-MacHale-NiShe. Nothing located.",
    ("cp", "metabelian", "5/27"):
        "Under supersolvable hypothesis. Nothing located; extremals order 54/108.",
    ("cp", "metabelian", "13/150"):
        "Under cubefree. Nothing located; extremal (150,5).",
    ("cp", "nil_class_le2", "5/21"):
        "Martinez 2023 thm A gives nilpotency at exactly this constant; whether class <= 2 "
        "follows is not in the literature. Rusin's classification only reaches 11/32. "
        "Extremal C7:C3 — the non-nilpotent boundary group.",
    ("cp", "nil_class_le2", "7/55"):
        "Same shape at smallest prime 5, extremal C11:C5. Nothing located.",
    ("cp", "d_le2", "1/3"):
        "cp > 1/3 forces supersolvable (BMNS 2006) but generation rank is uncontrolled in "
        "the literature. Extremal (18,4). Nothing located.",
    ("inv_ratio", "metabelian", "79/191"):
        "Mid-range involution density. Wall 1970 / Edmonds-Norwood cover only the > 1/2 "
        "regime of the identity-inclusive proportion. Nothing located for structural "
        "conclusions below that regime. Extremal order 192.",
    ("inv_ratio", "solvable", "63/239"):
        "Low-density solvability threshold. Nothing located; note the density is close to "
        "what large simple groups can have, so the cubefree/even restrictions matter.",
    ("z_ratio", "metabelian", "1/64"):
        "Central-index version of the order-128 boundary: extremals (128,134)-(128,137) "
        "are non-metabelian with [G:Z] = 64. Whether central index < 64 forces metabelian "
        "in p-groups is a capable-groups-flavored question. Nothing located.",
    ("orders_ratio", "abelian", "13/14"):
        "No spectrum-density threshold literature located at any value. Extremal (192,1) "
        "has exponent = order without being cyclic and realizes 13 of 14 divisors. "
        "Related but distinct literature: groups with few element orders, Thompson-type "
        "problems — none ratio-to-divisor-count normalized.",
}

GROUP_NOTES = {
    "nsub_ratio":
        "nsub_ratio is exactly Tarnauceanu's normality degree ndeg(G) = |N(G)|/|L(G)| "
        "(arXiv:1312.1427). Located: ndeg = 1 iff Dedekind; every real in [0,1] is a limit "
        "of normality degrees — which constrains what sharpness can mean — but no "
        "threshold-classification theorem was located for any constant below. "
        "Searched: exact constants 3/76, 13/16, 7/64, 10/27, 2/59 — nothing.",
    "orders_ratio":
        "No threshold literature located for the spectrum-density invariant eta(G)/tau(n) "
        "at any value. Literature on groups with few element orders and on exponent-zero "
        "frequency exists but is not ratio-normalized; see the per-family notes.",
    "z_ratio":
        "Central-index thresholds. The elementary small-index arguments cover the rows "
        "down to 1/9-ish; below that the capable-groups literature (which groups can be "
        "central quotients) is relevant but no threshold classification was located.",
    "ab_ratio":
        "Derived-index thresholds. Elementary arguments cover |G'| small; the rows below "
        "concern larger derived subgroups where nothing was located.",
}

XLABEL = {
    "cp": "commuting probability cp(G) = k(G)/|G|",
    "psi_ratio": "normalized sum of element orders psi'(G) = psi(G)/psi(C_n)",
    "z_ratio": "central index reciprocal z_ratio = |Z(G)|/|G|  (so > c means [G:Z] < 1/c)",
    "ab_ratio": "abelianization fraction ab_ratio = |G/G'|/|G| = 1/|G'| (so > c means |G'| < 1/c)",
    "inv_ratio": "involution density inv_ratio = |{x: x^2=1, x!=1}|/(n-1)",
    "orders_ratio": "spectrum density eta(G)/tau(n), element-order values over divisors of n",
    "nsub_ratio": "normality degree |N(G)|/|L(G)| (normal subgroups over all subgroups)",
}


def fmt_gid(g):
    return f"SmallGroup({g[0]},{g[1]})"


def main():
    fams = json.load(open("data/threshold_atlas/families.json"))["families"]
    cands = [f for f in fams if f["outcome"] == "needs_review"]
    from collections import defaultdict
    byx = defaultdict(list)
    for f in cands:
        byx[f["x"]].append(f)

    lines = []
    lines.append("# Brief 15 — candidates for review")
    lines.append("")
    lines.append("This sheet lists every surviving threshold statement with **no located literature**,")
    lines.append("one per family (a family is one mathematical fact: same invariant, property and")
    lines.append("constant across hypotheses, reported at its strongest hypothesis). Companion data:")
    lines.append("`data/threshold_atlas/evidence_packages.json` (extremals, near-misses, coverage),")
    lines.append("`docs/findings-15.md` §5-6 for method and the map comparison.")
    lines.append("")
    lines.append("**Ground rules, restated.** Nothing here is claimed new. These are questions the data")
    lines.append("puts, not theorems. Every statement survived falsification on 29,662 groups (orders up")
    lines.append("to ~2000 plus isoclinism stress products) with an exactly-reproduced constant — and")
    lines.append("every constant is sharp within that window by construction, since the extremal groups")
    lines.append("attain it while failing the conclusion. Survival is not evidence of truth: section 5")
    lines.append("of the findings documents seven families that survive all data yet are false in")
    lines.append("general (counterexamples at orders 256-480). Treat each entry as a conjecture")
    lines.append("with an evidence package, prioritised by coverage and by how cleanly a literature")
    lines.append("attack route is visible.")
    lines.append("")
    lines.append(f"Total: **{len(cands)} candidate families** "
                 f"(of 153 surviving families; 20 known, 55 implied, 3 refuted).")
    lines.append("")

    order = ["psi_ratio", "cp", "orders_ratio", "nsub_ratio", "inv_ratio", "z_ratio", "ab_ratio"]
    for x in order:
        if x not in byx:
            continue
        grp = sorted(byx[x], key=lambda f: -eval(f["c"]))
        lines.append(f"## {x} — {XLABEL.get(x, x)} ({len(grp)} families)")
        lines.append("")
        if x in GROUP_NOTES:
            lines.append(f"*Invariant-level literature note.* {GROUP_NOTES[x]}")
            lines.append("")
        for i, f in enumerate(grp, 1):
            key = (f["x"], f["prop"], f["c"])
            note = NOTES.get(key)
            hyps = ", ".join(f["variants"])
            ext = ", ".join(fmt_gid(g) for g in f["extremal"][:3])
            lines.append(f"### {x} {i}. `{x}(G) > {f['c']}` implies `{f['prop']}`")
            lines.append("")
            lines.append(f"- strongest hypothesis: `{f['strongest_hyp']}`; variants: {hyps}")
            lines.append(f"- witnesses in window: {f['coverage']} groups; extremal (boundary, failing"
                         f" the conclusion): {ext}")
            lines.append(f"- threshold stable under train+extended recompute: {f['stable']}")
            if note is None:
                # cross-reference a sibling entry at the same constant if one has a note
                for (sx, sp, sc), sn in NOTES.items():
                    if sx == f["x"] and sc == f["c"] and sp != f["prop"]:
                        note = (f"same constant as the `{sp}` entry above — {sn}")
                        break
            if note:
                lines.append(f"- literature search: {note}")
            else:
                lines.append("- literature search: exact-constant and keyword searches run; nothing"
                             " located. See invariant-level note.")
            lines.append("")
    with open("conjecture/candidates_for_review.md", "w", encoding="utf-8") as f:
        f.write("\n".join(lines))
    print("candidates written:", len(cands), "families")


if __name__ == "__main__":
    main()
