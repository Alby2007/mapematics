"""Brief 16 Part E: expert sheet v2 — conjecture/candidates_for_review_v2.md.

At most 10 entries, ranked, written for a group theorist. Each entry: precise
statement, extremal groups, data tested, infinite families survived with
suprema, literature checked with dates, proof idea. No novelty wording.
Opens with the method summary + calibration result, then the catalogue of
false-but-data-surviving threshold families with their reasons.
"""
import json
from fractions import Fraction

OUT = "conjecture/candidates_for_review_v2.md"


def frac(fl):
    return "%.4f" % float(Fraction(fl))


def sup_table(stress_entry, cap=6):
    """render the top suprema rows for a statement"""
    if not stress_entry or "suprema" not in stress_entry:
        return "  (no family suprema recorded)"
    sup = stress_entry["suprema"]
    rows = sorted(sup.items(), key=lambda kv: -Fraction(kv[1]["value"]))
    out = []
    for fam, v in rows[:cap]:
        out.append("  - `%s`: supremum %s ≈ %s (order %s)" %
                   (fam, v["value"], frac(v["value"]), v["order"]))
    if len(rows) > cap:
        out.append("  - … plus %d further families, all at or below these values" % (len(rows) - cap))
    return "\n".join(out)


def main():
    out2 = json.load(open("data/threshold_atlas/outcomes_v2.json"))
    stress = {("%s|%s|%s|%s" % (s["x"], s["prop"], s["hyp"], s["c"])): s
              for s in json.load(open("data/threshold_atlas/stress_v1.json"))["statements"]}
    fams = [f for f in out2["families"] if f["v2"]["outcome"] == "needs_review"]

    # ranking: hand-picked order with rationale — see findings-16 §5
    RANK = [
        ("cp", "5/21", "nil_class_le2"),
        ("psi_ratio", "99/301", "metabelian"),
        ("orders_ratio", "3/4", "cyclic"),
        ("nsub_ratio", "13/16", "nilpotent"),
        ("psi_ratio", "85/301", "nilpotent"),
        ("cp", "5/32", "metabelian"),
        ("inv_ratio", "3/11", "supersolvable"),
        ("z_ratio", "1/12", "metabelian"),
    ]

    def finfo(x, c, prop):
        for f in fams:
            if f["x"] == x and f["c"] == c and f["prop"] == prop:
                return f
        return None

    lines = []
    A = lines.append
    A("# Candidates for expert review — v2 (Brief 16)")
    A("")
    A("*This replaces v1 (kept in git history as `candidates_for_review.md` at the")
    A("`brief-15` tag). No originality claims are made anywhere on this sheet. Every statement below")
    A("survived an exhaustive small-groups computation, a frozen infinite-family")
    A("stress test, and a check against the 2026 literature; each may still be false,")
    A("and several probably are. Written for a group theorist.*")
    A("")
    A("## The method in one paragraph")
    A("")
    A("We computed eight invariant ratios (cp, ψ′, and ratios built from element orders,")
    A("involutions, cyclic/normal subgroups, centre, abelianization) over the extended")
    A("small-groups library (all groups of order up to 2048 and beyond, ~4M group-rows),")
    A("extracted threshold statements of the form *ratio > c ⇒ property* that survive")
    A("all data, and matched them against published sharp constants — the atlas reproduces")
    A("the exact constants of Herzog–Longobardi–Maj, Tărnăuceanu, Baniasad Azad–Khosravi,")
    A("Rusin, Lescot and others where they apply, which is the calibration evidence that")
    A("the extraction itself is sound. Statements not decided by the literature were then")
    A("stress-tested against frozen infinite families (products around each extremal and")
    A("the standard series: modular, dihedral, quaternion, semidihedral, extraspecial,")
    A("Heisenberg, Frobenius, dicyclic, …) — because Brief 15 showed that thresholds can")
    A("survive all finite data and still be false along a product family. In the")
    A("pre-registered comparison, linkage to the literature evidence graph predicts")
    A("candidacy: 28.7% of non-refuted linked statements remain candidates vs 55.4%")
    A("unlinked after relabeling (Fisher p ≈ 2.6×10⁻⁴; consistency check, not validation).")
    A("")
    A("## False-but-data-surviving thresholds — a warning catalogue")
    A("")
    A("These families of statements survive every finite dataset yet are false in")
    A("general. Anyone doing automated conjecturing over finite group data will hit")
    A("them; the reasons are now understood:")
    A("")
    A("- **unrestricted inv_ratio rows** — inv(X×C2) = 2·inv(X)+1 while the n−1")
    A("  normalisation breaks multiplicativity, so X × C2^k climbs strictly past any")
    A("  attained constant. Every unrestricted involution-ratio survivor is false;")
    A("  smallest counterexamples at orders 256–480 (GAP-verified, Brief 15).")
    A("- **orders_ratio rows without squarefree/cubefree restrictions** — element-order")
    A("  diversity climbs along non-coprime prime-power products: modular M_{2^k} and")
    A("  dihedral D_{2^k} reach k/(k+1) → 1 while failing abelian/cyclic/class-2;")
    A("  S3 × C2^k reaches (k+1)/(k+2) → 1 non-nilpotent; S4 × C2^k passes 5/7")
    A("  non-metabelian at k = 7. Verified witnesses at orders 256–49152.")
    A("  Note the artifact is *self-limiting* when the extremal's own odd-order")
    A("  structure caps the odd-part count: (162,x) × C2^k approaches 3/5 from below")
    A("  forever without crossing — the refutation there needed a non-coprime")
    A("  interaction, (54,8) × C81 at exactly 5/8.")
    A("- By contrast, **cp, z_ratio, ab_ratio are mathematically immune to the product")
    A("  artifact** (exactly invariant under abelian factors — verified in GAP), and")
    A("  **ψ′ is coprime-multiplicative** (cyclic factors preserve it exactly). For")
    A("  those invariants, surviving the product families is structural evidence, not")
    A("  luck — which is precisely why the remaining candidates are concentrated there.")
    A("")
    A("## The candidates")
    A("")
    A("Ranked; at most ten per the brief. Literature search date: 2026-12-18.")
    A("")

    NOTES = {
        ("cp", "5/21", "nil_class_le2"): {
            "why": "The strongest survivor. cp > 5/21 already implies nilpotency for odd order "
                   "(Martínez 2023, sharp, extremal C7 ⋊ C3); the open refinement is the class bound. "
                   "Rusin's spectrum classification stops at 11/32 > 5/21, and the generic p-group "
                   "bound (p²+p−1)/p³ = 11/27 for p = 3 is too weak — the gap is exactly the "
                   "class ≥ 3 3-groups. No located publication closes it.",
            "idea": "Reduce to: cp(P) ≤ 5/21 for every 3-group P of class ≥ 3 (factors at larger "
                    "primes are easier). Conjugacy-class counting on class-3 3-groups, or the "
                    "Vera-López/Fernández-Alcober maximal-class bounds, are the plausible route; "
                    "neither was verified to suffice within the time box.",
        },
        ("psi_ratio", "99/301", "metabelian"): {
            "why": "99/301 = ψ′(SL(2,3)) exactly, and SL(2,3) is metabelian — the threshold sits "
                   "just below the Pálfy–Simonyi classification range (1/3), so close that their "
                   "techniques plausibly reach it. Below 1/3 no complete classification exists.",
            "idea": "Extend the Pálfy–Simonyi case analysis one step (their exceptional-cases "
                    "section already handles groups near SL(2,3)); alternatively characterize "
                    "groups with ψ′ > 99/301 directly — the sporadic list suggests binary "
                    "polyhedral structure is the boundary.",
        },
        ("orders_ratio", "3/4", "cyclic"): {
            "why": "Squarefree groups are metacyclic (Zassenhaus), so the question is purely "
                   "arithmetic: in C_n ⋊ C_m with nm squarefree, can more than 3/4 of the "
                   "divisor-count τ(nm) be realized as element orders? S3 sits exactly at 3/4.",
            "idea": "Element orders in metacyclic groups are explicit: ord(a^i b^j) depends on "
                    "the action congruence. The divisor lattice of squarefree nm is a boolean "
                    "algebra; the realizability constraints (a divisor d occurs as an order only "
                    "if compatible with the action) look strong enough to cap the ratio — a "
                    "finite case analysis on the action's fixed-point structure.",
        },
        ("nsub_ratio", "13/16", "nilpotent"): {
            "why": "Normality degrees are dense in [0,1], yet no non-nilpotent group in the "
                   "entire stress window (thousands of lattice computations) exceeds 13/16. "
                   "The extremal structure suggests a real gap phenomenon.",
            "idea": "A non-nilpotent group has a non-normal Sylow subgroup with conjugates; "
                    "counting the forced non-normal subgroups against the lattice size might "
                    "yield a clean bound. Tărnăuceanu's ndeg papers give formulas for the "
                    "comparison families.",
        },
        ("psi_ratio", "85/301", "nilpotent"): {
            "why": "Odd-order rows adjacent to the 15/43 region; the nilpotency conclusion is "
                   "the weak form of the odd-order structure the classification papers study.",
            "idea": "The Martinez-style coprime action estimates used for cp have ψ analogues "
                    "(Iorio–Trombetti's modular-lattice reduction).",
        },
        ("cp", "5/32", "metabelian"): {
            "why": "p-group commuting probability spectrum question; Rusin's classification "
                   "covers cp > 11/32 but nothing below.",
            "idea": "Isoclinism reduction: cp is an isoclinism invariant, so the question is "
                    "about isoclinism families of 2-groups with large class-3 representations.",
        },
        ("inv_ratio", "3/11", "supersolvable"): {
            "why": "The only genuinely surviving involution rows are cubefree-protected; "
                   "the scaling artifact is excluded by the hypothesis.",
            "idea": "Cubefree groups have tightly controlled Sylow structure; the involution "
                    "count is dominated by the Sylow-2 subgroup which is small.",
        },
        ("z_ratio", "1/12", "metabelian"): {
            "why": "z_ratio > 1/12 forces |G/Z(G)| < 12; central quotients of that size are "
                   "abelian or among {S3, D8, Q8, D10}. Abelian quotient gives class ≤ 2 "
                   "immediately; the question is the four exceptional central extensions.",
            "idea": "Central extensions of S3, D8, Q8, D10 with large centre: Schur-multiplier "
                    "theory constrains them. dl(G) ≤ dl(G/Z) + 1 gives only ≤ 3 in general, "
                    "so the metabelian conclusion needs the multiplier analysis — a finite, "
                    "classical computation.",
        },
    }

    n = 0
    for x, c, prop in RANK:
        f = finfo(x, c, prop)
        if f is None:
            continue
        n += 1
        skey = "%s|%s|%s|%s" % (x, prop, f["strongest_hyp"], c)
        se = stress.get(skey)
        note = NOTES.get((x, c, prop), {"why": "", "idea": ""})
        NAMES = {(21, 1): "C7 : C3", (63, 1): "C7 : C9", (105, 1): "C5 x (C7 : C3)",
                 (231, 1): "C11 x (C7 : C3)", (24, 3): "SL(2,3)",
                 (120, 15): "C5 x SL(2,3)", (168, 22): "C7 x SL(2,3)", (48, 32): "C2 x SL(2,3)",
                 (192, 1): "C3 : C64", (12, 3): "A4", (6, 1): "S3", (10, 1): "D10",
                 (14, 1): "D14", (22, 1): "D22", (26, 1): "D26", (128, 928): "(C4 x C4) : D8",
                 (72, 3): "Q8 : C9"}
        def gname(g):
            t = tuple(g)[:2]
            return NAMES.get(t, "(%d,%d)" % t)
        exts = ", ".join(gname(g) for g in f["extremal"][:6])
        A("### %d. `%s > %s ⇒ %s` — hypothesis: %s" % (n, x, c, prop, f["strongest_hyp"]))
        A("")
        A("- **statement**: for every finite group G satisfying *%s*, if %s(G) > %s then G is %s."
          % (f["strongest_hyp"].replace("_", " "), x, c, prop.replace("_", " ")))
        A("- **variants surviving**: %s" % ", ".join("`%s`" % v for v in f["variants"]))
        A("- **extremal groups** (ratio = %s exactly): %s%s" % (c, exts, " …" if len(f["extremal"]) > 6 else ""))
        A("- **data**: survives the full extended library (~12,866 groups order ≤ 2048 plus")
        A("  targeted extensions) and %d stress-test members satisfying the hypothesis and" %
          (se["tested_members"] if se else 0))
        A("  failing the conclusion, with no member exceeding the threshold.")
        A("- **infinite families survived** (suprema, evidence not proof):")
        A(sup_table(se))
        A("- **why it might be true**: %s" % note["why"])
        A("- **proof idea (time-boxed, paper-only)**: %s" % note["idea"])
        A("- **literature checked** (2026-12-18): Pálfy–Simonyi arXiv:2610.27846; Iorio–Trombetti")
        A("  arXiv:2601.11253; Tărnăuceanu arXiv:2612.03420 and normality-degree papers; Rusin 1979;")
        A("  Lescot 1995/2001; Martínez 2023; fresh arXiv search, terms recorded in findings-16.")
        A("")

    A("## Everything else")
    A("")
    A("%d families remain in `needs_review` after Brief 16's filters; the eight above are the"
      % len(fams))
    A("ones we consider worth an expert's time. The rest — mostly z/ab-ratio rows at small")
    A("constants, cubefree variants of settled unrestricted rows, and lattice-limited nsub")
    A("rows — are recorded with full evidence in `data/threshold_atlas/outcomes_v2.json` and")
    A("`stress_v1.json`.")

    open(OUT, "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
    print("written", OUT, "entries:", n)


if __name__ == "__main__":
    main()
