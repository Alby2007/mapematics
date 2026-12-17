"""The filtering funnel — identical for both arms, fixed order:

1. fit on training (B/D/I forms) — drop unfit/invalid-on-training
2. falsification on frozen test set + stress families — record smallest counterexample
3. definitional triviality (frozen rules)
4. redundancy (strict-tightness domination, same target+hyp)
5. significance: touch number + tightness distribution
6. known-results check (separate module)
7. survivors: candidate tag
"""
import json, math, os, sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))
import grammar as G


def fit_candidate(c, rows):
    """returns fitted candidate dict or None if unfit"""
    if c["form"] == "B":
        res = G.fit_bound(rows, c["target"], tuple(c["feat"]), tuple(c["hyp"]), c["direction"])
        if res is None:
            return None
        m, b, nfit = res
        if m == 0 and float(b) == 0:
            return None
        c2 = dict(c)
        c2["m"] = str(m)
        c2["b"] = str(b)
        c2["n_fitted"] = nfit
        return c2
    if c["form"] == "D":
        # must hold on all in-domain training rows
        n_scope, n_true = 0, 0
        for row in rows:
            r = G.check_divisibility(row, c["a"], tuple(c["feat"]), tuple(c["hyp"]))
            if r is None:
                continue
            n_scope += 1
            if r:
                n_true += 1
        if n_scope < 5 or n_true < n_scope:
            return None
        c2 = dict(c)
        c2["n_fitted"] = n_scope
        return c2
    if c["form"] == "I":
        res = G.fit_implication(rows, c["inv"], tuple(c["hyp"]), c["direction"], c["prop"])
        if res is None:
            return None
        cq, n_scope = res
        c2 = dict(c)
        c2["c"] = str(cq)
        c2["n_fitted"] = n_scope
        return c2
    return None


def eval_on_rows(c, rows):
    """returns dict with n_scope, n_fail, fail_examples (order,idx) — NA rows skipped"""
    n_scope = 0
    fails = []
    for row in rows:
        if c["form"] == "B":
            r = G.check_bound(row, c["target"], tuple(c["feat"]), tuple(c["hyp"]),
                              c["direction"], Fraction(c["m"]), Fraction(c["b"]))
        elif c["form"] == "D":
            r = G.check_divisibility(row, c["a"], tuple(c["feat"]), tuple(c["hyp"]))
        else:
            r = G.check_implication(row, c["inv"], tuple(c["hyp"]), c["direction"],
                                    c["prop"], Fraction(c["c"]))
        if r is None:
            continue
        n_scope += 1
        if r is False:
            fails.append((row["order"], row["idx"]))
    return {"n_scope": n_scope, "n_fail": len(fails), "fails": fails}


def touch_stats(c, rows):
    """for B forms: count rows achieving equality (touch number) and near-tight.
    for D/I: touch = rows where divisibility/implication antecedent holds with equality n/a —
    use scope size and margin structure instead."""
    if c["form"] != "B":
        return {"touch": None, "near": None}
    touch = 0
    near = 0
    for row in rows:
        if not G.row_in_hyp(row, tuple(c["hyp"])):
            continue
        t = row.get(c["target"])
        if t is None:
            continue
        fv = G.eval_feature(tuple(c["feat"]), row)
        if fv is None or not math.isfinite(fv):
            continue
        lhs = float(Fraction(c["m"])) * fv + float(Fraction(c["b"]))
        diff = abs(float(t) - lhs)
        if diff < 1e-9:
            touch += 1
        elif diff <= max(1.0, 0.1 * abs(lhs)):
            near += 1
    return {"touch": touch, "near": near}


# ---------- definitional triviality checkers ----------

ELEMENT_COUNT_TARGETS = {"k", "nr_involutions", "tau2", "nr_element_orders", "nr_cyclic_subgroups",
                         "nr_subgroups", "nr_normal_subgroups", "nr_maximal_subgroups", "psi",
                         "d_g", "exponent"}
LAGRANGE_DIVISORS = {"z", "gprime", "frattini_order", "fitting_order", "exponent"}


def triviality_check(c):
    """returns (killed: bool, rule: str or None)"""
    hyp = set(c.get("hyp", []))
    if c["form"] == "B":
        t, feat, direction = c["target"], c["feat"], c["direction"]
        op, a, b = feat[0], feat[1], (feat[2] if len(feat) > 2 else None)
        m, bv = Fraction(c["m"]), Fraction(c["b"])
        # T1: element counts bounded by n with slack constants
        if t in ELEMENT_COUNT_TARGETS and direction == "le" and op == "id" and a == "n":
            if m >= 1 and bv >= 0:
                return True, "T1: element count <= n definitional"
        if t == "k" and direction == "le" and op == "id" and a == "n":
            return True, "T1/T6: k <= n definitional"
        # T1b: target IS n on both sides
        if t == "n":
            return True, "T1b: order self-bound degenerate"
        # T3: d_g <= log forms
        if t == "d_g" and direction == "le" and op in ("log", "logprod", "logratio") and a == "n":
            return True, "T3: d_g <= log2 n definitional"
        # T5: abelian hypothesis trivializes k/z targets
        if "abelian" in hyp and t in ("k", "z", "comm_prob", "gprime"):
            return True, "T5: under abelian, target determined exactly"
        if "cyclic" in hyp and t in ("nr_normal_subgroups", "k", "z", "comm_prob"):
            return True, "T5: under cyclic, target determined exactly"
        # T5b: constant-feature degenerate fits
        if op == "id" and a == t:
            return True, "T5b: target bounded by itself"
        # exponent killed per T7
        if t == "exponent" and direction == "le":
            if op == "id" and a == "n":
                return True, "T7: exponent <= n definitional"
    elif c["form"] == "D":
        a = c["a"]
        op, x, y = c["feat"][0], c["feat"][1], (c["feat"][2] if len(c["feat"]) > 2 else None)
        # T2: lagrange divisors into n
        if isinstance(a, str) and a in LAGRANGE_DIVISORS and op == "id" and x == "n":
            return True, "T2/T7: subgroup-order/exponent divides n (Lagrange)"
        # T8: divisor determined by hypothesis
        if isinstance(a, str) and "abelian" in hyp and a in ("gprime",):
            return True, "T8: divisor is 1 under hypothesis"
    elif c["form"] == "I":
        inv, prop = c["inv"], c["prop"]
        # T4: comm_prob >= 1-type antecedents implying abelian are definitional
        if inv in ("comm_prob",) and prop == "abelian" and c["direction"] == "gt":
            if Fraction(c["c"]) >= 1:
                return True, "T4: cp>1 impossible / cp=1 abelian by definition"
        if inv == "k" and prop == "abelian" and c["direction"] == "gt":
            if Fraction(c["c"]) >= Fraction(c["n_ref"], 1) if "n_ref" in c else False:
                return True, "T4: k > n impossible"
        # T4b: z large implies abelian — z = n means abelian by definition —
        # z > n/2 implies z = n (index-2 subgroups are proper) hmm — that's a real
        # theorem (one-line-ish) — keep but note. not killed.
        # T5: hypothesis forces conclusion
        if prop in hyp:
            return True, "T5: hypothesis already contains conclusion"
        if "abelian" in hyp and prop in ("solvable", "nilpotent"):
            return True, "T5: abelian implies solvable/nilpotent definitionally"
        if "cyclic" in hyp and prop in ("abelian", "solvable", "nilpotent"):
            return True, "T5: cyclic implies these definitionally"
        if "nilpotent" in hyp and prop == "solvable":
            return True, "T5: nilpotent implies solvable definitionally"
    return False, None


# ---------- redundancy ----------

def redundancy_filter(cands, rows):
    """Dalmatian-style: keep c only if strictly tighter than every other surviving
    conjecture with same target+hyp+direction on at least one in-domain row.
    Returns (kept, dropped_with_reasons)."""
    bounds = [c for c in cands if c["form"] == "B" and c["direction"] == "le"]
    others = [c for c in cands if not (c["form"] == "B" and c["direction"] == "le")]
    kept = []
    dropped = []
    groups = {}
    for c in bounds:
        key = (c["target"], tuple(sorted(c["hyp"])), c["direction"])
        groups.setdefault(key, []).append(c)
    for key, group in groups.items():
        if len(group) == 1:
            kept.extend(group)
            continue
        # precompute slack profiles on a sample of in-domain rows
        profiles = {}
        for i, c in enumerate(group):
            prof = []
            for row in rows:
                if not G.row_in_hyp(row, tuple(c["hyp"])):
                    continue
                fv = G.eval_feature(tuple(c["feat"]), row)
                if fv is None or not math.isfinite(fv):
                    continue
                lhs = float(Fraction(c["m"])) * fv + float(Fraction(c["b"]))
                prof.append((id(row), lhs))
            profiles[i] = dict(prof)
        dominated = set()
        for i in range(len(group)):
            for j in range(len(group)):
                if i == j or j in dominated:
                    continue
                pi, pj = profiles[i], profiles[j]
                common = set(pi) & set(pj)
                if len(common) < 5:
                    continue
                # j dominates i if pj <= pi everywhere and strictly < somewhere
                le_all = all(pj[r] <= pi[r] + 1e-9 for r in common)
                lt_some = any(pj[r] < pi[r] - 1e-9 for r in common)
                if le_all and lt_some:
                    dominated.add(i)
                    break
        for i, c in enumerate(group):
            if i in dominated:
                dropped.append((c, "redundant: dominated by tighter surviving bound"))
            else:
                kept.append(c)
    return kept + others, dropped


def funnel(cands_raw, train_rows, test_rows, stress_rows):
    """full funnel; returns stages dict with per-candidate fates"""
    stages = {"generated": len(cands_raw)}
    # fit
    fitted = []
    for c in cands_raw:
        c2 = fit_candidate(dict(c), train_rows)
        if c2 is not None:
            fitted.append(c2)
    stages["fitted_on_training"] = len(fitted)
    # falsification on test + stress
    survivors = []
    falsified = []
    evalrows = test_rows + stress_rows
    for c in fitted:
        res = eval_on_rows(c, evalrows)
        c["test_scope"] = res["n_scope"]
        c["test_fails"] = res["n_fail"]
        if res["n_fail"] > 0:
            smallest = min(res["fails"])
            falsified.append((c, smallest))
            c["fate"] = f"falsified at {smallest}"
        else:
            survivors.append(c)
    stages["survived_falsification"] = len(survivors)
    stages["falsified"] = len(falsified)
    # triviality
    nontriv = []
    triv = []
    for c in survivors:
        killed, rule = triviality_check(c)
        if killed:
            triv.append((c, rule))
            c["fate"] = f"definitional: {rule}"
        else:
            nontriv.append(c)
    stages["survived_triviality"] = len(nontriv)
    stages["definitional_killed"] = len(triv)
    # redundancy
    kept, dropped = redundancy_filter(nontriv, train_rows + test_rows)
    for c, _r in dropped:
        c["fate"] = "redundant"
    stages["survived_redundancy"] = len(kept)
    stages["redundant_dropped"] = len(dropped)
    # significance
    for c in kept:
        ts = touch_stats(c, train_rows + test_rows)
        c["touch"] = ts["touch"]
        c["near"] = ts["near"]
    return stages, kept, falsified, triv, dropped
