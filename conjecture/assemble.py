"""Assemble raw GAP output CSVs into analysis tables with derived columns.

NA discipline: empty strings stay None (never 0). Junk-domain columns
(derived_length, nil_class, aut_order) are None outside their domain.
"""
import csv, os, math
from fractions import Fraction

NUMERIC_COLS = ["n", "k", "z", "gprime", "abelianization", "exponent", "nr_subgroups",
                "nr_normal_subgroups", "nr_maximal_subgroups", "nr_cyclic_subgroups",
                "nr_involutions", "nr_element_orders", "psi", "d_g", "derived_length",
                "nil_class", "frattini_order", "fitting_order", "sylow_min", "sylow_max",
                "aut_order", "tau2"]
DERIVED_NUMERIC = ["comm_prob", "psi_ratio", "subs_ratio"]
BOOL_COLS = ["abelian", "cyclic", "nilpotent", "supersolvable", "solvable", "perfect",
             "simple", "p_group", "normal_sylow", "even_order"]
CONDITIONAL_COLS = {"derived_length", "nil_class", "aut_order"}


def parse_int(s):
    s = (s or "").strip()
    if s == "":
        return None
    return int(s)


def parse_bool(s):
    return (s or "").strip().lower() == "true"


def phi(n):
    result = n
    p = 2
    x = n
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        p += 1
    if x > 1:
        result -= result // x
    return result


def psi_cyclic(n):
    """Sum of element orders of cyclic group C_n: sum over d|n of phi(d)*d."""
    total = 0
    for d in range(1, n + 1):
        if n % d == 0:
            total += phi(d) * d
    return total


def nr_subgroups_cyclic(n):
    """Number of subgroups of C_n = number of divisors."""
    return sum(1 for d in range(1, n + 1) if n % d == 0)


def load_rows(csv_paths, tag):
    rows = []
    for path in csv_paths:
        if not os.path.exists(path):
            continue
        with open(path, encoding="utf-8") as f:
            for r in csv.DictReader(f):
                row = {"order": int(r["order"]), "idx": int(r["idx"]), "set": tag}
                for col in NUMERIC_COLS:
                    if col in ("tau2",):
                        continue
                    row[col] = parse_int(r.get(col, ""))
                for col in BOOL_COLS:
                    if col == "even_order":
                        continue
                    row[col] = parse_bool(r.get(col, ""))
                # derived
                n = row["n"]
                row["tau2"] = (row["nr_involutions"] or 0) + 1
                row["even_order"] = (n % 2 == 0)
                row["comm_prob"] = row["k"] / n
                row["psi_ratio"] = row["psi"] / psi_cyclic(n)
                row["subs_ratio"] = row["nr_subgroups"] / nr_subgroups_cyclic(n) if row["nr_subgroups"] else None
                rows.append(row)
    return rows


def merge_aut(rows):
    d = os.path.join(os.path.dirname(__file__), "..", "data", "groups", "aut_raw")
    if not os.path.isdir(d):
        return rows
    vals = {}
    for fn in os.listdir(d):
        if not fn.endswith(".csv"):
            continue
        with open(os.path.join(d, fn), encoding="utf-8") as f:
            for r in csv.DictReader(f):
                if r.get("aut_order"):
                    vals[(int(r["order"]), int(r["idx"]))] = int(r["aut_order"])
    for row in rows:
        key = (row["order"], row["idx"])
        if key in vals:
            row["aut_order"] = vals[key]
    return rows


def load_training():
    d = os.path.join(os.path.dirname(__file__), "..", "data", "groups", "train_raw")
    paths = [os.path.join(d, fn) for fn in sorted(os.listdir(d)) if fn.endswith(".csv")]
    return merge_aut(load_rows(paths, "train"))


def load_test():
    d = os.path.join(os.path.dirname(__file__), "..", "data", "groups", "test_raw")
    if not os.path.isdir(d):
        return []
    paths = [os.path.join(d, fn) for fn in sorted(os.listdir(d)) if fn.endswith(".csv")]
    return merge_aut(load_rows(paths, "test"))


def load_stress():
    p = os.path.join(os.path.dirname(__file__), "..", "data", "groups", "stress.csv")
    return merge_aut(load_rows([p], "stress"))


if __name__ == "__main__":
    rows = load_training()
    print(f"training rows: {len(rows)}")
    na_dl = sum(1 for r in rows if r["derived_length"] is None)
    na_nc = sum(1 for r in rows if r["nil_class"] is None)
    print(f"NA derived_length: {na_dl} (non-solvable), NA nil_class: {na_nc} (non-nilpotent)")
    solv = sum(1 for r in rows if r["solvable"])
    nilp = sum(1 for r in rows if r["nilpotent"])
    print(f"solvable rows: {solv}, nilpotent rows: {nilp} — consistency: "
          f"{'OK' if na_dl == len(rows) - solv and na_nc == len(rows) - nilp else 'MISMATCH'}")
