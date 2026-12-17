"""Validate GAP-computed invariants against hand-computed values for named small groups.
Brief requirement: spot-checks for S3, Q8, A4, A5, D8, C2xC2.

Hand-computed expected values (standard references):
- S3 = SmallGroup(6,1): symmetric group on 3 letters
- Q8 = SmallGroup(8,4): quaternion group
- D8 = SmallGroup(8,3): dihedral of order 8
- C2xC2 = SmallGroup(4,2): Klein four
- A4 = SmallGroup(12,3)
- A5 = SmallGroup(60,5)
"""
import csv, sys

EXPECTED = {
    (6, 1): dict(  # S3
        k=3, z=1, gprime=3, abelianization=2, exponent=6,
        nr_subgroups=6, nr_normal_subgroups=3, nr_maximal_subgroups=4,
        nr_cyclic_subgroups=5, nr_involutions=3, nr_element_orders=3,
        psi=13, d_g=2, derived_length=2, nil_class=None,  # not nilpotent -> NA
        frattini_order=1, fitting_order=3,
        abelian=False, cyclic=False, nilpotent=False, solvable=True, perfect=False,
        simple=False, p_group=False,
    ),
    (8, 4): dict(  # Q8
        k=5, z=2, gprime=2, abelianization=4, exponent=4,
        nr_subgroups=6, nr_normal_subgroups=6, nr_maximal_subgroups=3,
        nr_cyclic_subgroups=5, nr_involutions=1, nr_element_orders=3,
        psi=27, d_g=2, derived_length=2, nil_class=2,
        frattini_order=2, fitting_order=8,
        abelian=False, cyclic=False, nilpotent=True, solvable=True,
    ),
    (8, 3): dict(  # D8 dihedral order 8
        k=5, z=2, gprime=2, abelianization=4, exponent=4,
        nr_subgroups=10, nr_normal_subgroups=6, nr_maximal_subgroups=3,
        nr_involutions=5, nr_element_orders=3,
        psi=19, d_g=2, nil_class=2,
        abelian=False, nilpotent=True,
    ),
    (4, 2): dict(  # C2 x C2
        k=4, z=4, gprime=1, abelianization=4, exponent=2,
        nr_subgroups=5, nr_normal_subgroups=5, nr_maximal_subgroups=3,
        nr_cyclic_subgroups=4, nr_involutions=3, nr_element_orders=2,
        psi=7, d_g=2, derived_length=1, nil_class=1,
        abelian=True, cyclic=False, nilpotent=True,
    ),
    (12, 3): dict(  # A4
        k=4, z=1, gprime=4, abelianization=3, exponent=6,
        nr_involutions=3, nr_element_orders=3,
        psi=31, d_g=2, derived_length=2, nil_class=None,
        abelian=False, nilpotent=False, solvable=True, perfect=False,
    ),
    (60, 5): dict(  # A5
        k=5, z=1, gprime=60, abelianization=1, exponent=30,
        nr_involutions=15, nr_element_orders=4,
        psi=211, d_g=2, nil_class=None,
        abelian=False, nilpotent=False, solvable=False, perfect=True, simple=True,
    ),
}


def validate(csv_paths):
    rows = {}
    for path in csv_paths:
        with open(path, encoding="utf-8") as f:
            for row in csv.DictReader(f):
                rows[(int(row["order"]), int(row["idx"]))] = row
    failures = []
    checked = 0
    for key, exp in EXPECTED.items():
        if key not in rows:
            failures.append(f"{key}: MISSING from output")
            continue
        row = rows[key]
        for inv, want in exp.items():
            got_raw = row.get(inv, "")
            checked += 1
            if want is None:
                # NA expected (junk-value policy: empty, not 0)
                if got_raw != "":
                    failures.append(f"{key} {inv}: expected NA(empty), got {got_raw!r}")
                continue
            if isinstance(want, bool):
                got = got_raw.strip().lower() == "true"
                if got != want:
                    failures.append(f"{key} {inv}: expected {want}, got {got_raw!r}")
            else:
                try:
                    got = int(got_raw)
                except ValueError:
                    failures.append(f"{key} {inv}: unparseable {got_raw!r}")
                    continue
                if got != want:
                    failures.append(f"{key} {inv}: expected {want}, got {got}")
    return failures, checked


if __name__ == "__main__":
    fails, n = validate(sys.argv[1:])
    print(f"checked {n} invariant-values")
    if fails:
        print(f"VALIDATION FAILURES ({len(fails)}):")
        for f_ in fails:
            print(" ", f_)
        sys.exit(1)
    print("ALL VALIDATION CHECKS PASS")
