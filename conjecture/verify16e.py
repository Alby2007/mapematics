#!/usr/bin/env python3
"""Exact small-library verification for Math Atlas Brief 16e.

All comparisons use fractions.Fraction.  GAP is used for group structure and
independent element-order sums; this script handles exact rational arithmetic,
merging, and reporting.
"""

import argparse
import csv
import json
import math
import os
import random
import shlex
import subprocess
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTDIR = ROOT / "data" / "verify_16e"
WORKDIR = OUTDIR / "work"
GAPLIB = ROOT / "conjecture" / "gap" / "verify16e_lib.g"

TARGET = Fraction(679, 2623)
T4_CUTOFF = Fraction(121, 521)
U_BOUND = Fraction(7, 43)
Z_BOUND = Fraction(7, 61)

T1_FIELDS = [
    "order", "idx", "r", "p_order", "p_cyclic", "p_normal", "f_order",
    "z_order", "action_nontrivial", "psiG", "psiP", "psiZ", "psiF",
    "psiFminusZ", "rhs", "formula_match",
]
T4_FIELDS = [
    "order", "idx", "r", "psi", "psic", "sylow_cyclic", "sylow_normal",
    "max_element_order", "min_cyclic_index", "index_lt_2r",
    "r_divides_index", "nilpotent",
]
EQ_FIELDS = ["order", "idx", "m", "gcd_m_63", "isomorphic_to_target_form"]


def wsl_path(path):
    p = str(Path(path).resolve()).replace("\\", "/")
    if len(p) >= 2 and p[1] == ":":
        return "/mnt/" + p[0].lower() + p[2:]
    return p


def bstr(x):
    return "true" if x else "false"


def parse_bool(x):
    return str(x).strip().lower() == "true"


def factorint(n):
    out = Counter()
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] += 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] += 1
    return out


def smallest_prime(n):
    if n < 2:
        return None
    return min(factorint(n))


def largest_prime(n):
    if n < 2:
        return None
    return max(factorint(n))


_phi_cache = {}
def phi(n):
    if n not in _phi_cache:
        ans = n
        for p in factorint(n):
            ans -= ans // p
        _phi_cache[n] = ans
    return _phi_cache[n]


_psic_cache = {}
def psi_cyclic(n):
    if n not in _psic_cache:
        _psic_cache[n] = sum(d * phi(d) for d in range(1, n + 1) if n % d == 0)
    return _psic_cache[n]


def hlm_f(q):
    return Fraction(((q * q - 1) * q + 1) * (q + 1), q**5 + 1)


def load_library():
    """Load the union of train/test/extension rows, keyed by SmallGroup id."""
    rows = {}
    files = 0
    physical_rows = 0
    for sub in ("train_raw", "test_raw", "ext_raw"):
        base = ROOT / "data" / "groups" / sub
        for path in sorted(base.glob("*.csv")):
            files += 1
            with path.open(newline="", encoding="utf-8") as f:
                for row in csv.DictReader(f):
                    physical_rows += 1
                    key = (int(row["order"]), int(row["idx"]))
                    if key in rows:
                        old = rows[key]
                        for col in ("psi", "nilpotent"):
                            if old[col] != row[col]:
                                raise RuntimeError(
                                    f"conflicting duplicate row for {key} in column {col}: "
                                    f"{old[col]} vs {row[col]}"
                                )
                    else:
                        rows[key] = row
    return rows, files, physical_rows


def write_ids(path, ids):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        for o, i in ids:
            f.write(f"{o},{i}\n")


def mixed_chunks(ids, chunk_size):
    ids = sorted(ids)
    nchunks = max(1, math.ceil(len(ids) / chunk_size))
    chunks = [[] for _ in range(nchunks)]
    # Round-robin avoids putting all expensive high orders in one chunk.
    for pos, item in enumerate(ids):
        chunks[pos % nchunks].append(item)
    return [c for c in chunks if c]


def gap_driver(mode, ids_path, out_path, done_path, tag):
    fn = {"t1": "RunT1Ids", "t4": "RunT4Ids", "eq": "RunEqualityIds"}[mode]
    driver = WORKDIR / f"driver_{tag}.g"
    body = (
        f'Read("{wsl_path(GAPLIB)}");\n'
        f'{fn}("{wsl_path(ids_path)}", "{wsl_path(out_path)}");\n'
        f'PrintTo("{wsl_path(done_path)}", "done\\n");\n'
        "QUIT;\n"
    )
    driver.write_text(body, encoding="utf-8", newline="\n")
    return driver


def run_gap_jobs(jobs, maxpar=8, timeout_s=900):
    """Run jobs=(mode, ids_path, out_path, tag) in bounded parallel WSL/GAP."""
    pending = list(jobs)
    running = []
    completed = []
    failures = []
    while pending or running:
        while pending and len(running) < maxpar:
            mode, ids_path, out_path, tag = pending.pop(0)
            done_path = WORKDIR / f"{tag}.done"
            log_path = WORKDIR / f"{tag}.log"
            for p in (done_path, log_path, out_path):
                if p.exists():
                    p.unlink()
            driver = gap_driver(mode, ids_path, out_path, done_path, tag)
            cmd = (
                f"timeout {timeout_s} gap -q -b {shlex.quote(wsl_path(driver))} "
                f"> {shlex.quote(wsl_path(log_path))} 2>&1"
            )
            proc = subprocess.Popen(
                ["wsl", "-d", "Ubuntu", "--", "bash", "-c", cmd],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            running.append((proc, tag, time.time(), out_path, done_path, log_path))
            time.sleep(0.15)
        time.sleep(0.5)
        still = []
        for proc, tag, t0, out_path, done_path, log_path in running:
            if proc.poll() is None:
                still.append((proc, tag, t0, out_path, done_path, log_path))
                continue
            elapsed = time.time() - t0
            ok = proc.returncode == 0 and done_path.exists() and out_path.exists()
            if ok:
                completed.append(tag)
                print(f"  GAP {tag}: ok in {elapsed:.1f}s", flush=True)
            else:
                tail = ""
                if log_path.exists():
                    tail = "\n".join(log_path.read_text(errors="replace").splitlines()[-20:])
                failures.append((tag, proc.returncode, elapsed, tail))
                print(f"  GAP {tag}: FAILED rc={proc.returncode} in {elapsed:.1f}s", flush=True)
        running = still
    if failures:
        msg = ["GAP job failures:"]
        for tag, rc, elapsed, tail in failures:
            msg.append(f"--- {tag} rc={rc} after {elapsed:.1f}s ---\n{tail}")
        raise RuntimeError("\n".join(msg))
    return completed


def read_csv_rows(path):
    with open(path, newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def merge_parts(part_paths, final_path, expected_fields):
    rows = []
    seen = set()
    for path in part_paths:
        part_rows = read_csv_rows(path)
        for row in part_rows:
            if list(row.keys()) != expected_fields:
                raise RuntimeError(f"bad header in {path}: {list(row.keys())}")
            key = (int(row["order"]), int(row["idx"]))
            if key in seen:
                raise RuntimeError(f"duplicate output id {key}")
            seen.add(key)
            rows.append(row)
    rows.sort(key=lambda r: (int(r["order"]), int(r["idx"])))
    with open(final_path, "w", encoding="utf-8", newline="\n") as f:
        w = csv.DictWriter(f, fieldnames=expected_fields, lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    return rows


def intify(row, cols):
    out = dict(row)
    for c in cols:
        out[c] = int(out[c])
    for c in ("p_cyclic", "p_normal", "action_nontrivial", "formula_match",
              "sylow_cyclic", "sylow_normal", "index_lt_2r", "r_divides_index",
              "nilpotent", "isomorphic_to_target_form"):
        if c in out:
            out[c] = parse_bool(out[c])
    return out


def row_ref(row):
    return f"SmallGroup({row['order']},{row['idx']})"


def write_csv(path, fields, rows):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        w = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def prepare_jobs(lib_rows):
    all_ids = sorted(lib_rows)

    q3_ids = []
    for key, row in lib_rows.items():
        n, _idx = key
        q = smallest_prime(n)
        if (n % 2 == 1 and q == 3 and n % 9 == 0
                and not parse_bool(row["nilpotent"])):
            q3_ids.append(key)
    q3_ids.sort()

    eq_ids = []
    for key, row in lib_rows.items():
        n, _idx = key
        q = smallest_prime(n)
        if n % 2 == 0 or q is None or n % (q * q) != 0 or parse_bool(row["nilpotent"]):
            continue
        ratio = Fraction(int(row["psi"]), psi_cyclic(n))
        if ratio == TARGET:
            eq_ids.append(key)
    eq_ids.sort()

    jobs = []
    t1_parts = []
    for j, chunk in enumerate(mixed_chunks(all_ids, 250)):
        ids_path = WORKDIR / f"t1_ids_{j:03d}.csv"
        out_path = WORKDIR / f"t1_part_{j:03d}.csv"
        write_ids(ids_path, chunk)
        tag = f"t1_{j:03d}"
        jobs.append(("t1", ids_path, out_path, tag))
        t1_parts.append(out_path)

    t4_parts = []
    for j, chunk in enumerate(mixed_chunks(q3_ids, 100)):
        ids_path = WORKDIR / f"t4_ids_{j:03d}.csv"
        out_path = WORKDIR / f"t4_part_{j:03d}.csv"
        write_ids(ids_path, chunk)
        tag = f"t4_{j:03d}"
        jobs.append(("t4", ids_path, out_path, tag))
        t4_parts.append(out_path)

    eq_ids_path = WORKDIR / "eq_ids.csv"
    eq_out_path = WORKDIR / "eq_part.csv"
    write_ids(eq_ids_path, eq_ids)
    jobs.append(("eq", eq_ids_path, eq_out_path, "eq_000"))
    return jobs, t1_parts, t4_parts, eq_out_path, q3_ids, eq_ids


def build_t2(t1_rows):
    fields = [
        "order", "idx", "r", "p_order", "f_order", "z_order", "u", "z", "c",
        "psi_ratio", "rearranged", "u_ok", "z_ok", "c_ok", "formula_ok",
        "psiG", "psiP", "psiZ", "psiF", "psic_f", "psic_g",
    ]
    out = []
    violations = []
    for row in t1_rows:
        n = row["order"]
        q = smallest_prime(n)
        if not (n % 2 == 1 and q == 3 and n % 9 == 0 and row["action_nontrivial"]):
            continue
        psic_f = psi_cyclic(row["f_order"])
        psic_g = psi_cyclic(n)
        u = Fraction(row["p_order"], row["psiP"])
        z = Fraction(row["psiZ"], psic_f)
        c = Fraction(row["psiF"], psic_f)
        psi_ratio = Fraction(row["psiG"], psic_g)
        rearranged = (1 - u) * z + u * c
        rec = {
            "order": n, "idx": row["idx"], "r": row["r"],
            "p_order": row["p_order"], "f_order": row["f_order"],
            "z_order": row["z_order"],
            "u": str(u), "z": str(z), "c": str(c),
            "psi_ratio": str(psi_ratio), "rearranged": str(rearranged),
            "u_ok": bstr(u <= U_BOUND), "z_ok": bstr(z <= Z_BOUND),
            "c_ok": bstr(c <= 1), "formula_ok": bstr(psi_ratio == rearranged),
            "psiG": row["psiG"], "psiP": row["psiP"], "psiZ": row["psiZ"],
            "psiF": row["psiF"], "psic_f": psic_f, "psic_g": psic_g,
        }
        out.append(rec)
        if not all(parse_bool(rec[k]) for k in ("u_ok", "z_ok", "c_ok", "formula_ok")):
            violations.append(rec)
    write_csv(OUTDIR / "t2_component_bounds.csv", fields, out)

    def maxima(col):
        if not out:
            return {"value": None, "groups": []}
        val = max(Fraction(r[col]) for r in out)
        groups = [row_ref(r) for r in out if Fraction(r[col]) == val]
        return {"value": str(val), "groups": groups, "group_count": len(groups)}

    return out, {
        "groups_checked": len(out),
        "violations_count": len(violations),
        "violations": violations,
        "maxima": {"u": maxima("u"), "z": maxima("z"), "psi_prime": maxima("psi_ratio")},
    }


def build_t3(lib_rows, eq_gap_rows):
    eq_map = {(int(r["order"]), int(r["idx"])): intify(r, ["order", "idx", "m", "gcd_m_63"])
              for r in eq_gap_rows}
    fields = [
        "order", "idx", "q", "psi", "psic", "psi_ratio", "bound_ok",
        "is_equality", "f_q", "hlm_bound_ok", "m", "gcd_m_63",
        "isomorphic_to_target_form", "expected_echo_form",
    ]
    rows = []
    for (n, idx), librow in sorted(lib_rows.items()):
        q = smallest_prime(n)
        if n % 2 == 0 or q is None or n % (q * q) != 0 or parse_bool(librow["nilpotent"]):
            continue
        psi = int(librow["psi"])
        psic = psi_cyclic(n)
        ratio = Fraction(psi, psic)
        iseq = ratio == TARGET
        fq = hlm_f(q) if q >= 5 else None
        rec = {
            "order": n, "idx": idx, "q": q, "psi": psi, "psic": psic,
            "psi_ratio": str(ratio), "bound_ok": bstr(ratio <= TARGET),
            "is_equality": bstr(iseq),
            "f_q": str(fq) if fq is not None else "",
            "hlm_bound_ok": bstr(ratio <= fq) if fq is not None else "",
            "m": "", "gcd_m_63": "", "isomorphic_to_target_form": "",
            "expected_echo_form": "",
        }
        if iseq:
            if (n, idx) not in eq_map:
                raise RuntimeError(f"missing equality GAP row for {(n, idx)}")
            er = eq_map[(n, idx)]
            expected = er["gcd_m_63"] == 1 and er["isomorphic_to_target_form"]
            rec.update({
                "m": er["m"], "gcd_m_63": er["gcd_m_63"],
                "isomorphic_to_target_form": bstr(er["isomorphic_to_target_form"]),
                "expected_echo_form": bstr(expected),
            })
        rows.append(rec)
    write_csv(OUTDIR / "t3_bound_and_equality.csv", fields, rows)

    bound_violations = [r for r in rows if not parse_bool(r["bound_ok"])]
    equality_rows = [r for r in rows if parse_bool(r["is_equality"])]
    equality_shape_failures = [r for r in equality_rows if not parse_bool(r["expected_echo_form"])]
    hlm_violations = [r for r in rows if r["hlm_bound_ok"] and not parse_bool(r["hlm_bound_ok"])]

    q_report = {}
    for q in sorted({r["q"] for r in rows if r["q"] >= 5}):
        sub = [r for r in rows if r["q"] == q]
        mx = max(Fraction(r["psi_ratio"]) for r in sub)
        groups = [row_ref(r) for r in sub if Fraction(r["psi_ratio"]) == mx]
        q_report[str(q)] = {
            "groups_checked": len(sub),
            "max_psi_prime": str(mx),
            "max_groups": groups,
            "f_q": str(hlm_f(q)),
            "max_le_f_q": mx <= hlm_f(q),
        }

    return rows, {
        "groups_checked": len(rows),
        "bound": str(TARGET),
        "violations_count": len(bound_violations),
        "violations": bound_violations,
        "equality_count": len(equality_rows),
        "equality_groups": [
            {
                "group": row_ref(r), "order": r["order"], "idx": r["idx"],
                "m": r["m"], "gcd_m_63": r["gcd_m_63"],
                "isomorphic_to_target_form": r["isomorphic_to_target_form"],
                "expected_echo_form": r["expected_echo_form"],
            }
            for r in equality_rows
        ],
        "equality_shape_failures": equality_shape_failures,
        "hlm_q_ge_5": q_report,
        "hlm_violations_count": len(hlm_violations),
        "hlm_violations": hlm_violations,
    }


def build_t4(t4_rows):
    rows = []
    for row in t4_rows:
        rct = intify(row, [
            "order", "idx", "r", "psi", "psic", "max_element_order",
            "min_cyclic_index",
        ])
        ratio = Fraction(rct["psi"], rct["psic"])
        if rct["sylow_cyclic"] and rct["sylow_normal"]:
            status = "both"
        elif rct["sylow_cyclic"]:
            status = "cyclic_only"
        elif rct["sylow_normal"]:
            status = "normal_only"
        else:
            status = "neither"
        rct["psi_ratio"] = str(ratio)
        rct["above_cutoff"] = ratio > T4_CUTOFF
        rct["sylow_status"] = status
        rows.append(rct)

    fields = [
        "order", "idx", "psi_ratio", "r", "sylow_cyclic", "sylow_normal",
        "sylow_status", "max_element_order", "min_cyclic_index",
        "index_lt_2r", "r_divides_index", "above_cutoff", "psi", "psic",
        "nilpotent",
    ]
    csv_rows = []
    for r in rows:
        c = dict(r)
        for b in ("sylow_cyclic", "sylow_normal", "index_lt_2r", "r_divides_index",
                  "above_cutoff", "nilpotent"):
            c[b] = bstr(c[b])
        csv_rows.append(c)
    write_csv(OUTDIR / "t4_reduction_probe.csv", fields, csv_rows)

    high = [r for r in rows if r["above_cutoff"]]
    statuses = ("both", "cyclic_only", "normal_only", "neither")
    status_counts = {s: 0 for s in statuses}
    cross = Counter()
    index_matrix = defaultdict(Counter)
    for r in high:
        status_counts[r["sylow_status"]] += 1
        cross[(r["sylow_status"], r["index_lt_2r"], r["r_divides_index"])] += 1
        index_matrix[r["sylow_status"]][f"index_lt_2r={r['index_lt_2r']}"] += 1
        index_matrix[r["sylow_status"]][f"r_divides_index={r['r_divides_index']}"] += 1

    high_failures = [r for r in high if r["sylow_status"] != "both"]
    below_failures = [r for r in rows if not r["above_cutoff"] and r["sylow_status"] != "both"]
    largest_below = None
    if below_failures:
        mx = max(Fraction(r["psi_ratio"]) for r in below_failures)
        largest_below = {
            "psi_ratio": str(mx),
            "groups": [
                {
                    "group": row_ref(r), "order": r["order"], "idx": r["idx"],
                    "r": r["r"], "sylow_status": r["sylow_status"],
                    "sylow_cyclic": r["sylow_cyclic"], "sylow_normal": r["sylow_normal"],
                    "min_cyclic_index": r["min_cyclic_index"],
                    "index_lt_2r": r["index_lt_2r"],
                    "r_divides_index": r["r_divides_index"],
                }
                for r in below_failures if Fraction(r["psi_ratio"]) == mx
            ],
        }

    def slim(r):
        return {
            "group": row_ref(r), "order": r["order"], "idx": r["idx"],
            "psi_ratio": r["psi_ratio"], "r": r["r"],
            "sylow_cyclic": r["sylow_cyclic"], "sylow_normal": r["sylow_normal"],
            "sylow_status": r["sylow_status"],
            "max_element_order": r["max_element_order"],
            "min_cyclic_index": r["min_cyclic_index"],
            "index_lt_2r": r["index_lt_2r"],
            "r_divides_index": r["r_divides_index"],
        }

    return rows, {
        "groups_scanned": len(rows),
        "cutoff": str(T4_CUTOFF),
        "high_cutoff_count": len(high),
        "status_counts_high": status_counts,
        "cross_counts_high": [
            {
                "sylow_status": status,
                "index_lt_2r": lt,
                "r_divides_index": div,
                "count": count,
            }
            for (status, lt, div), count in sorted(cross.items())
        ],
        "index_matrix_high": {
            status: dict(index_matrix[status]) for status in statuses if index_matrix[status]
        },
        "high_not_cyclic_and_normal_count": len(high_failures),
        "high_not_cyclic_and_normal": [slim(r) for r in high_failures],
        "below_cutoff_not_cyclic_and_normal_count": len(below_failures),
        "largest_below_cutoff_failure": largest_below,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--maxpar", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--use-existing", action="store_true",
                    help="reuse existing work/t1_part_* and work/t4_part_* outputs")
    args = ap.parse_args()

    OUTDIR.mkdir(parents=True, exist_ok=True)
    WORKDIR.mkdir(parents=True, exist_ok=True)

    lib_rows, lib_files, physical_rows = load_library()
    jobs, t1_parts, t4_parts, eq_out_path, q3_ids, eq_ids = prepare_jobs(lib_rows)

    if not args.use_existing:
        print(f"Running {len(jobs)} GAP jobs ({len(lib_rows)} library ids)...", flush=True)
        run_gap_jobs(jobs, maxpar=args.maxpar, timeout_s=args.timeout)
    else:
        print("Reusing existing GAP chunk outputs", flush=True)

    t1_raw = merge_parts(t1_parts, OUTDIR / "t1_formula_check.csv", T1_FIELDS)
    t1_rows = [intify(r, ["order", "idx", "r", "p_order", "f_order", "z_order",
                          "psiG", "psiP", "psiZ", "psiF", "psiFminusZ", "rhs"])
               for r in t1_raw]
    mismatches = [r for r in t1_rows if not r["formula_match"]]

    psi_crosscheck_mismatches = []
    for r in t1_rows:
        key = (r["order"], r["idx"])
        if int(lib_rows[key]["psi"]) != r["psiG"]:
            psi_crosscheck_mismatches.append({
                "group": row_ref(r), "library_psi": lib_rows[key]["psi"], "scan_psi": r["psiG"],
            })

    t2_rows, t2_summary = build_t2(t1_rows)

    t4_raw = merge_parts(t4_parts, OUTDIR / "t4_reduction_probe.csv.tmp", T4_FIELDS)
    eq_rows = read_csv_rows(eq_out_path)

    t3_rows, t3_summary = build_t3(lib_rows, eq_rows)
    t4_rows_typed = [intify(r, ["order", "idx", "r", "psi", "psic",
                                "max_element_order", "min_cyclic_index"])
                     for r in t4_raw]
    t4_rows, t4_summary = build_t4(t4_rows_typed)
    tmp_t4 = OUTDIR / "t4_reduction_probe.csv.tmp"
    if tmp_t4.exists():
        tmp_t4.unlink()

    if len(t4_rows) != len(q3_ids):
        raise RuntimeError(f"T4 row count {len(t4_rows)} != expected {len(q3_ids)}")
    missing_t4 = sorted(set(q3_ids) - {(r["order"], r["idx"]) for r in t4_rows})
    if missing_t4:
        raise RuntimeError(f"T4 missing ids: {missing_t4[:20]}")
    psi_t4_mismatches = []
    for r in t4_rows:
        key = (r["order"], r["idx"])
        if int(lib_rows[key]["psi"]) != r["psi"]:
            psi_t4_mismatches.append({
                "group": row_ref(r), "library_psi": lib_rows[key]["psi"], "scan_psi": r["psi"],
            })

    t1_summary = {
        "groups_checked": len(t1_rows),
        "mismatches_count": len(mismatches),
        "first_10_mismatches": mismatches[:10],
        "psi_crosscheck_mismatches_count": len(psi_crosscheck_mismatches),
        "psi_crosscheck_first_10": psi_crosscheck_mismatches[:10],
    }

    summary = {
        "brief": "16e",
        "generated_by": "conjecture/verify16e.py",
        "exact_arithmetic": "fractions.Fraction; no floating-point comparisons",
        "library": {
            "unique_groups": len(lib_rows),
            "csv_files": lib_files,
            "physical_rows_including_duplicates": physical_rows,
        },
        "target_bound": str(TARGET),
        "t1": t1_summary,
        "t2": t2_summary,
        "t3": t3_summary,
        "t4": t4_summary,
        "checks": {
            "t1_formula_ok": len(mismatches) == 0,
            "t1_library_psi_crosscheck_ok": len(psi_crosscheck_mismatches) == 0,
            "t2_component_bounds_ok": t2_summary["violations_count"] == 0,
            "t3_bound_ok": t3_summary["violations_count"] == 0,
            "t3_equality_shape_ok": len(t3_summary["equality_shape_failures"]) == 0,
            "t3_hlm_q_ge_5_ok": t3_summary["hlm_violations_count"] == 0,
            "t4_library_psi_crosscheck_ok": len(psi_t4_mismatches) == 0,
        },
    }
    summary["checks"]["t1_t3_all_ok"] = all([
        summary["checks"]["t1_formula_ok"],
        summary["checks"]["t1_library_psi_crosscheck_ok"],
        summary["checks"]["t2_component_bounds_ok"],
        summary["checks"]["t3_bound_ok"],
        summary["checks"]["t3_equality_shape_ok"],
        summary["checks"]["t3_hlm_q_ge_5_ok"],
    ])

    with open(OUTDIR / "summary.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")

    print("T1 checked", len(t1_rows), "mismatches", len(mismatches), flush=True)
    print("T2 checked", t2_summary["groups_checked"], "violations", t2_summary["violations_count"], flush=True)
    print("T3 checked", t3_summary["groups_checked"], "violations", t3_summary["violations_count"],
          "equality", t3_summary["equality_count"], flush=True)
    print("T4 scanned", t4_summary["groups_scanned"], "high", t4_summary["high_cutoff_count"],
          "high-not-both", t4_summary["high_not_cyclic_and_normal_count"], flush=True)
    print("summary:", OUTDIR / "summary.json", flush=True)
    return 0 if summary["checks"]["t1_t3_all_ok"] else 2


if __name__ == "__main__":
    sys.exit(main())
