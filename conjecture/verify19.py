#!/usr/bin/env python3
"""Exact small-library vacuity screen for Math Atlas Brief 19.

GAP enumerates the Small Groups Library and performs the structural searches.
Python independently rechecks the exact cyclic arithmetic and rational bounds,
merges the chunk outputs, and writes data/verify_19/summary.json.
"""

import argparse
import csv
import hashlib
import json
import math
import shlex
import shutil
import subprocess
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTDIR = ROOT / "data" / "verify_19"
WORKDIR = OUTDIR / "work"
GAPLIB = ROOT / "conjecture" / "gap" / "verify19_lib.g"

AAI_FIELDS = [
    "order", "idx", "psi", "psic", "is_cyclic", "aai_ok", "strict_noncyclic_ok",
]
THM9_FIELDS = [
    "order", "idx", "minfac", "is_cyclic", "psi_ratio", "hlmf", "applicable", "thm9_ok",
]
THM31_FIELDS = [
    "order", "idx", "r", "qualifying_pairs", "applicable", "p_order", "p_normal",
    "p_cyclic", "nilpotent", "complement_reps", "cyclic_complement_exists",
    "case3_needed", "case3_found", "case3_alpha", "case3_k", "case3_a_pos",
    "case3_b_pos", "case3_y_pos", "case3_reason", "statement_ok",
    "stronger_true_count", "stronger_false_count", "stronger_false_x_positions",
    "statement_failure_x_positions", "failure_reason",
]


def wsl_path(path):
    p = str(Path(path).resolve()).replace("\\", "/")
    if len(p) >= 2 and p[1] == ":":
        return "/mnt/" + p[0].lower() + p[2:]
    return p


def parse_bool(x):
    return str(x).strip().lower() == "true"


def bstr(x):
    return "true" if x else "false"


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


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
    fac = factorint(n)
    return min(fac) if fac else None


def largest_prime(n):
    fac = factorint(n)
    return max(fac) if fac else None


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
    return Fraction(q**4 + q**3 - q**2 + 1, q**5 + 1)


def run_wsl_gap_script(script_path, timeout=120):
    cmd = f"timeout {timeout} gap -q -b {shlex.quote(wsl_path(script_path))}"
    return subprocess.run(
        ["wsl", "-d", "Ubuntu", "--", "bash", "-c", cmd],
        text=True,
        capture_output=True,
        check=False,
    )


def get_order_counts():
    script = WORKDIR / "count_orders.g"
    script.write_text(
        'for n in [1..2000] do Print(n, ",", NrSmallGroups(n), "\\n"); od;\nQUIT;\n',
        encoding="utf-8",
        newline="\n",
    )
    res = run_wsl_gap_script(script)
    if res.returncode != 0:
        raise RuntimeError(f"GAP order-count run failed:\n{res.stdout}\n{res.stderr}")
    counts = {}
    for line in res.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        n_s, count_s = line.split(",")
        counts[int(n_s)] = int(count_s)
    if sorted(counts) != list(range(1, 2001)):
        raise RuntimeError("incomplete NrSmallGroups output")
    return counts


def get_gap_version():
    script = WORKDIR / "version.g"
    script.write_text('Print(GAPInfo.Version, "\\n");\nQUIT;\n', encoding="utf-8", newline="\n")
    res = run_wsl_gap_script(script)
    if res.returncode != 0:
        return "unknown"
    return res.stdout.strip().splitlines()[0]


def domain_ids(counts):
    ids = []
    orders = list(range(1, 501)) + [n for n in range(501, 2001) if n % 2 == 1]
    for n in orders:
        for idx in range(1, counts[n] + 1):
            ids.append((n, idx))
    return ids


def mixed_chunks(ids, chunk_size):
    ids = sorted(ids)
    nchunks = max(1, math.ceil(len(ids) / chunk_size))
    chunks = [[] for _ in range(nchunks)]
    for pos, item in enumerate(ids):
        chunks[pos % nchunks].append(item)
    return [c for c in chunks if c]


def write_ids(path, ids):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        for o, i in ids:
            f.write(f"{o},{i}\n")


def gap_driver(ids_path, aai_path, thm9_path, thm31_path, done_path, tag):
    driver = WORKDIR / f"driver_{tag}.g"
    body = (
        f'Read("{wsl_path(GAPLIB)}");\n'
        f'RunVerify19Ids("{wsl_path(ids_path)}", "{wsl_path(aai_path)}", '
        f'"{wsl_path(thm9_path)}", "{wsl_path(thm31_path)}");\n'
        f'PrintTo("{wsl_path(done_path)}", "done\\n");\n'
        "QUIT;\n"
    )
    driver.write_text(body, encoding="utf-8", newline="\n")
    return driver


def run_gap_jobs(jobs, maxpar=8, timeout_s=600):
    pending = list(jobs)
    running = []
    failures = []
    completed = []
    while pending or running:
        while pending and len(running) < maxpar:
            tag, ids_path, aai_path, thm9_path, thm31_path = pending.pop(0)
            done_path = WORKDIR / f"{tag}.done"
            log_path = WORKDIR / f"{tag}.log"
            for p in (done_path, log_path, aai_path, thm9_path, thm31_path):
                if p.exists():
                    p.unlink()
            driver = gap_driver(ids_path, aai_path, thm9_path, thm31_path, done_path, tag)
            cmd = (
                f"timeout {timeout_s} gap -q -b {shlex.quote(wsl_path(driver))} "
                f"> {shlex.quote(wsl_path(log_path))} 2>&1"
            )
            proc = subprocess.Popen(
                ["wsl", "-d", "Ubuntu", "--", "bash", "-c", cmd],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            running.append((proc, tag, time.time(), done_path, log_path,
                            (aai_path, thm9_path, thm31_path)))
            time.sleep(0.08)
        time.sleep(0.35)
        still = []
        for proc, tag, t0, done_path, log_path, outs in running:
            if proc.poll() is None:
                still.append((proc, tag, t0, done_path, log_path, outs))
                continue
            elapsed = time.time() - t0
            ok = proc.returncode == 0 and done_path.exists() and all(p.exists() for p in outs)
            if ok:
                completed.append(tag)
                print(f"  GAP {tag}: ok in {elapsed:.1f}s ({len(completed)}/{len(jobs)})", flush=True)
            else:
                tail = ""
                if log_path.exists():
                    tail = "\n".join(log_path.read_text(errors="replace").splitlines()[-30:])
                failures.append((tag, proc.returncode, elapsed, tail))
                print(f"  GAP {tag}: FAILED rc={proc.returncode} in {elapsed:.1f}s", flush=True)
        running = still
    if failures:
        msg = ["GAP job failures:"]
        for tag, rc, elapsed, tail in failures:
            msg.append(f"--- {tag} rc={rc} after {elapsed:.1f}s ---\n{tail}")
        raise RuntimeError("\n".join(msg))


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


def validate_domain(rows, expected, label):
    got = {(int(r["order"]), int(r["idx"])) for r in rows}
    if got != expected:
        missing = sorted(expected - got)[:10]
        extra = sorted(got - expected)[:10]
        raise RuntimeError(f"{label}: domain mismatch missing={missing} extra={extra}")


def analyze_aai(rows):
    failures = []
    strict_failures = []
    arithmetic_mismatches = []
    cyclic_equality_mismatches = []
    noncyclic = 0
    strict_holds = 0
    cyclic = 0
    for row in rows:
        n = int(row["order"])
        psi = int(row["psi"])
        psic = int(row["psic"])
        if psic != psi_cyclic(n):
            arithmetic_mismatches.append({**row, "python_psic": str(psi_cyclic(n))})
        cyc = parse_bool(row["is_cyclic"])
        if cyc:
            cyclic += 1
            if psi != psic:
                cyclic_equality_mismatches.append(row)
        else:
            noncyclic += 1
        if parse_bool(row["aai_ok"]) != (psi <= psic):
            arithmetic_mismatches.append({**row, "python_aai_ok": bstr(psi <= psic)})
        if not parse_bool(row["aai_ok"]):
            failures.append(row)
        if not cyc:
            strict = psi < psic
            if row["strict_noncyclic_ok"] != bstr(strict):
                arithmetic_mismatches.append({**row, "python_strict": bstr(strict)})
            if strict:
                strict_holds += 1
            else:
                strict_failures.append(row)
    return {
        "groups_scanned": len(rows),
        "cyclic_groups": cyclic,
        "noncyclic_groups": noncyclic,
        "failures_count": len(failures),
        "failures": failures,
        "strict_noncyclic_holds_count": strict_holds,
        "strict_failures_count": len(strict_failures),
        "strict_failures": strict_failures,
        "cyclic_equality_mismatches_count": len(cyclic_equality_mismatches),
        "cyclic_equality_mismatches": cyclic_equality_mismatches[:20],
        "arithmetic_mismatches_count": len(arithmetic_mismatches),
        "arithmetic_mismatches": arithmetic_mismatches[:20],
    }


def analyze_thm9(rows, aai_by_key):
    failures = []
    arithmetic_mismatches = []
    applicable = 0
    for row in rows:
        n = int(row["order"])
        cyc = parse_bool(row["is_cyclic"])
        q = smallest_prime(n)
        if n == 1:
            if row["minfac"] or row["applicable"] != "false":
                arithmetic_mismatches.append(row)
            continue
        psic = psi_cyclic(n)
        key = (n, int(row["idx"]))
        psi = int(aai_by_key[key]["psi"])
        ratio = Fraction(row["psi_ratio"])
        expected_ratio = Fraction(psi, psic)
        if ratio != expected_ratio:
            arithmetic_mismatches.append({**row, "python_ratio": str(expected_ratio)})
        hf = hlm_f(q)
        if Fraction(row["hlmf"]) != hf or int(row["minfac"]) != q:
            arithmetic_mismatches.append({**row, "python_hlmf": str(hf), "python_minfac": str(q)})
        if not cyc:
            applicable += 1
            ok = expected_ratio <= hf
            if row["thm9_ok"] != bstr(ok):
                arithmetic_mismatches.append({**row, "python_thm9_ok": bstr(ok)})
            if not parse_bool(row["thm9_ok"]):
                failures.append(row)
        elif row["thm9_ok"]:
            arithmetic_mismatches.append({**row, "python_thm9_ok": "blank for cyclic"})
    return {
        "groups_scanned": len(rows),
        "applicable_noncyclic_groups": applicable,
        "failures_count": len(failures),
        "failures": failures,
        "arithmetic_mismatches_count": len(arithmetic_mismatches),
        "arithmetic_mismatches": arithmetic_mismatches[:20],
    }


def positions(text):
    if not text:
        return []
    return [int(x) for x in text.split(";") if x]


def analyze_thm31(rows):
    failures = []
    consistency_mismatches = []
    applicable_groups = 0
    pairs = 0
    stronger_true_pairs = 0
    stronger_false_pairs = 0
    groups_all_stronger_true = 0
    groups_some_stronger_false = 0
    groups_all_stronger_false = 0
    case3_needed_groups = 0
    case3_found_groups = 0
    case3_rows = []
    groups_not_always_stronger = []

    for row in rows:
        n = int(row["order"])
        r = largest_prime(n)
        npairs = int(row["qualifying_pairs"])
        pairs += npairs
        app = parse_bool(row["applicable"])
        if app:
            applicable_groups += 1
        if app != (npairs > 0):
            consistency_mismatches.append({**row, "python_reason": "applicable != qualifying_pairs>0"})
        if npairs and int(row["r"]) != r:
            consistency_mismatches.append({**row, "python_r": str(r)})
        st = int(row["stronger_true_count"])
        sf = int(row["stronger_false_count"])
        if st + sf != npairs:
            consistency_mismatches.append({**row, "python_reason": "stronger counts do not sum to pairs"})
        if len(positions(row["stronger_false_x_positions"])) != sf:
            consistency_mismatches.append({**row, "python_reason": "stronger false positions count mismatch"})
        stronger_true_pairs += st
        stronger_false_pairs += sf
        if npairs:
            if sf == 0:
                groups_all_stronger_true += 1
            else:
                groups_not_always_stronger.append(row)
                groups_some_stronger_false += st > 0
                groups_all_stronger_false += st == 0
        if parse_bool(row["case3_needed"]):
            case3_needed_groups += 1
            case3_rows.append(row)
            if parse_bool(row["case3_found"]):
                case3_found_groups += 1
        if app and not parse_bool(row["statement_ok"]):
            failures.append(row)
            failpos = positions(row["statement_failure_x_positions"])
            if len(failpos) != npairs:
                consistency_mismatches.append({**row, "python_reason": "encoded failure positions incomplete"})

    return {
        "groups_scanned": len(rows),
        "groups_with_qualifying_pairs": applicable_groups,
        "vacuous_groups": len(rows) - applicable_groups,
        "pairs_tested": pairs,
        "failures_group_count": len(failures),
        "failures_pair_count": sum(int(r["qualifying_pairs"]) for r in failures),
        "failures": failures,
        "stronger_complement": {
            "true_pairs": stronger_true_pairs,
            "false_pairs": stronger_false_pairs,
            "groups_always_true": groups_all_stronger_true,
            "groups_not_always_true_count": len(groups_not_always_stronger),
            "groups_some_true_some_false": groups_some_stronger_false,
            "groups_all_false": groups_all_stronger_false,
            "groups_not_always_true_rows_first_100": groups_not_always_stronger[:100],
            "rows_note": "the complete row for every group is in thm31_screen.csv",
        },
        "case3": {
            "needed_groups": case3_needed_groups,
            "found_groups": case3_found_groups,
            "rows": case3_rows,
        },
        "consistency_mismatches_count": len(consistency_mismatches),
        "consistency_mismatches": consistency_mismatches[:20],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--maxpar", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--chunk-size", type=int, default=500)
    ap.add_argument("--use-existing", action="store_true")
    ap.add_argument("--keep-work", action="store_true")
    args = ap.parse_args()

    OUTDIR.mkdir(parents=True, exist_ok=True)
    if WORKDIR.exists() and not args.use_existing:
        shutil.rmtree(WORKDIR)
    WORKDIR.mkdir(parents=True, exist_ok=True)

    counts = get_order_counts()
    ids = domain_ids(counts)
    expected = set(ids)
    print(f"Domain groups: {len(ids)}", flush=True)

    chunks = mixed_chunks(ids, args.chunk_size)
    jobs = []
    aai_parts = []
    thm9_parts = []
    thm31_parts = []
    for j, chunk in enumerate(chunks):
        tag = f"v19_{j:03d}"
        ids_path = WORKDIR / f"ids_{j:03d}.csv"
        aai_path = WORKDIR / f"aai_part_{j:03d}.csv"
        thm9_path = WORKDIR / f"thm9_part_{j:03d}.csv"
        thm31_path = WORKDIR / f"thm31_part_{j:03d}.csv"
        write_ids(ids_path, chunk)
        jobs.append((tag, ids_path, aai_path, thm9_path, thm31_path))
        aai_parts.append(aai_path)
        thm9_parts.append(thm9_path)
        thm31_parts.append(thm31_path)

    if not args.use_existing:
        print(f"Running {len(jobs)} GAP jobs with parallelism {args.maxpar}", flush=True)
        run_gap_jobs(jobs, maxpar=args.maxpar, timeout_s=args.timeout)

    aai_rows = merge_parts(aai_parts, OUTDIR / "aai_screen.csv", AAI_FIELDS)
    thm9_rows = merge_parts(thm9_parts, OUTDIR / "thm9_screen.csv", THM9_FIELDS)
    thm31_rows = merge_parts(thm31_parts, OUTDIR / "thm31_screen.csv", THM31_FIELDS)

    validate_domain(aai_rows, expected, "aai")
    validate_domain(thm9_rows, expected, "thm9")
    validate_domain(thm31_rows, expected, "thm31")

    aai_summary = analyze_aai(aai_rows)
    aai_by_key = {(int(r["order"]), int(r["idx"])): r for r in aai_rows}
    thm9_summary = analyze_thm9(thm9_rows, aai_by_key)
    thm31_summary = analyze_thm31(thm31_rows)

    internal_errors = (
        aai_summary["arithmetic_mismatches_count"]
        + thm9_summary["arithmetic_mismatches_count"]
        + thm31_summary["consistency_mismatches_count"]
    )

    summary = {
        "brief": "math-atlas-brief-19 T1 vacuity screen",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "gap_version": get_gap_version(),
        "domain": {
            "description": "all SmallGroup(n,i) for 1 <= n <= 500, plus all odd n with 501 <= n <= 2000",
            "order_le_500_groups": sum(counts[n] for n in range(1, 501)),
            "odd_order_le_2000_groups": sum(counts[n] for n in range(1, 2001) if n % 2 == 1),
            "odd_order_501_to_2000_groups": sum(counts[n] for n in range(501, 2001) if n % 2 == 1),
            "union_groups": len(ids),
            "small_groups_library_note": "GAP's small-group library is complete for these orders; its order-1024 exception is outside this domain.",
        },
        "row_format_notes": {
            "thm31": "one row per group; qualifying_pairs counts all x with [G:<x>]=r. The encoded conclusion is independent of x after the group is fixed. statement_failure_x_positions lists every qualifying x for any failing group, and stronger_false_x_positions lists every x for which the stronger source-form complement inside <x> does not exist.",
            "positions": "x positions refer to the deterministic Elements(G) enumeration in this GAP 4.12.1 run; case3 a/b positions refer to Elements(P), and y position to Elements(F).",
        },
        "aai": aai_summary,
        "thm9": thm9_summary,
        "thm31": thm31_summary,
        "internal_validation": {
            "python_exact_arithmetic_mismatches": internal_errors,
            "status": "pass" if internal_errors == 0 else "fail",
        },
        "script_hashes_sha256": {
            "conjecture/verify19.py": sha256(Path(__file__).resolve()),
            "conjecture/gap/verify19_lib.g": sha256(GAPLIB),
        },
    }

    with open(OUTDIR / "summary.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")

    print(f"AAI failures: {aai_summary['failures_count']}", flush=True)
    print(f"Thm9 failures: {thm9_summary['failures_count']}", flush=True)
    print(
        f"Thm31 failures: {thm31_summary['failures_group_count']} groups, "
        f"{thm31_summary['failures_pair_count']} pairs",
        flush=True,
    )
    print(f"Thm31 qualifying pairs: {thm31_summary['pairs_tested']}", flush=True)
    print(f"Internal exact-arithmetic validation: {'pass' if internal_errors == 0 else 'FAIL'}", flush=True)

    if not args.keep_work:
        shutil.rmtree(WORKDIR)

    if internal_errors:
        raise RuntimeError("internal validation failed")


if __name__ == "__main__":
    main()
