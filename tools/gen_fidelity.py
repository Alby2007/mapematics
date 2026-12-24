#!/usr/bin/env python3
"""Generate docs/FIDELITY_STATEMENTS.md from docs/fidelity_map.tsv (Brief 91).

For every numbered item of the paper, the generated file shows the paper's
printed statement next to the verbatim Lean statement of each declaration the
map names, followed by every project definition those statements use
(transitively through project definitions).

How it works: the script writes a scratch Lean file into the gitignored
`tmp/fidelity/` directory at the repository root (outside the build), runs
`lake env lean` on it from `lean/`, and parses the output. The scratch file
imports every PsiQ2 module except Blueprint and AxiomAudit, as
`PsiQ2/fingerprint.sh` does.

For a theorem the Lean output is its statement (the type, as `#check @decl`
prints it). For a definition it is the type and the body (as `#print decl`
prints a definition). Proof terms of theorems are never printed.

Usage, from the repository root or from `lean/`:

    python3 tools/gen_fidelity.py           # regenerate docs/FIDELITY_STATEMENTS.md
    python3 tools/gen_fidelity.py --check   # fail if the map names a missing
                                            # declaration, if a section-10 name of
                                            # the paper is missing, or if the
                                            # generated file is out of date

`lean/PsiQ2/check.sh` runs the `--check` form.
"""

from __future__ import annotations

import glob
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = os.path.join(ROOT, "lean")
MAP = os.path.join(ROOT, "docs", "fidelity_map.tsv")
OUT = os.path.join(ROOT, "docs", "FIDELITY_STATEMENTS.md")
PAPER = os.path.join(ROOT, "paper", "Sophie Germain primes and the arithmetic input.md")
SCRATCH_DIR = os.path.join(ROOT, "tmp", "fidelity")
SCRATCH = os.path.join(SCRATCH_DIR, "Fidelity.lean")

ROLES = {"statement", "consequence", "hypothesis registration", "supporting"}


def read_map():
    rows = []
    with open(MAP, encoding="utf-8") as fh:
        for raw in fh:
            line = raw.rstrip("\n").rstrip("\r")
            if not line or line.startswith("#"):
                continue
            cols = line.split("\t")
            if cols[0] == "item":
                continue
            if len(cols) != 4:
                sys.exit(f"fidelity_map.tsv: expected 4 columns, got {len(cols)}: {line!r}")
            item, paras, decls, roles = cols
            decls = [d.strip() for d in decls.split(",") if d.strip()]
            roles = [r.strip() for r in roles.split(",") if r.strip()]
            if len(decls) != len(roles):
                sys.exit(f"fidelity_map.tsv: {item}: {len(decls)} declarations, {len(roles)} roles")
            for r in roles:
                if r not in ROLES:
                    sys.exit(f"fidelity_map.tsv: {item}: unknown role {r!r}")
            rows.append((item, int(paras), decls, roles))
    return rows


def paper_lines():
    with open(PAPER, encoding="utf-8") as fh:
        return fh.read().replace("\r\n", "\n").split("\n")


def paper_statement(lines, item, paras):
    """The printed statement: `paras` paragraphs starting at the bold label."""
    label = f"**{item}"
    start = None
    for i, line in enumerate(lines):
        if line.startswith(label + ".**") or line.startswith(label + "**"):
            start = i
            break
    if start is None:
        sys.exit(f"paper: label {label!r} not found")
    out, count, i = [], 0, start
    while i < len(lines) and count < paras:
        if lines[i].strip() == "":
            i += 1
            continue
        block = []
        while i < len(lines) and lines[i].strip() != "":
            block.append(lines[i])
            i += 1
        out.append("\n".join(block))
        count += 1
    return out


def section10_names(lines):
    """Every declaration-like identifier in the paper's section-10 list."""
    try:
        s = next(i for i, l in enumerate(lines) if l.startswith("## 10."))
        e = next(i for i, l in enumerate(lines) if l.startswith("## 11."))
    except StopIteration:
        sys.exit("paper: section 10 or 11 heading not found")
    names = []
    for line in lines[s:e]:
        if not line.startswith("- "):
            continue
        for tok in re.findall(r"(?<![/\w.])[A-Za-z][A-Za-z0-9_]*", line):
            if "_" in tok or re.search(r"[a-z][A-Z]", tok):
                if tok not in names:
                    names.append(tok)
    return names


def modules():
    mods = []
    for pattern in ("PsiQ2/*.lean", "PsiQ2/*/*.lean", "PsiQ2/*/*/*.lean"):
        for f in sorted(glob.glob(os.path.join(LEAN_DIR, pattern))):
            rel = os.path.relpath(f, LEAN_DIR).replace(os.sep, "/")[: -len(".lean")]
            mod = rel.replace("/", ".")
            if mod in ("PsiQ2.Blueprint", "PsiQ2.AxiomAudit"):
                continue
            mods.append(mod)
    return mods


LEAN_TEMPLATE = r"""
open Lean Meta Elab Command

/-- Auxiliary constants generated by the compiler are not shown. -/
def fidelityGenerated (n : Name) : Bool :=
  let s := n.toString
  s.contains "._proof_" || s.contains "._simp_" || s.contains ".eq_" ||
    s.contains ".match_" || s.contains ".proof_" || s.contains "._unary" ||
    s.contains ".congr_simp" || s.contains "._sunfold" || s.contains "._cstage"

def fidelityIsProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `PsiQ2
  | none => false

def fidelityPP (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => (o.insert `format.width (.ofNat 100)).insert `pp.universes (.ofBool false))
    (ppExpr e)
  return fmt.pretty 100

def fidelityMapped : List Name := [MAPPED]
def fidelitySection10 : List String := [SECTION10]

#eval show CommandElabM Unit from do
  let env ← getEnv
  -- section-10 names: existence only, resolved by their last component
  let mut lastIdx : Std.HashMap String (Array Name) := {}
  for (n, _) in env.constants.toList do
    if fidelityIsProject env n && !fidelityGenerated n then
      let s := n.componentsRev.head!.toString
      lastIdx := lastIdx.insert s ((lastIdx.getD s #[]).push n)
  for s in fidelitySection10 do
    match lastIdx.get? s with
    | some ns => IO.println s!"@@S10 {s} {ns.size}"
    | none => IO.println s!"@@S10MISSING {s}"
  -- mapped declarations and the project definitions they use
  let mut queue : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for n in fidelityMapped do
    match env.find? n with
    | none => IO.println s!"@@MISSING {n}"
    | some ci =>
      let ty ← liftTermElabM (fidelityPP ci.type)
      let kind := match ci with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | _ => "other"
      IO.println s!"@@DECL {n} {kind}"
      IO.println ty
      if let .defnInfo d := ci then
        let v ← liftTermElabM (fidelityPP d.value)
        IO.println "@@VALUE"
        IO.println v
      IO.println "@@END"
      let used := ci.type.getUsedConstants ++
        (match ci with | .defnInfo d => d.value.getUsedConstants | _ => #[])
      for c in used do
        if !seen.contains c then
          seen := seen.insert c
          queue := queue.push c
  let mut i := 0
  let mut defs : Array Name := #[]
  while i < queue.size do
    let c := queue[i]!
    i := i + 1
    if fidelityGenerated c || !fidelityIsProject env c then continue
    match env.find? c with
    | some (.defnInfo d) =>
      defs := defs.push c
      for c' in d.type.getUsedConstants ++ d.value.getUsedConstants do
        if !seen.contains c' then
          seen := seen.insert c'
          queue := queue.push c'
    | some (.inductInfo d) =>
      defs := defs.push c
      for c' in d.type.getUsedConstants do
        if !seen.contains c' then
          seen := seen.insert c'
          queue := queue.push c'
      for ctor in d.ctors do
        if let some ci := env.find? ctor then
          for c' in ci.type.getUsedConstants do
            if !seen.contains c' then
              seen := seen.insert c'
              queue := queue.push c'
    | _ => pure ()
  let sorted := defs.qsort (fun a b => a.toString < b.toString)
  for c in sorted do
    match env.find? c with
    | some (.defnInfo d) =>
      let ty ← liftTermElabM (fidelityPP d.type)
      let v ← liftTermElabM (fidelityPP d.value)
      IO.println s!"@@DEF {c}"
      IO.println ty
      IO.println "@@VALUE"
      IO.println v
      IO.println "@@END"
    | some (.inductInfo d) =>
      let ty ← liftTermElabM (fidelityPP d.type)
      IO.println s!"@@IND {c}"
      IO.println ty
      for ctor in d.ctors do
        if let some ci := env.find? ctor then
          let cty ← liftTermElabM (fidelityPP ci.type)
          IO.println s!"@@CTOR {ctor}"
          IO.println cty
      IO.println "@@END"
    | _ => pure ()
"""


def find_lake():
    lake = shutil.which("lake")
    if lake:
        return lake
    for cand in ("lake", "lake.exe"):
        p = os.path.join(ROOT, ".tools", "elan-home", "bin", cand)
        if os.path.exists(p):
            return p
    sys.exit("lake executable not found")


def run_lean(mapped, s10):
    os.makedirs(SCRATCH_DIR, exist_ok=True)
    body = LEAN_TEMPLATE.replace("[MAPPED]", "[" + ", ".join("`" + n for n in mapped) + "]")
    body = body.replace("[SECTION10]", "[" + ", ".join('"' + n + '"' for n in s10) + "]")
    with open(SCRATCH, "w", encoding="utf-8", newline="\n") as fh:
        for m in modules():
            fh.write(f"import {m}\n")
        fh.write(body)
    env = dict(os.environ)
    elan = os.path.join(ROOT, ".tools", "elan-home")
    if os.path.isdir(elan):
        env.setdefault("ELAN_HOME", elan)
        env["PATH"] = os.path.join(elan, "bin") + os.pathsep + env.get("PATH", "")
    proc = subprocess.run([find_lake(), "env", "lean", SCRATCH], cwd=LEAN_DIR, env=env,
                          capture_output=True, text=True, encoding="utf-8")
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout + proc.stderr)
        sys.exit("gen_fidelity: lean failed on the scratch file")
    return proc.stdout.replace("\r\n", "\n")


def parse(out):
    decls, defs, missing, s10missing = {}, [], [], []
    lines = out.split("\n")
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("@@S10MISSING "):
            s10missing.append(line.split()[1])
            i += 1
        elif line.startswith("@@MISSING "):
            missing.append(line.split()[1])
            i += 1
        elif line.startswith(("@@DECL ", "@@DEF ", "@@IND ")):
            tag, name = line.split()[0], line.split()[1]
            kind = line.split()[2] if tag == "@@DECL" else ("def" if tag == "@@DEF" else "inductive")
            i += 1
            ty, val, ctors, cur = [], [], [], "ty"
            while i < len(lines) and lines[i] != "@@END":
                l = lines[i]
                if l == "@@VALUE":
                    cur = "val"
                elif l.startswith("@@CTOR "):
                    ctors.append([l.split()[1], []])
                    cur = "ctor"
                elif cur == "ty":
                    ty.append(l)
                elif cur == "val":
                    val.append(l)
                else:
                    ctors[-1][1].append(l)
                i += 1
            i += 1
            entry = (name, kind, "\n".join(ty), "\n".join(val), [(c, "\n".join(t)) for c, t in ctors])
            if tag == "@@DECL":
                decls[name] = entry
            else:
                defs.append(entry)
        else:
            i += 1
    return decls, defs, missing, s10missing


def lean_block(entry):
    name, kind, ty, val, ctors = entry
    if kind == "theorem":
        return f"theorem {name} :\n{indent(ty)}"
    if kind == "inductive":
        s = f"inductive {name} : {ty}"
        for c, t in ctors:
            s += f"\n| {c} :\n{indent(t, 4)}"
        return s
    if val:
        return f"def {name} :\n{indent(ty)} :=\n{indent(val)}"
    return f"{kind} {name} :\n{indent(ty)}"


def indent(s, n=2):
    return "\n".join((" " * n + l) if l else l for l in s.split("\n"))


def render(rows, plines, decls, defs):
    out = []
    out.append("# Statement fidelity: paper statements against Lean statements")
    out.append("")
    out.append("Generated by `tools/gen_fidelity.py` from `docs/fidelity_map.tsv`; do not edit by hand.")
    out.append("`lean/PsiQ2/check.sh` regenerates it and fails if it is out of date. The verdicts are")
    out.append("in `docs/fidelity_audit.md` (Brief 91).")
    out.append("")
    out.append("For each numbered item of the paper (v47), the printed statement is quoted, then the")
    out.append("Lean statement of each declaration the map names, verbatim as Lean prints it (types of")
    out.append("theorems; type and body of definitions; no proof terms). The last section prints every")
    out.append("project definition those statements use, transitively through project definitions.")
    out.append("")
    for item, paras, names, roles in rows:
        out.append(f"## {item}")
        out.append("")
        if paras:
            out.append("Paper:")
            out.append("")
            for p in paper_statement(plines, item, paras):
                for l in p.split("\n"):
                    out.append("> " + l)
                out.append(">")
            if out[-1] == ">":
                out.pop()
        else:
            out.append("Not a numbered item: a declaration of the analytic chain that paper section 10")
            out.append("lists for Theorem 41, mapped for the comparison with the source (Brief 91, WS3).")
        out.append("")
        for n, r in zip(names, roles):
            out.append(f"Lean, {r}: `{n}`")
            out.append("")
            out.append("```lean")
            out.append(lean_block(decls[n]))
            out.append("```")
            out.append("")
    out.append("## Project definitions used by the statements")
    out.append("")
    for entry in defs:
        out.append(f"### `{entry[0]}`")
        out.append("")
        out.append("```lean")
        out.append(lean_block(entry))
        out.append("```")
        out.append("")
    return "\n".join(out).rstrip("\n") + "\n"


def main():
    check = "--check" in sys.argv[1:]
    rows = read_map()
    plines = paper_lines()
    for item, paras, _, _ in rows:
        if paras:
            paper_statement(plines, item, paras)
    mapped = []
    for _, _, names, _ in rows:
        for n in names:
            if n not in mapped:
                mapped.append(n)
    s10 = section10_names(plines)
    out = run_lean(mapped, s10)
    decls, defs, missing, s10missing = parse(out)
    bad = False
    for n in missing:
        print(f"gen_fidelity: the map names a declaration that does not exist: {n}", file=sys.stderr)
        bad = True
    for n in s10missing:
        print(f"gen_fidelity: paper section 10 names a declaration that does not exist: {n}",
              file=sys.stderr)
        bad = True
    for n in mapped:
        if n not in decls and n not in missing:
            print(f"gen_fidelity: no output for {n}", file=sys.stderr)
            bad = True
    if bad:
        sys.exit(1)
    text = render(rows, plines, decls, defs)
    if check:
        try:
            with open(OUT, encoding="utf-8") as fh:
                current = fh.read().replace("\r\n", "\n")
        except FileNotFoundError:
            current = ""
        if current != text:
            print("gen_fidelity: docs/FIDELITY_STATEMENTS.md is out of date; "
                  "run python3 tools/gen_fidelity.py", file=sys.stderr)
            sys.exit(1)
        print(f"gen_fidelity: {len(rows)} items, {len(mapped)} mapped declarations, "
              f"{len(defs)} project definitions, {len(s10)} section-10 names; up to date")
        return
    with open(OUT, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    print(f"gen_fidelity: wrote {os.path.relpath(OUT, ROOT)}: {len(rows)} items, "
          f"{len(mapped)} mapped declarations, {len(defs)} project definitions")


if __name__ == "__main__":
    main()
