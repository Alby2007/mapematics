#!/usr/bin/env python3
"""Compare a frozen PsiQ2 fingerprint with a freshly generated one."""

import sys


def parse_raw(path):
    text = open(path, encoding="utf-8").read().replace("\r\n", "\n")
    raw = {}
    name = None
    buf = []
    for lineno, line in enumerate(text.split("\n"), 1):
        if line.startswith("@@DECL "):
            if name is not None:
                raise SystemExit(f"{path}:{lineno}: nested declaration record")
            name = line[len("@@DECL "):]
            if not name:
                raise SystemExit(f"{path}:{lineno}: empty declaration name")
            buf = []
        elif line == "@@END":
            if name is None:
                raise SystemExit(f"{path}:{lineno}: end marker outside declaration record")
            if name in raw:
                raise SystemExit(f"{path}:{lineno}: duplicate declaration {name}")
            raw[name] = buf
            name = None
            buf = []
        elif name is not None:
            buf.append(line)
    if name is not None:
        raise SystemExit(f"{path}: unterminated declaration record {name}")
    return raw


def parse_record(path, name, lines):
    typ = []
    value = None
    fields = None
    i = 0
    while i < len(lines):
        line = lines[i]
        if line == "@@VALUE":
            if value is not None:
                raise SystemExit(f"{path}: duplicate value section in {name}")
            i += 1
            buf = []
            while i < len(lines) and lines[i] != "@@ENDVALUE":
                buf.append(lines[i])
                i += 1
            if i == len(lines):
                raise SystemExit(f"{path}: unterminated value section in {name}")
            value = "\n".join(buf)
        elif line == "@@FIELDS":
            if fields is not None:
                raise SystemExit(f"{path}: duplicate fields section in {name}")
            fields = {}
            i += 1
            while i < len(lines) and lines[i] != "@@ENDFIELDS":
                if not lines[i].startswith("@@FIELD "):
                    raise SystemExit(f"{path}: malformed fields section in {name}")
                field = lines[i][len("@@FIELD "):]
                i += 1
                buf = []
                while i < len(lines) and lines[i] != "@@ENDFIELD":
                    buf.append(lines[i])
                    i += 1
                if i == len(lines):
                    raise SystemExit(f"{path}: unterminated field {field} in {name}")
                if field in fields:
                    raise SystemExit(f"{path}: duplicate field {field} in {name}")
                fields[field] = "\n".join(buf)
                i += 1
            if i == len(lines):
                raise SystemExit(f"{path}: unterminated fields section in {name}")
        else:
            typ.append(line)
        i += 1
    return {"type": "\n".join(typ), "value": value, "fields": fields}


def parse(path):
    return {name: parse_record(path, name, lines) for name, lines in parse_raw(path).items()}


def main():
    if len(sys.argv) not in (3, 4) or (len(sys.argv) == 4 and sys.argv[3] != "--extended"):
        raise SystemExit("usage: fingerprint_check.py BASELINE CURRENT [--extended]")
    extended = len(sys.argv) == 4
    baseline = parse(sys.argv[1])
    current = parse(sys.argv[2])
    failures = []
    for name, expected in baseline.items():
        if name not in current:
            failures.append(f"missing declaration: {name}")
            continue
        got = current[name]
        if got["type"] != expected["type"]:
            failures.append(f"changed type: {name}")
        if extended:
            if (got["value"] is not None) != (expected["value"] is not None):
                failures.append(f"changed definition/value presence: {name}")
            elif got["value"] is not None and got["value"] != expected["value"]:
                failures.append(f"changed definition value: {name}")
            if (got["fields"] is not None) != (expected["fields"] is not None):
                failures.append(f"changed structure/field presence: {name}")
            elif got["fields"] is not None and got["fields"] != expected["fields"]:
                failures.append(f"changed structure fields: {name}")
    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        print("PsiQ2 statement fingerprint mismatch", file=sys.stderr)
        sys.exit(1)
    mode = "extended entries" if extended else "frozen statements"
    print(f"fingerprint: {len(baseline)} {mode} unchanged; {len(current)} current entries")


if __name__ == "__main__":
    main()
