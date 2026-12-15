"""Fetch the pinned Judson AATA files used by this repository.

The vendored files are already present under `sources/aata/`; this script is
for reproducible refresh/verification. It downloads the pinned upstream commit
and copies only the group-theory chapter XML files, README, and license.
"""

from __future__ import annotations

import argparse
import io
import shutil
import tarfile
import tempfile
import urllib.request
from pathlib import Path

COMMIT = "538daeb8a44877bf18219d9f96b88ca1bb549582"
URL = f"https://github.com/twjudson/aata/archive/{COMMIT}.tar.gz"
CHAPTERS = [
    "groups",
    "cyclic",
    "permute",
    "cosets",
    "isomorph",
    "normal",
    "homomorph",
    "matrix",
    "struct",
    "actions",
    "sylow",
]


def fetch(destination: Path) -> None:
    with urllib.request.urlopen(URL) as response:
        payload = response.read()
    with tarfile.open(fileobj=io.BytesIO(payload), mode="r:gz") as archive:
        root_name = archive.getnames()[0].split("/", 1)[0]
        target_src = destination / "src"
        target_src.mkdir(parents=True, exist_ok=True)
        for name in ["COPYING", "README.md"]:
            member = archive.extractfile(f"{root_name}/{name}")
            if member is None:
                raise RuntimeError(f"missing {name} in upstream archive")
            (destination / name).write_bytes(member.read())
        for chapter in CHAPTERS:
            member = archive.extractfile(f"{root_name}/src/{chapter}.xml")
            if member is None:
                raise RuntimeError(f"missing chapter {chapter}.xml in upstream archive")
            (target_src / f"{chapter}.xml").write_bytes(member.read())


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--dest", type=Path, default=Path("sources/aata"))
    parser.add_argument("--check", action="store_true", help="download to a temporary directory and compare with the vendored files")
    args = parser.parse_args()
    if args.check:
        with tempfile.TemporaryDirectory() as tmp:
            fresh = Path(tmp) / "aata"
            fetch(fresh)
            mismatches: list[str] = []
            for relative in ["COPYING", "README.md"] + [f"src/{c}.xml" for c in CHAPTERS]:
                if (args.dest / relative).read_bytes() != (fresh / relative).read_bytes():
                    mismatches.append(relative)
            if mismatches:
                raise SystemExit("vendored files differ: " + ", ".join(mismatches))
            print("vendored Judson files match pinned upstream commit")
    else:
        fetch(args.dest)
        print(f"fetched pinned Judson files into {args.dest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
