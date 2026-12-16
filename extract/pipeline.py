"""Discipline pipeline orchestrator.

Runs the alignment→evidence→concepts→scoring chain for one discipline config.
Re-running group theory through this pipeline must reproduce v3.1 outputs
byte for byte (tested in test_brief4.py).

Usage:
  python -m extract.pipeline --discipline config/disciplines/group_theory.yaml
  python -m extract.pipeline --discipline config/disciplines/group_theory.yaml --stages assemble,concepts
"""

from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]

STAGES = ["assemble", "evidence", "concepts", "score_all", "score_conf85", "score_leanfull"]


def run(stage: str, cfg_path: str, cfg: dict) -> None:
    py = sys.executable
    acfg = cfg["alignment"]
    out_align = str(ROOT / acfg["out_dir"] / "alignment.jsonl")
    if stage == "assemble":
        cmd = [py, "-m", "extract.alignment.assemble_v31", "--discipline", cfg_path]
    elif stage == "evidence":
        cmd = [py, "-m", "extract.alignment.gen_evidence_v31", "--discipline", cfg_path]
    elif stage == "concepts":
        ccfg = cfg["concepts"]
        cmd = [py, "-m", "extract.concepts.build_concepts",
               "--alignment", out_align, "--out", str(ROOT / ccfg["out"])]
        if ccfg.get("judson_concepts"):
            cmd += ["--judson-concepts", str(ROOT / ccfg["judson_concepts"])]
        if ccfg.get("seeds"):
            cmd += ["--seeds", str(ROOT / ccfg["seeds"])]
        if ccfg.get("mathlib_nodes"):
            cmd += ["--mathlib-nodes", str(ROOT / ccfg["mathlib_nodes"])]
    elif stage.startswith("score"):
        concepts = str(ROOT / cfg["concepts"]["out"])
        cls = str(ROOT / cfg["scores"]["classifications"])
        scoring_align = str(ROOT / scfg_align) if (scfg_align := cfg["scores"].get("alignment")) else out_align
        base = [py, "-m", "extract.scoring.score", "--concepts", concepts,
                "--alignment", scoring_align, "--classifications", cls]
        scfg = cfg["scores"]
        if scfg.get("judson_edges_v1"):
            base += ["--judson-edges-v1", str(ROOT / scfg["judson_edges_v1"])]
        if scfg.get("judson_edges_v2"):
            base += ["--judson-edges-v2", str(ROOT / scfg["judson_edges_v2"])]
        if scfg.get("mathlib_edges"):
            base += ["--mathlib-edges", str(ROOT / scfg["mathlib_edges"])]
        if scfg.get("judson_nodes"):
            base += ["--judson-nodes", str(ROOT / scfg["judson_nodes"])]
        if stage == "score_all":
            cmd = base + ["--out", str(ROOT / cfg["scores"]["out_dir"] / "all")]
        elif stage == "score_conf85":
            cmd = base + ["--out", str(ROOT / cfg["scores"]["out_dir"] / "conf85"), "--min-confidence", "0.85"]
        elif stage == "score_leanfull":
            cmd = base + ["--out", str(ROOT / cfg["scores"]["out_dir"] / "leanfull"), "--require-lean-full"]
        else:
            raise ValueError(stage)
    else:
        raise ValueError(f"unknown stage {stage}")
    print(f"[pipeline] {stage}: {' '.join(cmd[1:3])} ...")
    result = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if result.returncode != 0:
        print(result.stdout[-2000:])
        print(result.stderr[-2000:])
        raise SystemExit(f"stage {stage} failed")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--discipline", required=True)
    parser.add_argument("--stages", default=None, help="comma-separated subset of stages")
    args = parser.parse_args()
    cfg = yaml.safe_load(open(args.discipline, encoding="utf-8"))
    stages = args.stages.split(",") if args.stages else STAGES
    for stage in stages:
        run(stage.strip(), args.discipline, cfg)
    print("[pipeline] complete")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
