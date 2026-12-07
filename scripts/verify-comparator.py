#!/usr/bin/env python3
"""Compare the public declarations and replay the solution with independent kernels."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--list-theorems", action="store_true",
                           help="print the configured theorem names as a JSON array")
    selection.add_argument("--theorem", help="check one configured theorem")
    args = parser.parse_args()

    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    theorems = config["theorem_names"]
    if not theorems or len(set(theorems)) != len(theorems):
        parser.error("comparator.json must list at least one theorem and contain no duplicates")
    if args.list_theorems:
        print(json.dumps(theorems))
        return
    if args.theorem is not None:
        if args.theorem not in theorems:
            parser.error(f"theorem is not listed in comparator.json: {args.theorem}")
        config["theorem_names"] = [args.theorem]

    if sys.platform != "linux" or shutil.which("bwrap") is None:
        raise SystemExit("The Comparator replay requires Linux and Bubblewrap.")
    prefix = Path(subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, text=True
    ).strip())
    kernels = {
        "nanoda": prefix / "bin" / "nanoda_bin",
        "con-ron": prefix / "bin" / "con-ron",
    }
    for tool in (*kernels.values(), prefix / "bin" / "leanexport",
                 prefix / "bin" / "leanchecker"):
        if not tool.is_file():
            raise SystemExit(f"Missing tool in the pinned Lean installation: {tool.name}")

    if {"external_kernels", "enable_nanoda"} & config.keys():
        raise SystemExit("Leave kernel selection to the verification script.")
    config["external_kernels"] = {name: [str(tool)] for name, tool in kernels.items()}

    with TemporaryDirectory(prefix="thurston-comparator-") as temporary:
        verified_config = Path(temporary) / "comparator.json"
        verified_config.write_text(json.dumps(config), encoding="utf-8")
        subprocess.run(
            ["lake", "comparator", "--config", str(verified_config)],
            cwd=ROOT, check=True,
        )


if __name__ == "__main__":
    main()
