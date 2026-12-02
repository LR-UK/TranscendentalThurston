#!/usr/bin/env python3
"""Compare the public declarations and replay the solution with independent kernels."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]


def main() -> None:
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

    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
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
