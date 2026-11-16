#!/usr/bin/env python3
"""Build the affected proof modules and check their original interfaces and axioms.

Run from a checkout with the committed lean-toolchain and lake-manifest.json.
This checks the full HouLuo target, the changed Euler scalar route and its direct
consumers, the legacy compatibility import, and the NS algebraic adapter. It does
not build the complete Euler or NavierStokes developments or run Comparator.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import time


TARGETS = [
    "HouLuo",
    "Euler.Amplification.Stability",
    "Euler.Amplification.Stability.Propagator",
    "Euler.Amplification.Frame.RaySystem",
    "Euler.Amplification.Stability.Neighbor.Stability",
    "Euler.Amplification.Stability.Perturbation",
    "NavierStokes.Analysis.Moments.ExactStressCorrection",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable for the pinned toolchain")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    logs = root / ".lake" / "proof-reduction-checks"
    logs.mkdir(parents=True, exist_ok=True)
    commands = [
        ("build", [args.lake, "build", *TARGETS]),
        ("interfaces-and-axioms", [
            args.lake, "env", "lean", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false", "-DwarningAsError=true",
            "-Dweak.linter.mathlibStandardSet=true", "proof-tests/ReductionChecks.lean",
        ]),
    ]
    results = []
    for name, command in commands:
        print(f"Checking {name}...", flush=True)
        started = time.monotonic()
        path = logs / f"{name}.log"
        with path.open("w") as stream:
            result = subprocess.run(command, cwd=root, stdout=stream, stderr=subprocess.STDOUT)
        results.append({"check": name, "exit_code": result.returncode,
                        "seconds": round(time.monotonic() - started, 2),
                        "log": str(path.relative_to(root))})
        if result.returncode:
            print(path.read_text())
            (logs / "result.json").write_text(json.dumps(results, indent=2) + "\n")
            return result.returncode
    output = (logs / "interfaces-and-axioms.log").read_text()
    printed = re.findall(r"depends on axioms:\s*\[([^]]*)\]", output)
    expected = (root / "proof-tests/ReductionChecks.lean").read_text().count("#print axioms ")
    if len(printed) != expected:
        raise RuntimeError(f"Expected {expected} axiom reports, found {len(printed)}; inspect the log")
    for entry in printed:
        actual = {name.strip() for name in entry.split(",") if name.strip()}
        if not actual <= ALLOWED_AXIOMS:
            raise RuntimeError(f"Unexpected axioms: {sorted(actual - ALLOWED_AXIOMS)}")
    summary = {"status": "passed", "checks": results,
               "axiom_reports": len(printed), "allowed_axioms": sorted(ALLOWED_AXIOMS),
               "full_hou_luo_target": True, "full_euler_target": False,
               "full_navier_stokes_target": False, "comparator_run": False}
    (logs / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
