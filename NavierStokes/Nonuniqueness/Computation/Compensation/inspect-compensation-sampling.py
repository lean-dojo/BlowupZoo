#!/usr/bin/env python3
"""Explore compensation cell budgets; every result is an unverified proposal.

This script reads the exact tracked binary64 words but evaluates trigonometric
functions and matrix products with NumPy floating point. It creates no Lean
certificate and cannot establish any continuum bound. Its purpose is to choose
cell sizes and identify where exact signed evaluation needs to retain cancellation.
"""

import argparse
import hashlib
import json
import math
from pathlib import Path
import struct

import numpy as np

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())


def read_words(path):
    text = path.read_text().strip()
    return np.array([
        struct.unpack(">d", bytes.fromhex(text[i:i + 16]))[0]
        for i in range(0, len(text), 16)
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--radial-panels", type=int, default=1024)
    parser.add_argument("--angular-panels", type=int, default=512)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not (1 <= args.radial_panels <= 2048 and 1 <= args.angular_panels <= 1024):
        parser.error("Panels must lie in 1..2048 radially and 1..1024 angularly")
    data = ROOT / "NavierStokes/Nonuniqueness/Profile/Data/Compensation"
    names = ["A11", "A12", "A13", "A22", "A23", "A33"]
    rho = np.linspace(0, 1, args.radial_panels + 1)
    theta = np.linspace(0, math.pi / 2, args.angular_panels + 1)
    bounds = read_words(data / "bounds_hi.hex").reshape(13, 6)
    report = {
        "proofStatus": "unverified floating-point proposals; no continuum certificate",
        "numpyVersion": np.__version__,
        "sourceHashes": {
            name: hashlib.sha256((data / (name + ".hex")).read_bytes()).hexdigest()
            for name in names + ["bounds_hi"]
        },
        "radialPanels": args.radial_panels,
        "angularPanels": args.angular_panels,
        "radialVariable": "unit radius rho; spectral argument pi*rho/2",
        "angularInterval": "[0,pi/2]; exact reflection transfers certified bounds to [0,pi]",
        "entries": {},
    }
    for slot, name in enumerate(names):
        coefficients = read_words(data / (name + ".hex")).reshape(300, 150)
        fr = 2 * np.arange(300) + (1 if slot in [0, 1, 3] else 2)
        fa = 2 * np.arange(150) + (2 if slot in [1, 4] else 1 if slot == 2 else 0)
        angular = (np.sin if slot in [1, 2, 4] else np.cos)(fa[:, None] * theta)
        orders = []
        for k in range(4):
            radial = (np.cos if slot in [0, 1, 3] else np.sin)(
                rho[:, None] * fr[None, :] * math.pi / 2 + k * math.pi / 2)
            weighted = ((fr * math.pi / 2) ** k)[:, None] * coefficients
            values = radial @ weighted @ angular
            index = np.unravel_index(np.abs(values).argmax(), values.shape)
            maximum = float(np.abs(values[index]))
            upper = float(bounds[k, slot])
            radial_budget = float((np.abs(coefficients) *
                ((fr * math.pi / 2) ** (k + 2))[:, None]).sum())
            angular_budget = float((np.abs(weighted) * (fa ** 2)[None, :]).sum())
            cell_error = (radial_budget / args.radial_panels ** 2 +
                angular_budget * (math.pi / (2 * args.angular_panels)) ** 2) / 8
            orders.append({
                "order": k,
                "sampleMaximumProposal": maximum,
                "publishedUpperProposal": upper,
                "slackProposal": upper - maximum,
                "argmaxProposal": [float(rho[index[0]]), float(theta[index[1]])],
                "radialSecondMomentProposal": radial_budget,
                "angularSecondMomentProposal": angular_budget,
                "bilinearCellErrorProposal": cell_error,
                "samplePlusErrorProposal": maximum + cell_error,
                "budgetClosesProposal": maximum + cell_error <= upper,
            })
        report["entries"][name] = orders
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(args.output)
    for name, orders in report["entries"].items():
        print(name, [(row["order"], round(row["slackProposal"], 6),
            round(row["bilinearCellErrorProposal"], 6), row["budgetClosesProposal"])
            for row in orders])


if __name__ == "__main__":
    main()
