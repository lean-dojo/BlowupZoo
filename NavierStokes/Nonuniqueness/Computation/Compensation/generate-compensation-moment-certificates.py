#!/usr/bin/env python3
"""Propose exact radial moments of orders zero through five.

The generated proofs use the previously certified absolute coefficient row sums.
They replay only 300 weighted rational row sums per moment, never the original
45,000 coefficients per entry. Every proposed moment is checked with `cega [fast]`.
"""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import runpy

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
HERE = Path(__file__).resolve().parent
NAMES = ["A11", "A12", "A13", "A22", "A23", "A33"]
DECODE = runpy.run_path(str(HERE / "extract-word-inputs.py"))["decode_word"]


def generate(source, output):
    provenance = json.loads((source / "provenance.json").read_text())
    moments = []
    for slot, name in enumerate(NAMES):
        raw = (source / (name + ".hex")).read_bytes()
        if hashlib.sha256(raw).hexdigest() != provenance["arrays"][name]["hexSHA256"]:
            raise ValueError(f"{name} disagrees with tracked input provenance")
        encoded = raw.decode().strip()
        if len(encoded) != 300 * 150 * 16:
            raise ValueError(f"{name} must contain all 45,000 words")
        values = [abs(DECODE(int(encoded[i:i + 16], 16)))
            for i in range(0, len(encoded), 16)]
        rows = [sum(values[150 * m:150 * (m + 1)], Fraction(0)) for m in range(300)]
        offset = 1 if slot in (0, 1, 3) else 2
        moments.append([sum((rows[m] * (2 * m + offset) ** k for m in range(300)),
            Fraction(0)) for k in range(6)])
    text = '''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationBounds
meta import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationBounds

/-!
# Exact radial frequency moments through order five

Every proposed rational is checked against the existing certified absolute row
sums with `cega [fast]`. The checks replay only 300 rational terms per moment.
The proof chain retains all 270,000 original coefficients through the already
proved row-sum equalities. These absolute moments supply interpolation remainders;
they do not certify the smaller cancellation-sensitive published bounds of
derivative orders zero to three.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

'''
    for name, entry in zip(NAMES, moments):
        values = ",\n    ".join(f"{q.numerator} / {q.denominator}" for q in entry)
        text += (f"/-- Exact radial moments of orders zero through five for {name}. -/\n"
            f"def publishedCompensationRadialMoments{name} : Fin 6 → ℚ :=\n"
            f"  ![{values}]\n\n")
    text += '''/-- Exact radial frequency moments, indexed by derivative order and source entry. -/
def publishedCompensationRadialMoment (order slot : Fin 6) : ℚ :=
  ![publishedCompensationRadialMomentsA11, publishedCompensationRadialMomentsA12,
    publishedCompensationRadialMomentsA13, publishedCompensationRadialMomentsA22,
    publishedCompensationRadialMomentsA23, publishedCompensationRadialMomentsA33] slot order

'''
    for order in range(6):
        text += f'''private theorem radial_moments_{order} : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ {order}) =
        publishedCompensationRadialMoment {order} slot := by
  cega [fast, batch := 1]

'''
    text += '''/-- All 36 moments equal the weighted sums of the actual certified source rows. -/
theorem publishedCompensation_radial_moment_eq (order slot : Fin 6) :
    (∑ m : Fin 300, publishedCompensationRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ order.val) =
        publishedCompensationRadialMoment order slot := by
  fin_cases order
'''
    text += "".join(f"  · exact radial_moments_{order} slot\n" for order in range(6))
    text += "\nend NavierStokes.SpectralProfile\n"
    for line in text.splitlines():
        if len(line) > 100:
            raise ValueError(f"Generated Lean exceeds 100 columns: {line}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text)
    print(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path,
        default=ROOT / "NavierStokes/Nonuniqueness/Profile/Data/Compensation")
    parser.add_argument("--output", type=Path,
        default=ROOT / "NavierStokes/Nonuniqueness/Profile/Certificates/CompensationRadialMoments.lean")
    args = parser.parse_args()
    generate(args.source, args.output)


if __name__ == "__main__":
    main()
