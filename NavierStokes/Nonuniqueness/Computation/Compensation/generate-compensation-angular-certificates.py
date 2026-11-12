#!/usr/bin/env python3
"""Propose exact angular second moments for radial derivative orders zero to three.

All six source arrays are authenticated and decoded to exact dyadic rationals.
The generated Lean modules check every angular-weighted row against its decoded
source coefficients with `cega [fast]`, in ten modules of thirty rows per entry,
then aggregate the 300 certified rows for each mixed moment.
"""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import runpy

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
HERE = Path(__file__).resolve().parent
NAMES = ("A11", "A12", "A13", "A22", "A23", "A33")
DECODE = runpy.run_path(str(HERE / "extract-word-inputs.py"))["decode_word"]
PROFILE = "NavierStokes.Nonuniqueness.Profile"
CERTIFICATES = PROFILE + ".Certificates"
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
SECTION = """@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

"""


def write(output, name, text):
    # Import lines carry full certificate module names and may exceed 100 columns.
    if any(len(line) > 100 and not line.startswith(("public import ", "meta import "))
           for line in text.splitlines()):
        raise ValueError(f"Generated Lean exceeds 100 columns: {name}")
    output.mkdir(parents=True, exist_ok=True)
    (output / name).write_text(text)


def block_module(name, slot, block, rows):
    first = 30 * block
    vector = ",\n    ".join(f"{q.numerator} / {q.denominator}" for q in rows[first:first + 30])
    index = f"⟨{first} + i.val, by have := i.isLt; omega⟩"
    return HEADER + f"""public import {PROFILE}.PublishedCompensationData
meta import {PROFILE}.PublishedCompensationData

/-!
# Angular second-moment rows: {name}, rows {first} to {first + 29}

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

""" + SECTION + f"""/-- Exact angular second-moment row block {block} for {name}. -/
def publishedCompensationAngularRowBlock{name}_{block} : Fin 30 → ℚ :=
  ![{vector}]

/-- Each weighted row of block {block} uses every exact {name} source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_{name}Block{block} (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient {slot} {index} l| *
        (compensationAngularFrequencyNat {slot} l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlock{name}_{block} i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient {slot} {index} l| *
        (compensationAngularFrequencyNat {slot} l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlock{name}_{block} i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
"""


def aggregate_module(name, slot):
    blocks = [f"publishedCompensationAngularRowBlock{name}_{b}" for b in range(10)]
    text = HEADER + f"public import {CERTIFICATES}.CompensationAngularRows\n"
    text += "".join(f"public import {CERTIFICATES}.CompensationAngularRows{name}Block{b}\n"
                    for b in range(10))
    text += "".join(f"meta import {CERTIFICATES}.CompensationAngularRows{name}Block{b}\n"
                    for b in range(10))
    text += "meta import CAS.Numerics.BinaryGridShards\n"
    text += f"""
/-!
# Angular second-moment rows: {name}

All 45,000 exact source coefficients enter these 300 checked weighted row sums,
in ten blocks of thirty rows. The angular frequency is squared before taking the
row sum; the radial frequency remains available for mixed derivative budgets.
-/

""" + SECTION + f"""/-- Exact angular second-frequency moments of the source rows for {name}. -/
def publishedCompensationAngularRowSum{name} (m : Fin 300) : ℚ :=
  ![{blocks[0]}, {blocks[1]},
    {blocks[2]}, {blocks[3]},
    {blocks[4]}, {blocks[5]},
    {blocks[6]}, {blocks[7]},
    {blocks[8]}, {blocks[9]}]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
"""
    text += "".join(f"  {block}\n" for block in blocks)
    text += f"""
/-- Each {name} weighted row uses every exact source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_{name} (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient {slot} m l| *
      (compensationAngularFrequencyNat {slot} l : ℚ) ^ 2) =
        publishedCompensationAngularRowSum{name} m := by
  fin_cases_blocks m 30 publishedCompensation_angular_row_sum_{name}Block

end NavierStokes.SpectralProfile
"""
    return text


def moments_module(all_moments):
    text = HEADER
    for name in NAMES:
        text += f"public import {CERTIFICATES}.CompensationAngularRows{name}\n"
    text += f"public import {CERTIFICATES}.CompensationRadialMoments\n"
    for name in NAMES:
        text += f"meta import {CERTIFICATES}.CompensationAngularRows{name}\n"
    text += """
/-!
# Exact mixed angular second moments for radial orders zero through three

The 24 exact rational budgets sum the certified angular second-moment rows
with each radial frequency power, checked with `cega [fast]`. Every original
coefficient is retained. These moments control interpolation errors, rather
than the tight published derivative bounds that depend on cancellation between
signed modes.
-/

""" + SECTION
    text += """/-- Exact angular second-frequency moment for each source coefficient row. -/
def publishedCompensationAngularRowSum (slot : Fin 6) (m : Fin 300) : ℚ :=
  ![publishedCompensationAngularRowSumA11 m, publishedCompensationAngularRowSumA12 m,
    publishedCompensationAngularRowSumA13 m, publishedCompensationAngularRowSumA22 m,
    publishedCompensationAngularRowSumA23 m, publishedCompensationAngularRowSumA33 m] slot

/-- The row moments contain all 150 angular coefficients with their actual frequencies. -/
theorem publishedCompensation_angular_row_sum (slot : Fin 6) (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient slot m l| *
      (compensationAngularFrequencyNat slot l : ℚ) ^ 2) =
        publishedCompensationAngularRowSum slot m := by
  fin_cases slot
"""
    text += "".join(f"  · exact publishedCompensation_angular_row_sum_{name} m\n"
                    for name in NAMES)
    text += "\n"
    for name, qs in zip(NAMES, all_moments):
        vector = ",\n    ".join(f"{q.numerator} / {q.denominator}" for q in qs)
        text += (f"/-- Mixed angular second moments at radial orders zero to three for {name}. -/\n"
                 f"def publishedCompensationAngularMoments{name} : Fin 4 → ℚ :=\n"
                 f"  ![{vector}]\n\n")
    text += """/-- Exact angular second moments, indexed by radial derivative order and source entry. -/
def publishedCompensationAngularMoment (order : Fin 4) (slot : Fin 6) : ℚ :=
  ![publishedCompensationAngularMomentsA11, publishedCompensationAngularMomentsA12,
    publishedCompensationAngularMomentsA13, publishedCompensationAngularMomentsA22,
    publishedCompensationAngularMomentsA23, publishedCompensationAngularMomentsA33] slot order

"""
    for order in range(4):
        text += f"""private theorem angular_moments_{order} : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationAngularRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ {order}) =
        publishedCompensationAngularMoment {order} slot := by
  cega [fast, batch := 1]

"""
    text += """/-- All 24 mixed moments equal the weighted sums of the exact angular row moments. -/
theorem publishedCompensation_angular_moment_eq (order : Fin 4) (slot : Fin 6) :
    (∑ m : Fin 300, publishedCompensationAngularRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ order.val) =
        publishedCompensationAngularMoment order slot := by
  fin_cases order
"""
    text += "".join(f"  · exact angular_moments_{order} slot\n" for order in range(4))
    text += "\nend NavierStokes.SpectralProfile\n"
    return text


def generate(source, output):
    provenance = json.loads((source / "provenance.json").read_text())
    all_moments = []
    for slot, name in enumerate(NAMES):
        raw = (source / (name + ".hex")).read_bytes()
        if hashlib.sha256(raw).hexdigest() != provenance["arrays"][name]["hexSHA256"]:
            raise ValueError(f"{name} disagrees with tracked input provenance")
        encoded = raw.decode().strip()
        if len(encoded) != 300 * 150 * 16:
            raise ValueError(f"{name} must contain all 45,000 words")
        values = [abs(DECODE(int(encoded[i:i + 16], 16)))
                  for i in range(0, len(encoded), 16)]
        angular_offset = (0, 2, 1, 0, 2, 0)[slot]
        rows = [sum((values[150 * m + l] * (2 * l + angular_offset) ** 2
                     for l in range(150)), Fraction(0)) for m in range(300)]
        radial_offset = 1 if slot in (0, 1, 3) else 2
        all_moments.append([sum((rows[m] * (2 * m + radial_offset) ** k
                                for m in range(300)), Fraction(0)) for k in range(4)])
        for block in range(10):
            write(output, f"CompensationAngularRows{name}Block{block}.lean",
                  block_module(name, slot, block, rows))
        write(output, f"CompensationAngularRows{name}.lean", aggregate_module(name, slot))
    write(output, "CompensationAngularMoments.lean", moments_module(all_moments))
    for slot, name in enumerate(NAMES):
        print(name, [float(q) for q in all_moments[slot]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path,
                        default=ROOT / "NavierStokes/Nonuniqueness/Profile/Data/Compensation")
    parser.add_argument("--output", type=Path,
                        default=ROOT / "NavierStokes/Nonuniqueness/Profile/Certificates")
    args = parser.parse_args()
    generate(args.source, args.output)


if __name__ == "__main__":
    main()
