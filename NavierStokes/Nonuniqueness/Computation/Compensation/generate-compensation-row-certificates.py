#!/usr/bin/env python3
"""Generate proofs of exact coefficient row sums and fourth moments.

Each generated rational is only a proposed value until Lean checks its equality
against the full decoded source row with `cega [fast]`. Every entry gets ten
modules of thirty rows and one aggregate module. In the default certificate
profile the checks are evaluated natively; the kernel profile checks each row
in the kernel. No floating-point arithmetic occurs in the resulting proofs.
"""

import argparse
from fractions import Fraction
from pathlib import Path
import runpy


ENTRIES = ("A11", "A12", "A13", "A22", "A23", "A33")
ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
HERE = Path(__file__).resolve().parent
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


def write(path, text):
    # Import lines carry full certificate module names and may exceed 100 columns.
    if any(len(line) > 100 and not line.startswith(("public import ", "meta import "))
           for line in text.splitlines()):
        raise ValueError(f"Generated Lean line exceeds 100 columns: {path.name}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def block_module(entry, slot, block, rows):
    first = 30 * block
    values = ",\n    ".join(f"{q.numerator} / {q.denominator}"
                            for q in rows[first:first + 30])
    index = f"⟨{first} + i.val, by have := i.isLt; omega⟩"
    return HEADER + f"""public import {PROFILE}.PublishedCompensationData
meta import {PROFILE}.PublishedCompensationData

/-!
# Exact compensation coefficient row sums: {entry}, rows {first} to {first + 29}

Each generated exact dyadic row sum is checked against all 150 decoded source
coefficients of its row with `cega [fast]`. No floating-point computation occurs
in the proofs.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact row-sum block {block} for the {entry} coefficient array. -/
def publishedCompensationRowBlock{entry}_{block} : Fin 30 → ℚ :=
  ![{values}]

/-- Every row sum of block {block} agrees exactly with its full decoded {entry} source row. -/
theorem publishedCompensation_row_sum_{entry}Block{block} (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient {slot} {index} l|) =
        publishedCompensationRowBlock{entry}_{block} i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient {slot} {index} l|) =
        publishedCompensationRowBlock{entry}_{block} i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
"""


def aggregate_module(entry, slot, offset, upper):
    blocks = [f"publishedCompensationRowBlock{entry}_{b}" for b in range(10)]
    text = HEADER + f"public import {PROFILE}.PublishedCompensation\n"
    text += "".join(f"public import {CERTIFICATES}.CompensationRows{entry}Block{b}\n"
                    for b in range(10))
    text += "".join(f"meta import {CERTIFICATES}.CompensationRows{entry}Block{b}\n"
                    for b in range(10))
    text += "meta import CAS.Numerics.BinaryGridShards\n"
    text += f"""
/-!
# Exact compensation coefficient row sums: {entry}

Ten blocks of thirty rows check every generated exact dyadic row sum against the
full decoded source row. The fourth frequency moment is bounded using these row
sums. No floating-point computation occurs in the proofs.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact absolute coefficient row sums for the {entry} entry. -/
def publishedCompensationRowSum{entry} (m : Fin 300) : ℚ :=
  ![{blocks[0]}, {blocks[1]},
    {blocks[2]}, {blocks[3]},
    {blocks[4]}, {blocks[5]},
    {blocks[6]}, {blocks[7]},
    {blocks[8]}, {blocks[9]}]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
"""
    text += "".join(f"  {name}\n" for name in blocks)
    text += f"""
/-- Every {entry} row sum agrees exactly with the full decoded source row. -/
theorem publishedCompensation_row_sum_{entry} (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient {slot} m l|) =
      publishedCompensationRowSum{entry} m := by
  fin_cases_blocks m 30 publishedCompensation_row_sum_{entry}Block

/-- An integer upper bound for the exact fourth radial frequency moment of {entry}. -/
theorem publishedCompensation_fourth_moment_{entry} :
    (∑ m : Fin 300, publishedCompensationRowSum{entry} m * ((2 * m.val + {offset} : ℕ) : ℚ) ^ 4) ≤
      {upper} := by
  cega [fast]

end NavierStokes.SpectralProfile
"""
    return text


def generate(slot: int, source: Path, output: Path) -> None:
    entry = ENTRIES[slot]
    encoded = (source / f"{entry}.hex").read_text()
    if len(encoded) != 300 * 150 * 16:
        raise ValueError(f"Unexpected input length for {entry}")
    words = [int(encoded[i:i + 16], 16) for i in range(0, len(encoded), 16)]
    rows = [sum((abs(DECODE(w)) for w in words[150 * m:150 * (m + 1)]), Fraction(0))
            for m in range(300)]
    offset = 1 if slot in (0, 1, 3) else 2
    moment = sum((row * (2 * m + offset) ** 4 for m, row in enumerate(rows)), Fraction(0))
    upper = -(-moment.numerator // moment.denominator)
    for block in range(10):
        write(output / f"CompensationRows{entry}Block{block}.lean",
              block_module(entry, slot, block, rows))
    write(output / f"CompensationRows{entry}.lean",
          aggregate_module(entry, slot, offset, upper))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path,
                        default=ROOT / "NavierStokes/Nonuniqueness/Profile/Data/Compensation")
    parser.add_argument("--output", type=Path,
                        default=ROOT / "NavierStokes/Nonuniqueness/Profile/Certificates")
    parser.add_argument("--entries", nargs="+", choices=ENTRIES, default=list(ENTRIES))
    args = parser.parse_args()
    for entry in args.entries:
        generate(ENTRIES.index(entry), args.source, args.output)


if __name__ == "__main__":
    main()
