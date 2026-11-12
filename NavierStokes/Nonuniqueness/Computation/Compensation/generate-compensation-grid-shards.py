#!/usr/bin/env python3
"""Propose exact integer coefficients in bounded thirty-row certificate shards.

Each entry produces ten 4500-numerator JSON snapshots, ten Lean shard modules that read them
with `binary_grid_shard`, and one aggregate module. The `cega [fast]` proofs that the shards
generate replay every source word. Generation alone establishes no mathematical claim.
"""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
HERE = Path(__file__).resolve().parent
NAMES = ("A11", "A12", "A13", "A22", "A23", "A33")
DECODE = runpy.run_path(str(HERE / "extract-word-inputs.py"))["decode_word"]
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
SECTION = """@[expose] public section

namespace NavierStokes.SpectralProfile

open FloatLib.Numerics FloatLib.Numerics.Interval

"""


PREFIX = "NavierStokes.Nonuniqueness.Profile.Certificates."


def shard(name, slot, block):
    stem = f"{name}Block{block}"
    offset = 30 * block
    return HEADER + f"""public import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData
public import CAS.Numerics.BinaryGridEvaluation
public import CAS.Numerics.PackedSlots
meta import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData
meta import FloatLib.Numerics.Enclosure.Interval.BinaryGrid
meta import CAS.Numerics.BinaryGridShards

/-!
# Exact integer-grid coefficient shard: {stem}

Source rows {offset} through {offset + 29} of the {name} coefficient table, as 4500 exact integer
numerators on the common 128-bit grid read from `Data/Compensation/Grid/{name}_{block}.json`.
A `cega [fast]` replay checks every numerator against its decoded binary64 source coefficient.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

binary_grid_shard publishedCompensationGridNumerator{stem}
  (leaf := gridLeaf{stem}) (row := gridRow{stem})
  (source := publishedCompensationCoefficient {slot}) (offset := {offset})
  (check := publishedCompensation_grid_coefficient_{stem})
  (include_str "../Data/Compensation/Grid/{name}_{block}.json")

end NavierStokes.SpectralProfile
"""


def aggregate(name, slot):
    text = HEADER + "public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation\n"
    for b in range(10):
        text += f"public import {PREFIX}CompensationGrid{name}Block{b}\n"
    text += "meta import CAS.Numerics.BinaryGridShards\n"
    text += """
/-!
# Exact integer-grid compensation coefficients: """ + name + """

Ten independently checked thirty-row shards cover the complete source array.
The aggregate retains the original 300-by-150 indexing and supplies exact
point intervals for signed, cancellation-preserving spectral evaluation.
-/

""" + SECTION
    text += f'''/-- The exact source numerator reconstructed from ten thirty-row shards. -/
def publishedCompensationGridNumerator{name} (m : Fin 300) (l : Fin 150) : Int :=
  !['''
    text += ",\n    ".join(f"publishedCompensationGridNumerator{name}Block{b}" for b in range(10))
    text += '''] ⟨m.val / 30, by have := m.isLt; omega⟩
      ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩ l

'''
    text += "-- Reindex the checked data without normalizing coefficient values during elaboration.\n"
    text += "attribute [local irreducible] publishedCompensationCoefficient BinaryGrid.toRat\n"
    text += "".join(f"  publishedCompensationGridNumerator{name}Block{b}\n" for b in range(10))
    text += "\n"
    text += f'''/-- Every exact numerator agrees with its original decoded source coefficient. -/
theorem publishedCompensation_grid_coefficient_{name} (m : Fin 300) (l : Fin 150) :
    publishedCompensationCoefficient {slot} m l =
      BinaryGrid.toRat 128 (publishedCompensationGridNumerator{name} m l) := by
  fin_cases_blocks m 30 publishedCompensation_grid_coefficient_{name}Block l

/-- Exact point intervals for the complete source coefficient table. -/
def publishedCompensationGrid{name} (m : Fin 300) (l : Fin 150) : Interval Int :=
  point (publishedCompensationGridNumerator{name} m l)

/-- Every integer-grid coefficient contains the actual continuum coefficient. -/
theorem publishedCompensation_grid_sound_{name} (m : Fin 300) (l : Fin 150) :
    (publishedCompensationGrid{name} m l).ContainsReal (BinaryGrid.decode 128)
      (publishedCompensation.coefficient {slot} m l) := by
  unfold publishedCompensationGrid{name}
  rw [BinaryGrid.containsReal_iff]
  let n := publishedCompensationGridNumerator{name} m l
  change BinaryGrid.value 128 n ≤ (publishedCompensationCoefficient {slot} m l : ℝ) ∧
    (publishedCompensationCoefficient {slot} m l : ℝ) ≤ BinaryGrid.value 128 n
  dsimp only [n]
  rw [← BinaryGrid.cast_toRat, ← publishedCompensation_grid_coefficient_{name}]
  exact ⟨le_rfl, le_rfl⟩

end NavierStokes.SpectralProfile
'''
    return text


def write(path, text):
    if any(len(line) > 100 for line in text.splitlines()):
        raise ValueError(f"Generated Lean exceeds 100 columns: {path.name}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def generate(source, data, output, entries):
    provenance = json.loads((source / "provenance.json").read_text())
    for name in entries:
        slot = NAMES.index(name)
        raw = (source / (name + ".hex")).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != provenance["arrays"][name]["hexSHA256"]:
            raise ValueError(f"{name} disagrees with tracked source provenance")
        encoded = raw.decode().strip()
        if len(encoded) != 300 * 150 * 16:
            raise ValueError(f"{name} must contain 45000 words")
        values = [DECODE(int(encoded[i:i + 16], 16)) for i in range(0, len(encoded), 16)]
        nums = []
        for q in values:
            v = q * 2 ** 128
            if v.denominator != 1:
                raise ValueError(f"{name} contains a coefficient outside the 128-bit grid")
            nums.append(str(v.numerator))
        data.mkdir(parents=True, exist_ok=True)
        for b in range(10):
            payload = {"precision": 128, "sourceSHA256": digest, "sourceRowOffset": 30 * b,
                       "shape": [30, 150], "numerators": nums[4500 * b:4500 * (b + 1)]}
            (data / f"{name}_{b}.json").write_text(json.dumps(payload, separators=(",", ":")) + "\n")
            write(output / f"CompensationGrid{name}Block{b}.lean", shard(name, slot, b))
        write(output / f"CompensationGrid{name}.lean", aggregate(name, slot))
        print(name, "ten 4500-entry shards and one aggregate proposed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path,
                   default=ROOT / "NavierStokes/Nonuniqueness/Profile/Data/Compensation")
    p.add_argument("--data", type=Path,
                   default=ROOT / "NavierStokes/Nonuniqueness/Profile/Data/Compensation/Grid")
    p.add_argument("--output", type=Path,
                   default=ROOT / "NavierStokes/Nonuniqueness/Profile/Certificates")
    p.add_argument("--entries", nargs="+", choices=NAMES, default=list(NAMES))
    a = p.parse_args()
    generate(a.source, a.data, a.output, a.entries)


if __name__ == "__main__":
    main()
