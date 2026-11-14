#!/usr/bin/env python3
"""Generate Profile/ThetaNodeRowTables{Cos,Sin}.lean: the stored θ node rows, one literal per row.

`thetaCosLiteral` and `thetaSinLiteral` hold the `302` node rows of `613` slots of `352` bits
each in one literal of about 8 MB. A kernel check that reads row `g` as a slot of that literal
shifts the whole literal and keeps the shifted value, and one `β` row of the residual rule reads
`300` rows of each. The generated module stores every row in its own literal (`nat_literal%` of
`thetaCosRow g`, about 27 kB) and selects it by a balanced `cond` tree on `g`
(`storedThetaCosRow`, `storedThetaSinRow`); one finite check per family identifies each row
with the slot of the stored literal. Usage:
  generate-theta-row-tables.py [--out DIR] [--write]
Without --write the script checks that the existing file matches.
"""
import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "Profile")
ROWS = 302


import textwrap


def _doc(text):
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    return textwrap.fill('/-- ' + '`'.join(parts) + '\u00a0-/', 100,
                         break_long_words=False, break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def tree(kind, lo, hi, indent):
    pad = " " * indent
    if hi - lo == 1:
        return f"{pad}(nat_literal% (theta{kind}Row {lo}))"
    mid = (lo + hi) // 2
    return (f"{pad}(cond (Nat.blt g {mid})\n" + tree(kind, lo, mid, indent + 2) + "\n"
            + tree(kind, mid, hi, indent + 2) + ")")


def family(kind, word):
    return f"""/-- The {word} rows `g < {ROWS}` at the `θ` nodes, one literal per row. -/
def theta{kind}RowTable (g : ℕ) : ℕ :=
{tree(kind, 0, ROWS, 2)}

/-- The stored node row `g` of the {word}s in `θ`. -/
def storedTheta{kind}Row (g : ℕ) : ℕ :=
  cond (Nat.blt g {ROWS}) (theta{kind}RowTable g) (slot (352 * 613) g theta{kind}Literal)

{_doc(f'All {ROWS} stored {word} node rows equal the corresponding 613-slot rows of the {word} literal.')}theorem storedTheta{kind}Row_check :
    ∀ g : Fin {ROWS}, storedTheta{kind}Row g = slot (352 * 613) g theta{kind}Literal := by
  cega [fast, batch := 32]

/-- Every stored {word} row is the slot of the stored literal. -/
theorem storedTheta{kind}Row_eq (g : ℕ) :
    storedTheta{kind}Row g = slot (352 * 613) g theta{kind}Literal := by
  by_cases h : g < {ROWS}
  · exact storedTheta{kind}Row_check ⟨g, h⟩
  · have hb : Nat.blt g {ROWS} = false := by
      cases hc : Nat.blt g {ROWS}
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hc) h
    rw [storedTheta{kind}Row, hb]
    rfl
"""


def family_module(kind, word):
    return f"""/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ThetaNodeRows
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.Profile.ThetaNodeRows

/-!
# The stored {word} rows at the `θ` nodes, one literal per row

Every {word} row `g < {ROWS}` of `theta{kind}Literal` is its own literal, computed from its definition
during elaboration (`nat_literal%`) and selected by a balanced `cond` tree on the row index
(`storedTheta{kind}Row`); a finite check identifies each row with the slot of the stored literal
(`storedTheta{kind}Row_eq`). Written by `Computation/Residual/generate-theta-row-tables.py`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

{family(kind, word)}
end NavierStokes.SpectralProfile
"""


def outputs(out):
    return {os.path.join(out, "ThetaNodeRowTablesCos.lean"): family_module("Cos", "cosine"),
            os.path.join(out, "ThetaNodeRowTablesSin.lean"): family_module("Sin", "sine")}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=OUT)
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    bad = 0
    for path, t in outputs(a.out).items():
        if a.write:
            open(path, "w").write(t)
        elif not os.path.exists(path) or open(path).read() != t:
            print(f"differs: {path}")
            bad += 1
    print(f"{len(outputs(a.out))} modules" + (" written" if a.write else f", {bad} differ"))
    sys.exit(1 if bad and not a.write else 0)


if __name__ == "__main__":
    main()
