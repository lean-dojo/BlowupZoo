#!/usr/bin/env python3
"""Lean data modules of the shifted odd finite-rank fields of the eigenvalue bracket.

For a family TAG (Lower or Upper) the fields are the files
Computation/FiniteRank/Data/Odd<TAG>/jNN.json (format of Computation/FiniteRank/field_words.py).
This script writes Eigenvalue/Shifted/<TAG>/Tables<k>.lean, five fields per module read with
`packed_int_rows%` and `json_data%` through `include_str` (the kernel checks the numerator bounds),
and Eigenvalue/Shifted/<TAG>/Family.lean, the `Shifted.TableFamily` of the 25 tables.

  python3 -I field-data-modules.py --tag Lower --write
Without --write it compares the modules on disk with the generated text.
"""
import argparse, json, textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
SHARD = 5


def tables_module(tag, k):
    idx = list(range(SHARD * k, SHARD * k + SHARD))
    ns = f"NavierStokes.Nonuniqueness.Shifted.{tag}"
    summary = (f"The numerators of the shifted odd fields `j = {idx[0]}, …, {idx[-1]}` of the "
               f"{tag.lower()} endpoint of the eigenvalue bracket, read from "
               f"`Computation/FiniteRank/Data/Odd{tag}/j{idx[0]:02d}.json` to "
               f"`j{idx[-1]:02d}.json` as rows of `150` signed slots of `40` bits, with the "
               "exponents of the dyadic grids recorded in each file. For each field the kernel "
               "checks that every radial numerator is at most `2 ^ 38` and every swirl and "
               "pressure numerator at most `2 ^ 34` in absolute value. Written by "
               "`Computation/Shifted/field-data-modules.py`.")
    out = [HEADER, "public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables",
           "public import CAS.Numerics.PackedJson", "", "/-!",
           f"# Shifted odd fields `{idx[0]}` to `{idx[-1]}`, {tag.lower()} endpoint", "",
           textwrap.fill(summary, 100, break_long_words=False, break_on_hyphens=False), "-/", "",
           "@[expose] public section", "", f"namespace {ns}", "",
           "open NavierStokes.Nonuniqueness.FiniteRank", ""]
    for j in idx:
        path = f'"../../../Computation/FiniteRank/Data/Odd{tag}/j{j:02d}.json"'
        out += [f"/-- The shifted odd field `{j}`, from `Data/Odd{tag}/j{j:02d}.json`. -/",
                f"def tables{j:02d} : StoredTables 40 300 150 where"]
        for a, n in (("u1", "radial"), ("u3", "swirl"), ("p", "pressure")):
            out += [f"  {n}Precision :=", f'    json_data% (include_str {path}) "precision.{a}"']
        for a, n in (("u1", "radial"), ("u3", "swirl"), ("p", "pressure")):
            out += [f"  {n} := packed_int_rows% 40 150", f'    (include_str {path}) "{a}"']
        out += ["", f"/-- Every radial numerator of the shifted field `{j}` is at most `2 ^ 38` and "
                "every swirl and", "pressure numerator at most `2 ^ 34` in absolute value. -/",
                f"theorem tables{j:02d}_rowBoundCheck (m : Fin 300) :",
                f"    tables{j:02d}.rowBoundCheck 39 35 35 m = true := by",
                "  revert m", "  decide +kernel", ""]
    out += [f"end {ns}", ""]
    return "\n".join(out)


def family_module(tag, mu):
    ns = f"NavierStokes.Nonuniqueness.Shifted.{tag}"
    imports = "\n".join(f"public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{tag}.Tables{k}"
                        for k in range(5))
    tabs = ", ".join(f"tables{j:02d}" for j in range(25))
    tab_lines = textwrap.fill(tabs, 96, initial_indent="    ", subsequent_indent="    ")
    match = "\n".join(f"  | {j} => tables{j:02d}" for j in range(24)) + "\n  | _ => tables24"
    ex = ", ".join(f"tables{j:02d}_rowBoundCheck m" for j in range(25))
    ex_lines = textwrap.fill(ex, 98, initial_indent="", subsequent_indent="    ")
    return f"""{HEADER}
{imports}
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.TableFamily

/-!
# The shifted family of the {tag.lower()} endpoint

The 25 odd finite-rank fields of the {tag.lower()} endpoint of the eigenvalue bracket, solved at the
spectral shift `{mu}` and stored at a quarter of their size by
`Computation/Shifted/export-fields.py`, as a `Shifted.TableFamily`: the tables, their dispatch
on natural indices, the numerator bounds checked in the kernel and the grid exponents. Written
by `Computation/Shifted/field-data-modules.py`.
-/

@[expose] public section

namespace {ns}

open NavierStokes.Nonuniqueness.FiniteRank

/-- The tables of the shifted fields. -/
def tables : Fin 25 → StoredTables 40 300 150 :=
  ![{tab_lines.strip()}]

/-- The tables by a match on natural indices (the last table past `24`). -/
def tablesN (a : ℕ) : StoredTables 40 300 150 :=
  match a with
{match}

/-- The dispatch agrees with the tables below `25`. -/
theorem tablesN_eq {{a : ℕ}} (ha : a < 25) : tablesN a = tables ⟨a, ha⟩ := by
  interval_cases a <;> rfl

/-- Every radial numerator is at most `2 ^ 38` and every swirl and pressure numerator at most
`2 ^ 34` in absolute value. -/
theorem rowBoundCheck (j : Fin 25) (m : Fin 300) :
    (tables j).rowBoundCheck 39 35 35 m = true := by
  fin_cases j
  exacts [{ex_lines}]

/-- The grid exponents lie in `[34, 37]` (radial), `[32, 37]` (swirl) and `[28, 37]`
(pressure). -/
theorem precision_mem (j : Fin 25) :
    (34 ≤ (tables j).radialPrecision ∧ (tables j).radialPrecision ≤ 37) ∧
      (32 ≤ (tables j).swirlPrecision ∧ (tables j).swirlPrecision ≤ 37) ∧
      (28 ≤ (tables j).pressurePrecision ∧ (tables j).pressurePrecision ≤ 37) := by
  revert j
  decide

/-- **The shifted family of the {tag.lower()} endpoint.** -/
def family : Shifted.TableFamily where
  tables := tables
  tablesN := tablesN
  tablesN_eq := tablesN_eq
  rowBoundCheck := rowBoundCheck
  radialPrecision_mem j := (precision_mem j).1
  swirlPrecision_mem j := (precision_mem j).2.1
  pressurePrecision_mem j := (precision_mem j).2.2

end {ns}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True, choices=["Lower", "Upper"])
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    mu = {"Lower": "21/200", "Upper": "3/25"}[a.tag]
    lean = ROOT / "Eigenvalue" / "Shifted" / a.tag
    files = {lean / f"Tables{k}.lean": tables_module(a.tag, k) for k in range(5)}
    files[lean / "Family.lean"] = family_module(a.tag, mu)
    bad = 0
    for p, t in files.items():
        if a.write:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(t)
        elif not p.exists() or p.read_text() != t:
            print("differs:", p); bad += 1
    raise SystemExit(1 if bad else 0)


if __name__ == "__main__":
    main()
