/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Tables0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Tables1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Tables2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Tables3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Tables4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.TableFamily

/-!
# The shifted family of the lower endpoint

The 25 odd finite-rank fields of the lower endpoint of the eigenvalue bracket, solved at the
spectral shift `21/200` and stored at a quarter of their size by
`Computation/Shifted/export-fields.py`, as a `Shifted.TableFamily`: the tables, their dispatch
on natural indices, the numerator bounds checked in the kernel and the grid exponents. Written
by `Computation/Shifted/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open NavierStokes.Nonuniqueness.FiniteRank

/-- The tables of the shifted fields. -/
def tables : Fin 25 → StoredTables 40 300 150 :=
  ![tables00, tables01, tables02, tables03, tables04, tables05, tables06, tables07, tables08,
    tables09, tables10, tables11, tables12, tables13, tables14, tables15, tables16, tables17,
    tables18, tables19, tables20, tables21, tables22, tables23, tables24]

/-- The tables by a match on natural indices (the last table past `24`). -/
def tablesN (a : ℕ) : StoredTables 40 300 150 :=
  match a with
  | 0 => tables00
  | 1 => tables01
  | 2 => tables02
  | 3 => tables03
  | 4 => tables04
  | 5 => tables05
  | 6 => tables06
  | 7 => tables07
  | 8 => tables08
  | 9 => tables09
  | 10 => tables10
  | 11 => tables11
  | 12 => tables12
  | 13 => tables13
  | 14 => tables14
  | 15 => tables15
  | 16 => tables16
  | 17 => tables17
  | 18 => tables18
  | 19 => tables19
  | 20 => tables20
  | 21 => tables21
  | 22 => tables22
  | 23 => tables23
  | _ => tables24

/-- The dispatch agrees with the tables below `25`. -/
theorem tablesN_eq {a : ℕ} (ha : a < 25) : tablesN a = tables ⟨a, ha⟩ := by
  interval_cases a <;> rfl

/-- Every radial numerator is at most `2 ^ 38` and every swirl and pressure numerator at most
`2 ^ 34` in absolute value. -/
theorem rowBoundCheck (j : Fin 25) (m : Fin 300) :
    (tables j).rowBoundCheck 39 35 35 m = true := by
  fin_cases j
  exacts [tables00_rowBoundCheck m, tables01_rowBoundCheck m, tables02_rowBoundCheck m,
    tables03_rowBoundCheck m, tables04_rowBoundCheck m, tables05_rowBoundCheck m,
    tables06_rowBoundCheck m, tables07_rowBoundCheck m, tables08_rowBoundCheck m,
    tables09_rowBoundCheck m, tables10_rowBoundCheck m, tables11_rowBoundCheck m,
    tables12_rowBoundCheck m, tables13_rowBoundCheck m, tables14_rowBoundCheck m,
    tables15_rowBoundCheck m, tables16_rowBoundCheck m, tables17_rowBoundCheck m,
    tables18_rowBoundCheck m, tables19_rowBoundCheck m, tables20_rowBoundCheck m,
    tables21_rowBoundCheck m, tables22_rowBoundCheck m, tables23_rowBoundCheck m,
    tables24_rowBoundCheck m]

/-- The grid exponents lie in `[34, 37]` (radial), `[32, 37]` (swirl) and `[28, 37]`
(pressure). -/
theorem precision_mem (j : Fin 25) :
    (34 ≤ (tables j).radialPrecision ∧ (tables j).radialPrecision ≤ 37) ∧
      (32 ≤ (tables j).swirlPrecision ∧ (tables j).swirlPrecision ≤ 37) ∧
      (28 ≤ (tables j).pressurePrecision ∧ (tables j).pressurePrecision ≤ 37) := by
  revert j
  decide

/-- **The shifted family of the lower endpoint.** -/
def family : Shifted.TableFamily where
  tables := tables
  tablesN := tablesN
  tablesN_eq := tablesN_eq
  rowBoundCheck := rowBoundCheck
  radialPrecision_mem j := (precision_mem j).1
  swirlPrecision_mem j := (precision_mem j).2.1
  pressurePrecision_mem j := (precision_mem j).2.2

end NavierStokes.Nonuniqueness.Shifted.Lower
