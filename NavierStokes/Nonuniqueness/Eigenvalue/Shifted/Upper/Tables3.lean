/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Shifted odd fields `15` to `19`, upper endpoint

The numerators of the shifted odd fields `j = 15, …, 19` of the upper endpoint of the eigenvalue
bracket, read from `Computation/FiniteRank/Data/OddUpper/j15.json` to `j19.json` as rows of `150`
signed slots of `40` bits, with the exponents of the dyadic grids recorded in each file. For each
field the kernel checks that every radial numerator is at most `2 ^ 38` and every swirl and pressure
numerator at most `2 ^ 34` in absolute value. Written by
`Computation/Shifted/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open NavierStokes.Nonuniqueness.FiniteRank

/-- The shifted odd field `15`, from `Data/OddUpper/j15.json`. -/
def tables15 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j15.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j15.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j15.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j15.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j15.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j15.json") "p"

/-- Every radial numerator of the shifted field `15` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables15_rowBoundCheck (m : Fin 300) :
    tables15.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `16`, from `Data/OddUpper/j16.json`. -/
def tables16 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j16.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j16.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j16.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j16.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j16.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j16.json") "p"

/-- Every radial numerator of the shifted field `16` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables16_rowBoundCheck (m : Fin 300) :
    tables16.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `17`, from `Data/OddUpper/j17.json`. -/
def tables17 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j17.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j17.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j17.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j17.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j17.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j17.json") "p"

/-- Every radial numerator of the shifted field `17` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables17_rowBoundCheck (m : Fin 300) :
    tables17.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `18`, from `Data/OddUpper/j18.json`. -/
def tables18 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j18.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j18.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j18.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j18.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j18.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j18.json") "p"

/-- Every radial numerator of the shifted field `18` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables18_rowBoundCheck (m : Fin 300) :
    tables18.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `19`, from `Data/OddUpper/j19.json`. -/
def tables19 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j19.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j19.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j19.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j19.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j19.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j19.json") "p"

/-- Every radial numerator of the shifted field `19` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables19_rowBoundCheck (m : Fin 300) :
    tables19.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
