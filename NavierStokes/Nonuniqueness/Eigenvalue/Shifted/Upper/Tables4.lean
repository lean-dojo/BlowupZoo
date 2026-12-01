/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Shifted odd fields `20` to `24`, upper endpoint

The numerators of the shifted odd fields `j = 20, …, 24` of the upper endpoint of the eigenvalue
bracket, read from `Computation/FiniteRank/Data/OddUpper/j20.json` to `j24.json` as rows of `150`
signed slots of `40` bits, with the exponents of the dyadic grids recorded in each file. For each
field the kernel checks that every radial numerator is at most `2 ^ 38` and every swirl and pressure
numerator at most `2 ^ 34` in absolute value. Written by
`Computation/Shifted/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open NavierStokes.Nonuniqueness.FiniteRank

/-- The shifted odd field `20`, from `Data/OddUpper/j20.json`. -/
def tables20 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j20.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j20.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j20.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j20.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j20.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j20.json") "p"

/-- Every radial numerator of the shifted field `20` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables20_rowBoundCheck (m : Fin 300) :
    tables20.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `21`, from `Data/OddUpper/j21.json`. -/
def tables21 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j21.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j21.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j21.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j21.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j21.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j21.json") "p"

/-- Every radial numerator of the shifted field `21` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables21_rowBoundCheck (m : Fin 300) :
    tables21.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `22`, from `Data/OddUpper/j22.json`. -/
def tables22 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j22.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j22.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j22.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j22.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j22.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j22.json") "p"

/-- Every radial numerator of the shifted field `22` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables22_rowBoundCheck (m : Fin 300) :
    tables22.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `23`, from `Data/OddUpper/j23.json`. -/
def tables23 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j23.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j23.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j23.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j23.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j23.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j23.json") "p"

/-- Every radial numerator of the shifted field `23` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables23_rowBoundCheck (m : Fin 300) :
    tables23.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `24`, from `Data/OddUpper/j24.json`. -/
def tables24 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j24.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j24.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j24.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j24.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j24.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j24.json") "p"

/-- Every radial numerator of the shifted field `24` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables24_rowBoundCheck (m : Fin 300) :
    tables24.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
