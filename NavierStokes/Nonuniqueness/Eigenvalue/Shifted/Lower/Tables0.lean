/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Shifted odd fields `0` to `4`, lower endpoint

The numerators of the shifted odd fields `j = 0, …, 4` of the lower endpoint of the eigenvalue
bracket, read from `Computation/FiniteRank/Data/OddLower/j00.json` to `j04.json` as rows of `150`
signed slots of `40` bits, with the exponents of the dyadic grids recorded in each file. For each
field the kernel checks that every radial numerator is at most `2 ^ 38` and every swirl and pressure
numerator at most `2 ^ 34` in absolute value. Written by
`Computation/Shifted/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open NavierStokes.Nonuniqueness.FiniteRank

/-- The shifted odd field `0`, from `Data/OddLower/j00.json`. -/
def tables00 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j00.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j00.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j00.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j00.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j00.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j00.json") "p"

/-- Every radial numerator of the shifted field `0` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables00_rowBoundCheck (m : Fin 300) :
    tables00.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `1`, from `Data/OddLower/j01.json`. -/
def tables01 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j01.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j01.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j01.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j01.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j01.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j01.json") "p"

/-- Every radial numerator of the shifted field `1` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables01_rowBoundCheck (m : Fin 300) :
    tables01.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `2`, from `Data/OddLower/j02.json`. -/
def tables02 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j02.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j02.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j02.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j02.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j02.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j02.json") "p"

/-- Every radial numerator of the shifted field `2` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables02_rowBoundCheck (m : Fin 300) :
    tables02.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `3`, from `Data/OddLower/j03.json`. -/
def tables03 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j03.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j03.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j03.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j03.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j03.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j03.json") "p"

/-- Every radial numerator of the shifted field `3` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables03_rowBoundCheck (m : Fin 300) :
    tables03.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `4`, from `Data/OddLower/j04.json`. -/
def tables04 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j04.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j04.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j04.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j04.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j04.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j04.json") "p"

/-- Every radial numerator of the shifted field `4` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables04_rowBoundCheck (m : Fin 300) :
    tables04.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
