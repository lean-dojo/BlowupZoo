/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Shifted odd fields `5` to `9`, upper endpoint

The numerators of the shifted odd fields `j = 5, …, 9` of the upper endpoint of the eigenvalue
bracket, read from `Computation/FiniteRank/Data/OddUpper/j05.json` to `j09.json` as rows of `150`
signed slots of `40` bits, with the exponents of the dyadic grids recorded in each file. For each
field the kernel checks that every radial numerator is at most `2 ^ 38` and every swirl and pressure
numerator at most `2 ^ 34` in absolute value. Written by
`Computation/Shifted/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open NavierStokes.Nonuniqueness.FiniteRank

/-- The shifted odd field `5`, from `Data/OddUpper/j05.json`. -/
def tables05 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j05.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j05.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j05.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j05.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j05.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j05.json") "p"

/-- Every radial numerator of the shifted field `5` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables05_rowBoundCheck (m : Fin 300) :
    tables05.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `6`, from `Data/OddUpper/j06.json`. -/
def tables06 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j06.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j06.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j06.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j06.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j06.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j06.json") "p"

/-- Every radial numerator of the shifted field `6` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables06_rowBoundCheck (m : Fin 300) :
    tables06.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `7`, from `Data/OddUpper/j07.json`. -/
def tables07 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j07.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j07.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j07.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j07.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j07.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j07.json") "p"

/-- Every radial numerator of the shifted field `7` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables07_rowBoundCheck (m : Fin 300) :
    tables07.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `8`, from `Data/OddUpper/j08.json`. -/
def tables08 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j08.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j08.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j08.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j08.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j08.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j08.json") "p"

/-- Every radial numerator of the shifted field `8` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables08_rowBoundCheck (m : Fin 300) :
    tables08.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `9`, from `Data/OddUpper/j09.json`. -/
def tables09 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j09.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j09.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddUpper/j09.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j09.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j09.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddUpper/j09.json") "p"

/-- Every radial numerator of the shifted field `9` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables09_rowBoundCheck (m : Fin 300) :
    tables09.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
