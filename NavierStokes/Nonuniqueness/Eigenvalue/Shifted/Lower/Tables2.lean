/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Shifted odd fields `10` to `14`, lower endpoint

The numerators of the shifted odd fields `j = 10, …, 14` of the lower endpoint of the eigenvalue
bracket, read from `Computation/FiniteRank/Data/OddLower/j10.json` to `j14.json` as rows of `150`
signed slots of `40` bits, with the exponents of the dyadic grids recorded in each file. For each
field the kernel checks that every radial numerator is at most `2 ^ 38` and every swirl and pressure
numerator at most `2 ^ 34` in absolute value. Written by
`Computation/Shifted/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open NavierStokes.Nonuniqueness.FiniteRank

/-- The shifted odd field `10`, from `Data/OddLower/j10.json`. -/
def tables10 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j10.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j10.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j10.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j10.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j10.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j10.json") "p"

/-- Every radial numerator of the shifted field `10` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables10_rowBoundCheck (m : Fin 300) :
    tables10.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `11`, from `Data/OddLower/j11.json`. -/
def tables11 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j11.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j11.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j11.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j11.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j11.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j11.json") "p"

/-- Every radial numerator of the shifted field `11` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables11_rowBoundCheck (m : Fin 300) :
    tables11.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `12`, from `Data/OddLower/j12.json`. -/
def tables12 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j12.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j12.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j12.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j12.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j12.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j12.json") "p"

/-- Every radial numerator of the shifted field `12` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables12_rowBoundCheck (m : Fin 300) :
    tables12.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `13`, from `Data/OddLower/j13.json`. -/
def tables13 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j13.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j13.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j13.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j13.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j13.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j13.json") "p"

/-- Every radial numerator of the shifted field `13` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables13_rowBoundCheck (m : Fin 300) :
    tables13.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The shifted odd field `14`, from `Data/OddLower/j14.json`. -/
def tables14 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j14.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j14.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../../Computation/FiniteRank/Data/OddLower/j14.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j14.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j14.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../../Computation/FiniteRank/Data/OddLower/j14.json") "p"

/-- Every radial numerator of the shifted field `14` is at most `2 ^ 38` and every swirl and
pressure numerator at most `2 ^ 34` in absolute value. -/
theorem tables14_rowBoundCheck (m : Fin 300) :
    tables14.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
