/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Stored odd finite-rank fields `10` to `14`

The numerators of the odd finite-rank fields `j = 10, …, 14` (boundary set 4), read from
`Computation/FiniteRank/Data/Odd/j10.json` to `j14.json` as rows of `150` signed slots of `40` bits,
with the exponents of the dyadic grids recorded in each file. The SHA-256 digests of the files and
of their numerators are in `Data/provenance.json`, which `field-data-modules.py --check` recomputes
from the files. For each field the kernel checks that every radial numerator is at most `2 ^ 38` and
every swirl and pressure numerator at most `2 ^ 34` in absolute value. The module is written by
`Computation/FiniteRank/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The stored odd field `10`, from `Data/Odd/j10.json`. -/
def storedOddTables10 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j10.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j10.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j10.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j10.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j10.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j10.json") "p"

/-- Every radial numerator of the stored odd field `10` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables10_rowBoundCheck (m : Fin 300) :
    storedOddTables10.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `11`, from `Data/Odd/j11.json`. -/
def storedOddTables11 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j11.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j11.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j11.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j11.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j11.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j11.json") "p"

/-- Every radial numerator of the stored odd field `11` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables11_rowBoundCheck (m : Fin 300) :
    storedOddTables11.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `12`, from `Data/Odd/j12.json`. -/
def storedOddTables12 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j12.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j12.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j12.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j12.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j12.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j12.json") "p"

/-- Every radial numerator of the stored odd field `12` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables12_rowBoundCheck (m : Fin 300) :
    storedOddTables12.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `13`, from `Data/Odd/j13.json`. -/
def storedOddTables13 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j13.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j13.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j13.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j13.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j13.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j13.json") "p"

/-- Every radial numerator of the stored odd field `13` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables13_rowBoundCheck (m : Fin 300) :
    storedOddTables13.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `14`, from `Data/Odd/j14.json`. -/
def storedOddTables14 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j14.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j14.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j14.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j14.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j14.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j14.json") "p"

/-- Every radial numerator of the stored odd field `14` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables14_rowBoundCheck (m : Fin 300) :
    storedOddTables14.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
