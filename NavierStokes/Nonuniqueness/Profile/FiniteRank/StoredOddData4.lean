/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Stored odd finite-rank fields `20` to `24`

The numerators of the odd finite-rank fields `j = 20, …, 24` (boundary set 4), read from
`Computation/FiniteRank/Data/Odd/j20.json` to `j24.json` as rows of `150` signed slots of `40` bits,
with the exponents of the dyadic grids recorded in each file. The SHA-256 digests of the files and
of their numerators are in `Data/provenance.json`, which `field-data-modules.py --check` recomputes
from the files. For each field the kernel checks that every radial numerator is at most `2 ^ 38` and
every swirl and pressure numerator at most `2 ^ 34` in absolute value. The module is written by
`Computation/FiniteRank/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The stored odd field `20`, from `Data/Odd/j20.json`. -/
def storedOddTables20 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j20.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j20.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j20.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j20.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j20.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j20.json") "p"

/-- Every radial numerator of the stored odd field `20` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables20_rowBoundCheck (m : Fin 300) :
    storedOddTables20.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `21`, from `Data/Odd/j21.json`. -/
def storedOddTables21 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j21.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j21.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j21.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j21.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j21.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j21.json") "p"

/-- Every radial numerator of the stored odd field `21` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables21_rowBoundCheck (m : Fin 300) :
    storedOddTables21.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `22`, from `Data/Odd/j22.json`. -/
def storedOddTables22 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j22.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j22.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j22.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j22.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j22.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j22.json") "p"

/-- Every radial numerator of the stored odd field `22` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables22_rowBoundCheck (m : Fin 300) :
    storedOddTables22.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `23`, from `Data/Odd/j23.json`. -/
def storedOddTables23 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j23.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j23.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j23.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j23.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j23.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j23.json") "p"

/-- Every radial numerator of the stored odd field `23` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables23_rowBoundCheck (m : Fin 300) :
    storedOddTables23.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `24`, from `Data/Odd/j24.json`. -/
def storedOddTables24 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j24.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j24.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j24.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j24.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j24.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j24.json") "p"

/-- Every radial numerator of the stored odd field `24` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables24_rowBoundCheck (m : Fin 300) :
    storedOddTables24.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
