/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Stored odd finite-rank fields `5` to `9`

The numerators of the odd finite-rank fields `j = 5, …, 9` (boundary set 4), read from
`Computation/FiniteRank/Data/Odd/j05.json` to `j09.json` as rows of `150` signed slots of `40` bits,
with the exponents of the dyadic grids recorded in each file. The SHA-256 digests of the files and
of their numerators are in `Data/provenance.json`, which `field-data-modules.py --check` recomputes
from the files. For each field the kernel checks that every radial numerator is at most `2 ^ 38` and
every swirl and pressure numerator at most `2 ^ 34` in absolute value. The module is written by
`Computation/FiniteRank/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The stored odd field `5`, from `Data/Odd/j05.json`. -/
def storedOddTables05 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j05.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j05.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j05.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j05.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j05.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j05.json") "p"

/-- Every radial numerator of the stored odd field `5` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables05_rowBoundCheck (m : Fin 300) :
    storedOddTables05.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `6`, from `Data/Odd/j06.json`. -/
def storedOddTables06 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j06.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j06.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j06.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j06.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j06.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j06.json") "p"

/-- Every radial numerator of the stored odd field `6` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables06_rowBoundCheck (m : Fin 300) :
    storedOddTables06.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `7`, from `Data/Odd/j07.json`. -/
def storedOddTables07 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j07.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j07.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j07.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j07.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j07.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j07.json") "p"

/-- Every radial numerator of the stored odd field `7` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables07_rowBoundCheck (m : Fin 300) :
    storedOddTables07.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `8`, from `Data/Odd/j08.json`. -/
def storedOddTables08 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j08.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j08.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j08.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j08.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j08.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j08.json") "p"

/-- Every radial numerator of the stored odd field `8` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables08_rowBoundCheck (m : Fin 300) :
    storedOddTables08.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `9`, from `Data/Odd/j09.json`. -/
def storedOddTables09 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j09.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j09.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j09.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j09.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j09.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j09.json") "p"

/-- Every radial numerator of the stored odd field `9` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables09_rowBoundCheck (m : Fin 300) :
    storedOddTables09.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
