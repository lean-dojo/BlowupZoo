/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Stored odd finite-rank fields `0` to `4`

The numerators of the odd finite-rank fields `j = 0, …, 4` (boundary set 4), read from
`Computation/FiniteRank/Data/Odd/j00.json` to `j04.json` as rows of `150` signed slots of `40` bits,
with the exponents of the dyadic grids recorded in each file. The SHA-256 digests of the files and
of their numerators are in `Data/provenance.json`, which `field-data-modules.py --check` recomputes
from the files. For each field the kernel checks that every radial numerator is at most `2 ^ 38` and
every swirl and pressure numerator at most `2 ^ 34` in absolute value. The module is written by
`Computation/FiniteRank/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The stored odd field `0`, from `Data/Odd/j00.json`. -/
def storedOddTables00 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j00.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j00.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j00.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j00.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j00.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j00.json") "p"

/-- Every radial numerator of the stored odd field `0` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables00_rowBoundCheck (m : Fin 300) :
    storedOddTables00.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `1`, from `Data/Odd/j01.json`. -/
def storedOddTables01 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j01.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j01.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j01.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j01.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j01.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j01.json") "p"

/-- Every radial numerator of the stored odd field `1` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables01_rowBoundCheck (m : Fin 300) :
    storedOddTables01.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `2`, from `Data/Odd/j02.json`. -/
def storedOddTables02 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j02.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j02.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j02.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j02.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j02.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j02.json") "p"

/-- Every radial numerator of the stored odd field `2` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables02_rowBoundCheck (m : Fin 300) :
    storedOddTables02.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `3`, from `Data/Odd/j03.json`. -/
def storedOddTables03 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j03.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j03.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j03.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j03.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j03.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j03.json") "p"

/-- Every radial numerator of the stored odd field `3` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables03_rowBoundCheck (m : Fin 300) :
    storedOddTables03.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `4`, from `Data/Odd/j04.json`. -/
def storedOddTables04 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j04.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j04.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j04.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j04.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j04.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j04.json") "p"

/-- Every radial numerator of the stored odd field `4` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables04_rowBoundCheck (m : Fin 300) :
    storedOddTables04.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
