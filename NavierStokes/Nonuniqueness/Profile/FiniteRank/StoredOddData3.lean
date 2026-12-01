/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Stored odd finite-rank fields `15` to `19`

The numerators of the odd finite-rank fields `j = 15, …, 19` (boundary set 4), read from
`Computation/FiniteRank/Data/Odd/j15.json` to `j19.json` as rows of `150` signed slots of `40` bits,
with the exponents of the dyadic grids recorded in each file. The SHA-256 digests of the files and
of their numerators are in `Data/provenance.json`, which `field-data-modules.py --check` recomputes
from the files. For each field the kernel checks that every radial numerator is at most `2 ^ 38` and
every swirl and pressure numerator at most `2 ^ 34` in absolute value. The module is written by
`Computation/FiniteRank/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The stored odd field `15`, from `Data/Odd/j15.json`. -/
def storedOddTables15 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j15.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j15.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j15.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j15.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j15.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j15.json") "p"

/-- Every radial numerator of the stored odd field `15` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables15_rowBoundCheck (m : Fin 300) :
    storedOddTables15.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `16`, from `Data/Odd/j16.json`. -/
def storedOddTables16 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j16.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j16.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j16.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j16.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j16.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j16.json") "p"

/-- Every radial numerator of the stored odd field `16` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables16_rowBoundCheck (m : Fin 300) :
    storedOddTables16.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `17`, from `Data/Odd/j17.json`. -/
def storedOddTables17 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j17.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j17.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j17.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j17.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j17.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j17.json") "p"

/-- Every radial numerator of the stored odd field `17` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables17_rowBoundCheck (m : Fin 300) :
    storedOddTables17.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `18`, from `Data/Odd/j18.json`. -/
def storedOddTables18 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j18.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j18.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j18.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j18.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j18.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j18.json") "p"

/-- Every radial numerator of the stored odd field `18` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables18_rowBoundCheck (m : Fin 300) :
    storedOddTables18.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

/-- The stored odd field `19`, from `Data/Odd/j19.json`. -/
def storedOddTables19 : StoredTables 40 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j19.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j19.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Odd/j19.json") "precision.p"
  radial := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j19.json") "u1"
  swirl := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j19.json") "u3"
  pressure := packed_int_rows% 40 150
    (include_str "../../Computation/FiniteRank/Data/Odd/j19.json") "p"

/-- Every radial numerator of the stored odd field `19` is at most `2 ^ 38` and every swirl
and pressure numerator at most `2 ^ 34` in absolute value. -/
theorem storedOddTables19_rowBoundCheck (m : Fin 300) :
    storedOddTables19.rowBoundCheck 39 35 35 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
