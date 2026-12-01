/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Stored even finite-rank fields `5` to `9`

The numerators of the even finite-rank fields `j = 5, …, 9` (boundary set 3), read from
`Computation/FiniteRank/Data/Even/j05.json` to `j09.json` as rows of `150` signed slots of `32`
bits, with the exponents of the dyadic grids recorded in each file. The SHA-256 digests of the files
and of their numerators are in `Data/provenance.json`, which `field-data-modules.py --check`
recomputes from the files. For each field the kernel checks that every radial numerator is at most
`2 ^ 30` and every swirl and pressure numerator at most `2 ^ 28` in absolute value. The module is
written by `Computation/FiniteRank/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The stored even field `5`, from `Data/Even/j05.json`. -/
def storedEvenTables05 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j05.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j05.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j05.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j05.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j05.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j05.json") "p"

/-- Every radial numerator of the stored even field `5` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables05_rowBoundCheck (m : Fin 300) :
    storedEvenTables05.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `6`, from `Data/Even/j06.json`. -/
def storedEvenTables06 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j06.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j06.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j06.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j06.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j06.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j06.json") "p"

/-- Every radial numerator of the stored even field `6` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables06_rowBoundCheck (m : Fin 300) :
    storedEvenTables06.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `7`, from `Data/Even/j07.json`. -/
def storedEvenTables07 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j07.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j07.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j07.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j07.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j07.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j07.json") "p"

/-- Every radial numerator of the stored even field `7` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables07_rowBoundCheck (m : Fin 300) :
    storedEvenTables07.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `8`, from `Data/Even/j08.json`. -/
def storedEvenTables08 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j08.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j08.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j08.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j08.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j08.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j08.json") "p"

/-- Every radial numerator of the stored even field `8` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables08_rowBoundCheck (m : Fin 300) :
    storedEvenTables08.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `9`, from `Data/Even/j09.json`. -/
def storedEvenTables09 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j09.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j09.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j09.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j09.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j09.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j09.json") "p"

/-- Every radial numerator of the stored even field `9` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables09_rowBoundCheck (m : Fin 300) :
    storedEvenTables09.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
