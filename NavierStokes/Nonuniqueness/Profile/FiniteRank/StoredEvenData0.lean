/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Stored even finite-rank fields `0` to `4`

The numerators of the even finite-rank fields `j = 0, …, 4` (boundary set 3), read from
`Computation/FiniteRank/Data/Even/j00.json` to `j04.json` as rows of `150` signed slots of `32`
bits, with the exponents of the dyadic grids recorded in each file. The SHA-256 digests of the files
and of their numerators are in `Data/provenance.json`, which `field-data-modules.py --check`
recomputes from the files. For each field the kernel checks that every radial numerator is at most
`2 ^ 30` and every swirl and pressure numerator at most `2 ^ 28` in absolute value. The module is
written by `Computation/FiniteRank/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The stored even field `0`, from `Data/Even/j00.json`. -/
def storedEvenTables00 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j00.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j00.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j00.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j00.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j00.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j00.json") "p"

/-- Every radial numerator of the stored even field `0` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables00_rowBoundCheck (m : Fin 300) :
    storedEvenTables00.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `1`, from `Data/Even/j01.json`. -/
def storedEvenTables01 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j01.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j01.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j01.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j01.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j01.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j01.json") "p"

/-- Every radial numerator of the stored even field `1` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables01_rowBoundCheck (m : Fin 300) :
    storedEvenTables01.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `2`, from `Data/Even/j02.json`. -/
def storedEvenTables02 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j02.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j02.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j02.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j02.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j02.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j02.json") "p"

/-- Every radial numerator of the stored even field `2` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables02_rowBoundCheck (m : Fin 300) :
    storedEvenTables02.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `3`, from `Data/Even/j03.json`. -/
def storedEvenTables03 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j03.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j03.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j03.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j03.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j03.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j03.json") "p"

/-- Every radial numerator of the stored even field `3` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables03_rowBoundCheck (m : Fin 300) :
    storedEvenTables03.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `4`, from `Data/Even/j04.json`. -/
def storedEvenTables04 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j04.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j04.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j04.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j04.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j04.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j04.json") "p"

/-- Every radial numerator of the stored even field `4` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables04_rowBoundCheck (m : Fin 300) :
    storedEvenTables04.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
