/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Stored even finite-rank fields `10` to `14`

The numerators of the even finite-rank fields `j = 10, …, 14` (boundary set 3), read from
`Computation/FiniteRank/Data/Even/j10.json` to `j14.json` as rows of `150` signed slots of `32`
bits, with the exponents of the dyadic grids recorded in each file. The SHA-256 digests of the files
and of their numerators are in `Data/provenance.json`, which `field-data-modules.py --check`
recomputes from the files. For each field the kernel checks that every radial numerator is at most
`2 ^ 30` and every swirl and pressure numerator at most `2 ^ 28` in absolute value. The module is
written by `Computation/FiniteRank/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The stored even field `10`, from `Data/Even/j10.json`. -/
def storedEvenTables10 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j10.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j10.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j10.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j10.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j10.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j10.json") "p"

/-- Every radial numerator of the stored even field `10` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables10_rowBoundCheck (m : Fin 300) :
    storedEvenTables10.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `11`, from `Data/Even/j11.json`. -/
def storedEvenTables11 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j11.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j11.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j11.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j11.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j11.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j11.json") "p"

/-- Every radial numerator of the stored even field `11` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables11_rowBoundCheck (m : Fin 300) :
    storedEvenTables11.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `12`, from `Data/Even/j12.json`. -/
def storedEvenTables12 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j12.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j12.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j12.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j12.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j12.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j12.json") "p"

/-- Every radial numerator of the stored even field `12` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables12_rowBoundCheck (m : Fin 300) :
    storedEvenTables12.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `13`, from `Data/Even/j13.json`. -/
def storedEvenTables13 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j13.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j13.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j13.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j13.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j13.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j13.json") "p"

/-- Every radial numerator of the stored even field `13` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables13_rowBoundCheck (m : Fin 300) :
    storedEvenTables13.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `14`, from `Data/Even/j14.json`. -/
def storedEvenTables14 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j14.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j14.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j14.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j14.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j14.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j14.json") "p"

/-- Every radial numerator of the stored even field `14` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables14_rowBoundCheck (m : Fin 300) :
    storedEvenTables14.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
