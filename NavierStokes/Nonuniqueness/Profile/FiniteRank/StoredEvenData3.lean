/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson

/-!
# Stored even finite-rank fields `15` to `18`

The numerators of the even finite-rank fields `j = 15, …, 18` (boundary set 3), read from
`Computation/FiniteRank/Data/Even/j15.json` to `j18.json` as rows of `150` signed slots of `32`
bits, with the exponents of the dyadic grids recorded in each file. The SHA-256 digests of the files
and of their numerators are in `Data/provenance.json`, which `field-data-modules.py --check`
recomputes from the files. For each field the kernel checks that every radial numerator is at most
`2 ^ 30` and every swirl and pressure numerator at most `2 ^ 28` in absolute value. The module is
written by `Computation/FiniteRank/field-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The stored even field `15`, from `Data/Even/j15.json`. -/
def storedEvenTables15 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j15.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j15.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j15.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j15.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j15.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j15.json") "p"

/-- Every radial numerator of the stored even field `15` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables15_rowBoundCheck (m : Fin 300) :
    storedEvenTables15.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `16`, from `Data/Even/j16.json`. -/
def storedEvenTables16 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j16.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j16.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j16.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j16.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j16.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j16.json") "p"

/-- Every radial numerator of the stored even field `16` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables16_rowBoundCheck (m : Fin 300) :
    storedEvenTables16.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `17`, from `Data/Even/j17.json`. -/
def storedEvenTables17 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j17.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j17.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j17.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j17.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j17.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j17.json") "p"

/-- Every radial numerator of the stored even field `17` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables17_rowBoundCheck (m : Fin 300) :
    storedEvenTables17.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

/-- The stored even field `18`, from `Data/Even/j18.json`. -/
def storedEvenTables18 : StoredTables 32 300 150 where
  radialPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j18.json") "precision.u1"
  swirlPrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j18.json") "precision.u3"
  pressurePrecision :=
    json_data% (include_str "../../Computation/FiniteRank/Data/Even/j18.json") "precision.p"
  radial := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j18.json") "u1"
  swirl := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j18.json") "u3"
  pressure := packed_int_rows% 32 150
    (include_str "../../Computation/FiniteRank/Data/Even/j18.json") "p"

/-- Every radial numerator of the stored even field `18` is at most `2 ^ 30` and every swirl
and pressure numerator at most `2 ^ 28` in absolute value. -/
theorem storedEvenTables18_rowBoundCheck (m : Fin 300) :
    storedEvenTables18.rowBoundCheck 31 29 29 m = true := by
  revert m
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
