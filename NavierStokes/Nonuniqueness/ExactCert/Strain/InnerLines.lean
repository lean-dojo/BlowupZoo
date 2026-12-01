/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.Exact.Compensation.ArctanCheck

/-!
# The places of the lines of the tests of (4.71) inside the ball

## Motivation

The tests of the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) inside the ball
use the lines `tan β = I / 5632` of the mesh of the compensation matrix, with a stored
coordinate `ρ` for the place `arctan(I / 5632) · 2820 / π` of a line in the mesh of `G`. Are
the stored coordinates right?

## The idea

`lineCheck` encloses the place of a line with FloatLib's interval evaluator and compares the
enclosure with `ρ / 2^64`. The kernel runs it for the 1515 lines of the 28 bands, band by
band. A second check says that the lines of every row are lines of its band.

## Main results

* `lines_ok` (one example, the November data): the check
  `lineCheck 5632 1410 64 (bandLine k i) (bandHint k i)` passes for every band `k < 28` and
  every line `i < bandCount k`. No hypothesis.
* `rowLines_ok` (one example, all rows `j < 869`): the lines
  `rowFirst j, …, rowFirst j + rowCount j - 1` of the row `j` are among the
  `bandCount (j / 32)` lines of its band. No hypothesis.

## Relations

`lineCheck` and `abs_arctan_sub_le_of_lineCheck` (`Compensation/ArctanCheck.lean`), the lines
`bandLine`, `bandHint`, `bandCount`, `rowFirst`, `rowCount` of `Strain/InnerNodes.lean`,
`natAll_spec` (SymLean). `place_of_lineCheck` (`Strain/InnerNumbers.lean`) turns a passing
check into the place of the line, and `Strain/InnerFinal.lean` uses both results.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-strain-inner.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.Compensation

/-- The places of the 27 lines of the band `0`. -/
theorem lines00 : natAll 27 (fun i ↦ lineCheck 5632 1410 64 (bandLine 0 i) (bandHint 0 i)) =
    true := by
  cega

/-- The places of the 27 lines of the band `1`. -/
theorem lines01 : natAll 27 (fun i ↦ lineCheck 5632 1410 64 (bandLine 1 i) (bandHint 1 i)) =
    true := by
  cega

/-- The places of the 27 lines of the band `2`. -/
theorem lines02 : natAll 27 (fun i ↦ lineCheck 5632 1410 64 (bandLine 2 i) (bandHint 2 i)) =
    true := by
  cega

/-- The places of the 28 lines of the band `3`. -/
theorem lines03 : natAll 28 (fun i ↦ lineCheck 5632 1410 64 (bandLine 3 i) (bandHint 3 i)) =
    true := by
  cega

/-- The places of the 27 lines of the band `4`. -/
theorem lines04 : natAll 27 (fun i ↦ lineCheck 5632 1410 64 (bandLine 4 i) (bandHint 4 i)) =
    true := by
  cega

/-- The places of the 28 lines of the band `5`. -/
theorem lines05 : natAll 28 (fun i ↦ lineCheck 5632 1410 64 (bandLine 5 i) (bandHint 5 i)) =
    true := by
  cega

/-- The places of the 29 lines of the band `6`. -/
theorem lines06 : natAll 29 (fun i ↦ lineCheck 5632 1410 64 (bandLine 6 i) (bandHint 6 i)) =
    true := by
  cega

/-- The places of the 29 lines of the band `7`. -/
theorem lines07 : natAll 29 (fun i ↦ lineCheck 5632 1410 64 (bandLine 7 i) (bandHint 7 i)) =
    true := by
  cega

/-- The places of the 29 lines of the band `8`. -/
theorem lines08 : natAll 29 (fun i ↦ lineCheck 5632 1410 64 (bandLine 8 i) (bandHint 8 i)) =
    true := by
  cega

/-- The places of the 31 lines of the band `9`. -/
theorem lines09 : natAll 31 (fun i ↦ lineCheck 5632 1410 64 (bandLine 9 i) (bandHint 9 i)) =
    true := by
  cega

/-- The places of the 31 lines of the band `10`. -/
theorem lines10 : natAll 31 (fun i ↦ lineCheck 5632 1410 64 (bandLine 10 i) (bandHint 10 i)) =
    true := by
  cega

/-- The places of the 31 lines of the band `11`. -/
theorem lines11 : natAll 31 (fun i ↦ lineCheck 5632 1410 64 (bandLine 11 i) (bandHint 11 i)) =
    true := by
  cega

/-- The places of the 33 lines of the band `12`. -/
theorem lines12 : natAll 33 (fun i ↦ lineCheck 5632 1410 64 (bandLine 12 i) (bandHint 12 i)) =
    true := by
  cega

/-- The places of the 34 lines of the band `13`. -/
theorem lines13 : natAll 34 (fun i ↦ lineCheck 5632 1410 64 (bandLine 13 i) (bandHint 13 i)) =
    true := by
  cega

/-- The places of the 46 lines of the band `14`. -/
theorem lines14 : natAll 46 (fun i ↦ lineCheck 5632 1410 64 (bandLine 14 i) (bandHint 14 i)) =
    true := by
  cega

/-- The places of the 37 lines of the band `15`. -/
theorem lines15 : natAll 37 (fun i ↦ lineCheck 5632 1410 64 (bandLine 15 i) (bandHint 15 i)) =
    true := by
  cega

/-- The places of the 43 lines of the band `16`. -/
theorem lines16 : natAll 43 (fun i ↦ lineCheck 5632 1410 64 (bandLine 16 i) (bandHint 16 i)) =
    true := by
  cega

/-- The places of the 53 lines of the band `17`. -/
theorem lines17 : natAll 53 (fun i ↦ lineCheck 5632 1410 64 (bandLine 17 i) (bandHint 17 i)) =
    true := by
  cega

/-- The places of the 82 lines of the band `18`. -/
theorem lines18 : natAll 82 (fun i ↦ lineCheck 5632 1410 64 (bandLine 18 i) (bandHint 18 i)) =
    true := by
  cega

/-- The places of the 87 lines of the band `19`. -/
theorem lines19 : natAll 87 (fun i ↦ lineCheck 5632 1410 64 (bandLine 19 i) (bandHint 19 i)) =
    true := by
  cega

/-- The places of the 183 lines of the band `20`. -/
theorem lines20 : natAll 183 (fun i ↦ lineCheck 5632 1410 64 (bandLine 20 i) (bandHint 20 i)) =
    true := by
  cega

/-- The places of the 98 lines of the band `21`. -/
theorem lines21 : natAll 98 (fun i ↦ lineCheck 5632 1410 64 (bandLine 21 i) (bandHint 21 i)) =
    true := by
  cega

/-- The places of the 106 lines of the band `22`. -/
theorem lines22 : natAll 106 (fun i ↦ lineCheck 5632 1410 64 (bandLine 22 i) (bandHint 22 i)) =
    true := by
  cega

/-- The places of the 77 lines of the band `23`. -/
theorem lines23 : natAll 77 (fun i ↦ lineCheck 5632 1410 64 (bandLine 23 i) (bandHint 23 i)) =
    true := by
  cega

/-- The places of the 83 lines of the band `24`. -/
theorem lines24 : natAll 83 (fun i ↦ lineCheck 5632 1410 64 (bandLine 24 i) (bandHint 24 i)) =
    true := by
  cega

/-- The places of the 91 lines of the band `25`. -/
theorem lines25 : natAll 91 (fun i ↦ lineCheck 5632 1410 64 (bandLine 25 i) (bandHint 25 i)) =
    true := by
  cega

/-- The places of the 99 lines of the band `26`. -/
theorem lines26 : natAll 99 (fun i ↦ lineCheck 5632 1410 64 (bandLine 26 i) (bandHint 26 i)) =
    true := by
  cega

/-- The places of the 19 lines of the band `27`. -/
theorem lines27 : natAll 19 (fun i ↦ lineCheck 5632 1410 64 (bandLine 27 i) (bandHint 27 i)) =
    true := by
  cega

/-- **The places of all lines**: the check of the line number `i` of the band `k` passes. -/
theorem lines_ok {k i : ℕ} (hk : k < 28) (hi : i < bandCount k) :
    lineCheck 5632 1410 64 (bandLine k i) (bandHint k i) = true := by
  interval_cases k
  · exact natAll_spec lines00 hi
  · exact natAll_spec lines01 hi
  · exact natAll_spec lines02 hi
  · exact natAll_spec lines03 hi
  · exact natAll_spec lines04 hi
  · exact natAll_spec lines05 hi
  · exact natAll_spec lines06 hi
  · exact natAll_spec lines07 hi
  · exact natAll_spec lines08 hi
  · exact natAll_spec lines09 hi
  · exact natAll_spec lines10 hi
  · exact natAll_spec lines11 hi
  · exact natAll_spec lines12 hi
  · exact natAll_spec lines13 hi
  · exact natAll_spec lines14 hi
  · exact natAll_spec lines15 hi
  · exact natAll_spec lines16 hi
  · exact natAll_spec lines17 hi
  · exact natAll_spec lines18 hi
  · exact natAll_spec lines19 hi
  · exact natAll_spec lines20 hi
  · exact natAll_spec lines21 hi
  · exact natAll_spec lines22 hi
  · exact natAll_spec lines23 hi
  · exact natAll_spec lines24 hi
  · exact natAll_spec lines25 hi
  · exact natAll_spec lines26 hi
  · exact natAll_spec lines27 hi

/-- The lines of a row are lines of its band, as a test of all rows. -/
theorem rowLines_test : natAll 869
    (fun j ↦ Nat.ble (Nat.add (rowFirst j) (rowCount j)) (bandCount (Nat.div j 32))) = true := by
  cega

/-- **The lines of a row are lines of its band**: `rowFirst j + rowCount j ≤ bandCount (j / 32)`
for `j < 869`. -/
theorem rowLines_ok {j : ℕ} (hj : j < 869) : rowFirst j + rowCount j ≤ bandCount (j / 32) :=
  Nat.le_of_ble_eq_true (natAll_spec rowLines_test hj)

end NavierStokes.Nonuniqueness.Exact.November.Strain
