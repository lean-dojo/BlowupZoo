/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows57
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1040 to 1055 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
912 to 927 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1040` to `gradRows_row1055` (one example): one row each.
* `gradRows_block1040` (one example): the rows `1040` to `1055` together.

## Relations

The test is `gradRowCheckAt` of `EigenResidual.GradProgram`. The row checks of (4.66) and the node
tests of (4.68) have the same form of modules (`Rows*`, `SupRows*`). `EigenResidual.GradRows` joins
the blocks, and `EigenResidual.GradNode` says what a passing test gives.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The node test of the row `j = 1040` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1040 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1040 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1041` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1041 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1041 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1042` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1042 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1042 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1043` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1043 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1043 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1044` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1044 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1044 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1045` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1045 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1045 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1046` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1046 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1046 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1047` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1047 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1047 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1048` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1048 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1048 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1049` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1049 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1049 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1050` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1050 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1050 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1051` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1051 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1051 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1052` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1052 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1052 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1053` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1053 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1053 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1054` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1054 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1054 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1055` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1055 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1055 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1040 ≤ j < 1056` pass. -/
theorem gradRows_block1040 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1040 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 2 := rangeAll_append gradRows_row1040 gradRows_row1041
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 3 := rangeAll_append h1 gradRows_row1042
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 4 := rangeAll_append h2 gradRows_row1043
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 5 := rangeAll_append h3 gradRows_row1044
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 6 := rangeAll_append h4 gradRows_row1045
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 7 := rangeAll_append h5 gradRows_row1046
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 8 := rangeAll_append h6 gradRows_row1047
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 9 := rangeAll_append h7 gradRows_row1048
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 10 := rangeAll_append h8 gradRows_row1049
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 11 := rangeAll_append h9 gradRows_row1050
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 12 := rangeAll_append h10 gradRows_row1051
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 13 := rangeAll_append h11 gradRows_row1052
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 14 := rangeAll_append h12 gradRows_row1053
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 15 := rangeAll_append h13 gradRows_row1054
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1040 16 := rangeAll_append h14 gradRows_row1055
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
