/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows58
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1056 to 1071 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
928 to 943 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1056` to `gradRows_row1071` (one example): one row each.
* `gradRows_block1056` (one example): the rows `1056` to `1071` together.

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

/-- The node test of the row `j = 1056` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1056 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1056 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1057` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1057 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1057 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1058` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1058 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1058 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1059` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1059 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1059 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1060` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1060 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1060 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1061` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1061 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1061 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1062` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1062 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1062 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1063` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1063 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1063 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1064` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1064 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1064 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1065` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1065 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1065 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1066` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1066 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1066 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1067` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1067 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1067 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1068` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1068 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1068 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1069` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1069 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1069 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1070` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1070 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1070 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1071` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1071 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1071 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1056 ≤ j < 1072` pass. -/
theorem gradRows_block1056 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1056 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 2 := rangeAll_append gradRows_row1056 gradRows_row1057
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 3 := rangeAll_append h1 gradRows_row1058
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 4 := rangeAll_append h2 gradRows_row1059
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 5 := rangeAll_append h3 gradRows_row1060
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 6 := rangeAll_append h4 gradRows_row1061
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 7 := rangeAll_append h5 gradRows_row1062
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 8 := rangeAll_append h6 gradRows_row1063
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 9 := rangeAll_append h7 gradRows_row1064
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 10 := rangeAll_append h8 gradRows_row1065
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 11 := rangeAll_append h9 gradRows_row1066
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 12 := rangeAll_append h10 gradRows_row1067
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 13 := rangeAll_append h11 gradRows_row1068
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 14 := rangeAll_append h12 gradRows_row1069
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 15 := rangeAll_append h13 gradRows_row1070
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1056 16 := rangeAll_append h14 gradRows_row1071
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
