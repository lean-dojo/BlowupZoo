/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows81
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1424 to 1439 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1296 to 1311 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1424` to `gradRows_row1439` (one example): one row each.
* `gradRows_block1424` (one example): the rows `1424` to `1439` together.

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

/-- The node test of the row `j = 1424` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1424 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1424 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1425` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1425 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1425 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1426` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1426 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1426 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1427` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1427 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1427 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1428` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1428 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1428 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1429` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1429 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1429 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1430` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1430 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1430 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1431` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1431 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1431 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1432` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1432 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1432 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1433` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1433 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1433 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1434` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1434 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1434 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1435` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1435 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1435 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1436` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1436 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1436 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1437` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1437 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1437 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1438` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1438 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1438 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1439` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1439 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1439 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1424 ≤ j < 1440` pass. -/
theorem gradRows_block1424 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1424 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 2 := rangeAll_append gradRows_row1424 gradRows_row1425
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 3 := rangeAll_append h1 gradRows_row1426
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 4 := rangeAll_append h2 gradRows_row1427
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 5 := rangeAll_append h3 gradRows_row1428
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 6 := rangeAll_append h4 gradRows_row1429
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 7 := rangeAll_append h5 gradRows_row1430
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 8 := rangeAll_append h6 gradRows_row1431
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 9 := rangeAll_append h7 gradRows_row1432
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 10 := rangeAll_append h8 gradRows_row1433
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 11 := rangeAll_append h9 gradRows_row1434
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 12 := rangeAll_append h10 gradRows_row1435
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 13 := rangeAll_append h11 gradRows_row1436
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 14 := rangeAll_append h12 gradRows_row1437
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 15 := rangeAll_append h13 gradRows_row1438
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1424 16 := rangeAll_append h14 gradRows_row1439
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
