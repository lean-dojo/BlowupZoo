/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows84
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1472 to 1487 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1344 to 1359 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1472` to `gradRows_row1487` (one example): one row each.
* `gradRows_block1472` (one example): the rows `1472` to `1487` together.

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

/-- The node test of the row `j = 1472` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1472 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1472 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1473` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1473 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1473 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1474` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1474 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1474 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1475` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1475 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1475 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1476` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1476 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1476 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1477` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1477 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1477 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1478` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1478 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1478 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1479` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1479 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1479 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1480` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1480 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1480 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1481` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1481 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1481 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1482` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1482 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1482 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1483` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1483 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1483 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1484` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1484 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1484 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1485` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1485 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1485 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1486` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1486 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1486 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1487` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1487 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1487 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1472 ≤ j < 1488` pass. -/
theorem gradRows_block1472 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1472 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 2 := rangeAll_append gradRows_row1472 gradRows_row1473
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 3 := rangeAll_append h1 gradRows_row1474
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 4 := rangeAll_append h2 gradRows_row1475
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 5 := rangeAll_append h3 gradRows_row1476
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 6 := rangeAll_append h4 gradRows_row1477
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 7 := rangeAll_append h5 gradRows_row1478
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 8 := rangeAll_append h6 gradRows_row1479
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 9 := rangeAll_append h7 gradRows_row1480
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 10 := rangeAll_append h8 gradRows_row1481
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 11 := rangeAll_append h9 gradRows_row1482
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 12 := rangeAll_append h10 gradRows_row1483
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 13 := rangeAll_append h11 gradRows_row1484
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 14 := rangeAll_append h12 gradRows_row1485
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 15 := rangeAll_append h13 gradRows_row1486
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1472 16 := rangeAll_append h14 gradRows_row1487
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
