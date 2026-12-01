/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows87
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1520 to 1535 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1392 to 1407 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1520` to `gradRows_row1535` (one example): one row each.
* `gradRows_block1520` (one example): the rows `1520` to `1535` together.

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

/-- The node test of the row `j = 1520` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1520 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1520 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1521` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1521 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1521 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1522` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1522 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1522 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1523` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1523 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1523 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1524` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1524 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1524 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1525` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1525 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1525 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1526` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1526 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1526 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1527` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1527 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1527 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1528` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1528 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1528 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1529` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1529 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1529 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1530` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1530 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1530 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1531` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1531 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1531 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1532` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1532 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1532 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1533` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1533 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1533 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1534` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1534 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1534 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1535` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1535 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1535 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1520 ≤ j < 1536` pass. -/
theorem gradRows_block1520 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1520 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 2 := rangeAll_append gradRows_row1520 gradRows_row1521
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 3 := rangeAll_append h1 gradRows_row1522
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 4 := rangeAll_append h2 gradRows_row1523
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 5 := rangeAll_append h3 gradRows_row1524
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 6 := rangeAll_append h4 gradRows_row1525
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 7 := rangeAll_append h5 gradRows_row1526
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 8 := rangeAll_append h6 gradRows_row1527
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 9 := rangeAll_append h7 gradRows_row1528
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 10 := rangeAll_append h8 gradRows_row1529
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 11 := rangeAll_append h9 gradRows_row1530
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 12 := rangeAll_append h10 gradRows_row1531
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 13 := rangeAll_append h11 gradRows_row1532
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 14 := rangeAll_append h12 gradRows_row1533
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 15 := rangeAll_append h13 gradRows_row1534
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1520 16 := rangeAll_append h14 gradRows_row1535
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
