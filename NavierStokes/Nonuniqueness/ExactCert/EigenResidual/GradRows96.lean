/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows88
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1536 to 1551 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1408 to 1423 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1536` to `gradRows_row1551` (one example): one row each.
* `gradRows_block1536` (one example): the rows `1536` to `1551` together.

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

/-- The node test of the row `j = 1536` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1536 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1536 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1537` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1537 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1537 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1538` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1538 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1538 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1539` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1539 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1539 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1540` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1540 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1540 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1541` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1541 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1541 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1542` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1542 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1542 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1543` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1543 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1543 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1544` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1544 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1544 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1545` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1545 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1545 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1546` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1546 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1546 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1547` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1547 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1547 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1548` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1548 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1548 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1549` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1549 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1549 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1550` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1550 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1550 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1551` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1551 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1551 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1536 ≤ j < 1552` pass. -/
theorem gradRows_block1536 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1536 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 2 := rangeAll_append gradRows_row1536 gradRows_row1537
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 3 := rangeAll_append h1 gradRows_row1538
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 4 := rangeAll_append h2 gradRows_row1539
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 5 := rangeAll_append h3 gradRows_row1540
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 6 := rangeAll_append h4 gradRows_row1541
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 7 := rangeAll_append h5 gradRows_row1542
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 8 := rangeAll_append h6 gradRows_row1543
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 9 := rangeAll_append h7 gradRows_row1544
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 10 := rangeAll_append h8 gradRows_row1545
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 11 := rangeAll_append h9 gradRows_row1546
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 12 := rangeAll_append h10 gradRows_row1547
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 13 := rangeAll_append h11 gradRows_row1548
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 14 := rangeAll_append h12 gradRows_row1549
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 15 := rangeAll_append h13 gradRows_row1550
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1536 16 := rangeAll_append h14 gradRows_row1551
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
