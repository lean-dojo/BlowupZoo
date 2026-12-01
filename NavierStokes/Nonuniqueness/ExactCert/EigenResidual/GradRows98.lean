/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows90
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1568 to 1583 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1440 to 1455 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1568` to `gradRows_row1583` (one example): one row each.
* `gradRows_block1568` (one example): the rows `1568` to `1583` together.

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

/-- The node test of the row `j = 1568` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1568 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1568 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1569` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1569 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1569 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1570` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1570 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1570 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1571` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1571 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1571 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1572` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1572 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1572 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1573` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1573 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1573 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1574` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1574 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1574 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1575` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1575 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1575 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1576` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1576 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1576 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1577` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1577 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1577 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1578` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1578 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1578 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1579` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1579 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1579 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1580` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1580 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1580 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1581` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1581 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1581 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1582` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1582 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1582 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1583` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1583 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1583 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1568 ≤ j < 1584` pass. -/
theorem gradRows_block1568 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1568 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 2 := rangeAll_append gradRows_row1568 gradRows_row1569
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 3 := rangeAll_append h1 gradRows_row1570
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 4 := rangeAll_append h2 gradRows_row1571
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 5 := rangeAll_append h3 gradRows_row1572
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 6 := rangeAll_append h4 gradRows_row1573
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 7 := rangeAll_append h5 gradRows_row1574
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 8 := rangeAll_append h6 gradRows_row1575
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 9 := rangeAll_append h7 gradRows_row1576
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 10 := rangeAll_append h8 gradRows_row1577
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 11 := rangeAll_append h9 gradRows_row1578
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 12 := rangeAll_append h10 gradRows_row1579
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 13 := rangeAll_append h11 gradRows_row1580
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 14 := rangeAll_append h12 gradRows_row1581
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 15 := rangeAll_append h13 gradRows_row1582
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1568 16 := rangeAll_append h14 gradRows_row1583
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
