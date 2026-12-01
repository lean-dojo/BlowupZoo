/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows94
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1632 to 1647 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1504 to 1519 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1632` to `gradRows_row1647` (one example): one row each.
* `gradRows_block1632` (one example): the rows `1632` to `1647` together.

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

/-- The node test of the row `j = 1632` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1632 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1632 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1633` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1633 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1633 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1634` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1634 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1634 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1635` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1635 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1635 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1636` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1636 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1636 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1637` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1637 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1637 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1638` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1638 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1638 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1639` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1639 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1639 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1640` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1640 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1640 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1641` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1641 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1641 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1642` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1642 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1642 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1643` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1643 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1643 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1644` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1644 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1644 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1645` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1645 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1645 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1646` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1646 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1646 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1647` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1647 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1647 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1632 ≤ j < 1648` pass. -/
theorem gradRows_block1632 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1632 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 2 := rangeAll_append gradRows_row1632 gradRows_row1633
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 3 := rangeAll_append h1 gradRows_row1634
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 4 := rangeAll_append h2 gradRows_row1635
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 5 := rangeAll_append h3 gradRows_row1636
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 6 := rangeAll_append h4 gradRows_row1637
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 7 := rangeAll_append h5 gradRows_row1638
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 8 := rangeAll_append h6 gradRows_row1639
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 9 := rangeAll_append h7 gradRows_row1640
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 10 := rangeAll_append h8 gradRows_row1641
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 11 := rangeAll_append h9 gradRows_row1642
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 12 := rangeAll_append h10 gradRows_row1643
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 13 := rangeAll_append h11 gradRows_row1644
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 14 := rangeAll_append h12 gradRows_row1645
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 15 := rangeAll_append h13 gradRows_row1646
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1632 16 := rangeAll_append h14 gradRows_row1647
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
