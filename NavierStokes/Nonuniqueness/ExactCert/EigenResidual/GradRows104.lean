/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows96
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1664 to 1679 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1536 to 1551 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1664` to `gradRows_row1679` (one example): one row each.
* `gradRows_block1664` (one example): the rows `1664` to `1679` together.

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

/-- The node test of the row `j = 1664` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1664 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1664 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1665` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1665 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1665 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1666` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1666 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1666 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1667` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1667 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1667 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1668` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1668 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1668 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1669` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1669 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1669 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1670` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1670 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1670 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1671` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1671 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1671 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1672` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1672 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1672 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1673` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1673 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1673 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1674` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1674 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1674 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1675` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1675 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1675 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1676` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1676 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1676 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1677` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1677 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1677 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1678` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1678 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1678 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1679` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1679 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1679 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1664 ≤ j < 1680` pass. -/
theorem gradRows_block1664 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1664 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 2 := rangeAll_append gradRows_row1664 gradRows_row1665
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 3 := rangeAll_append h1 gradRows_row1666
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 4 := rangeAll_append h2 gradRows_row1667
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 5 := rangeAll_append h3 gradRows_row1668
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 6 := rangeAll_append h4 gradRows_row1669
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 7 := rangeAll_append h5 gradRows_row1670
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 8 := rangeAll_append h6 gradRows_row1671
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 9 := rangeAll_append h7 gradRows_row1672
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 10 := rangeAll_append h8 gradRows_row1673
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 11 := rangeAll_append h9 gradRows_row1674
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 12 := rangeAll_append h10 gradRows_row1675
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 13 := rangeAll_append h11 gradRows_row1676
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 14 := rangeAll_append h12 gradRows_row1677
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 15 := rangeAll_append h13 gradRows_row1678
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1664 16 := rangeAll_append h14 gradRows_row1679
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
