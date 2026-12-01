/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows97
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1680 to 1695 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1552 to 1567 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1680` to `gradRows_row1695` (one example): one row each.
* `gradRows_block1680` (one example): the rows `1680` to `1695` together.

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

/-- The node test of the row `j = 1680` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1680 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1680 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1681` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1681 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1681 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1682` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1682 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1682 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1683` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1683 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1683 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1684` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1684 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1684 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1685` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1685 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1685 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1686` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1686 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1686 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1687` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1687 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1687 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1688` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1688 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1688 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1689` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1689 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1689 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1690` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1690 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1690 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1691` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1691 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1691 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1692` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1692 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1692 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1693` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1693 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1693 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1694` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1694 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1694 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1695` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1695 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1695 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1680 ≤ j < 1696` pass. -/
theorem gradRows_block1680 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1680 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 2 := rangeAll_append gradRows_row1680 gradRows_row1681
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 3 := rangeAll_append h1 gradRows_row1682
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 4 := rangeAll_append h2 gradRows_row1683
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 5 := rangeAll_append h3 gradRows_row1684
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 6 := rangeAll_append h4 gradRows_row1685
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 7 := rangeAll_append h5 gradRows_row1686
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 8 := rangeAll_append h6 gradRows_row1687
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 9 := rangeAll_append h7 gradRows_row1688
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 10 := rangeAll_append h8 gradRows_row1689
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 11 := rangeAll_append h9 gradRows_row1690
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 12 := rangeAll_append h10 gradRows_row1691
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 13 := rangeAll_append h11 gradRows_row1692
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 14 := rangeAll_append h12 gradRows_row1693
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 15 := rangeAll_append h13 gradRows_row1694
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1680 16 := rangeAll_append h14 gradRows_row1695
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
