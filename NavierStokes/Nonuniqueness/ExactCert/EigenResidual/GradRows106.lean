/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows98
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1696 to 1711 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1568 to 1583 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1696` to `gradRows_row1711` (one example): one row each.
* `gradRows_block1696` (one example): the rows `1696` to `1711` together.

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

/-- The node test of the row `j = 1696` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1696 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1696 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1697` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1697 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1697 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1698` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1698 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1698 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1699` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1699 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1699 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1700` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1700 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1700 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1701` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1701 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1701 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1702` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1702 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1702 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1703` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1703 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1703 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1704` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1704 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1704 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1705` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1705 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1705 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1706` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1706 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1706 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1707` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1707 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1707 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1708` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1708 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1708 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1709` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1709 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1709 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1710` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1710 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1710 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1711` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1711 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1711 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1696 ≤ j < 1712` pass. -/
theorem gradRows_block1696 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1696 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 2 := rangeAll_append gradRows_row1696 gradRows_row1697
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 3 := rangeAll_append h1 gradRows_row1698
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 4 := rangeAll_append h2 gradRows_row1699
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 5 := rangeAll_append h3 gradRows_row1700
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 6 := rangeAll_append h4 gradRows_row1701
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 7 := rangeAll_append h5 gradRows_row1702
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 8 := rangeAll_append h6 gradRows_row1703
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 9 := rangeAll_append h7 gradRows_row1704
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 10 := rangeAll_append h8 gradRows_row1705
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 11 := rangeAll_append h9 gradRows_row1706
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 12 := rangeAll_append h10 gradRows_row1707
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 13 := rangeAll_append h11 gradRows_row1708
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 14 := rangeAll_append h12 gradRows_row1709
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 15 := rangeAll_append h13 gradRows_row1710
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1696 16 := rangeAll_append h14 gradRows_row1711
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
