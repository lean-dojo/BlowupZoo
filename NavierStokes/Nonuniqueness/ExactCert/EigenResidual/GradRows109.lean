/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows101
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1744 to 1759 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1616 to 1631 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1744` to `gradRows_row1759` (one example): one row each.
* `gradRows_block1744` (one example): the rows `1744` to `1759` together.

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

/-- The node test of the row `j = 1744` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1744 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1744 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1745` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1745 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1745 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1746` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1746 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1746 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1747` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1747 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1747 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1748` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1748 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1748 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1749` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1749 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1749 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1750` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1750 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1750 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1751` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1751 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1751 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1752` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1752 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1752 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1753` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1753 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1753 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1754` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1754 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1754 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1755` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1755 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1755 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1756` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1756 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1756 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1757` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1757 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1757 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1758` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1758 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1758 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1759` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1759 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1759 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1744 ≤ j < 1760` pass. -/
theorem gradRows_block1744 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1744 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 2 := rangeAll_append gradRows_row1744 gradRows_row1745
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 3 := rangeAll_append h1 gradRows_row1746
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 4 := rangeAll_append h2 gradRows_row1747
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 5 := rangeAll_append h3 gradRows_row1748
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 6 := rangeAll_append h4 gradRows_row1749
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 7 := rangeAll_append h5 gradRows_row1750
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 8 := rangeAll_append h6 gradRows_row1751
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 9 := rangeAll_append h7 gradRows_row1752
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 10 := rangeAll_append h8 gradRows_row1753
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 11 := rangeAll_append h9 gradRows_row1754
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 12 := rangeAll_append h10 gradRows_row1755
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 13 := rangeAll_append h11 gradRows_row1756
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 14 := rangeAll_append h12 gradRows_row1757
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 15 := rangeAll_append h13 gradRows_row1758
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1744 16 := rangeAll_append h14 gradRows_row1759
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
