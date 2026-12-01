/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows104
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1792 to 1807 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1664 to 1679 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1792` to `gradRows_row1807` (one example): one row each.
* `gradRows_block1792` (one example): the rows `1792` to `1807` together.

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

/-- The node test of the row `j = 1792` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1792 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1792 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1793` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1793 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1793 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1794` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1794 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1794 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1795` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1795 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1795 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1796` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1796 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1796 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1797` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1797 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1797 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1798` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1798 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1798 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1799` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1799 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1799 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1800` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1800 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1800 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1801` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1801 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1801 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1802` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1802 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1802 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1803` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1803 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1803 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1804` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1804 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1804 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1805` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1805 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1805 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1806` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1806 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1806 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1807` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1807 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1807 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1792 ≤ j < 1808` pass. -/
theorem gradRows_block1792 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1792 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 2 := rangeAll_append gradRows_row1792 gradRows_row1793
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 3 := rangeAll_append h1 gradRows_row1794
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 4 := rangeAll_append h2 gradRows_row1795
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 5 := rangeAll_append h3 gradRows_row1796
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 6 := rangeAll_append h4 gradRows_row1797
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 7 := rangeAll_append h5 gradRows_row1798
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 8 := rangeAll_append h6 gradRows_row1799
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 9 := rangeAll_append h7 gradRows_row1800
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 10 := rangeAll_append h8 gradRows_row1801
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 11 := rangeAll_append h9 gradRows_row1802
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 12 := rangeAll_append h10 gradRows_row1803
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 13 := rangeAll_append h11 gradRows_row1804
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 14 := rangeAll_append h12 gradRows_row1805
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 15 := rangeAll_append h13 gradRows_row1806
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1792 16 := rangeAll_append h14 gradRows_row1807
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
