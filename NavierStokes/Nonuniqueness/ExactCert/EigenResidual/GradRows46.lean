/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows38
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 736 to 751 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
608 to 623 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row736` to `gradRows_row751` (one example): one row each.
* `gradRows_block736` (one example): the rows `736` to `751` together.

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

/-- The node test of the row `j = 736` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row736 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 736 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 737` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row737 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 737 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 738` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row738 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 738 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 739` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row739 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 739 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 740` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row740 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 740 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 741` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row741 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 741 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 742` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row742 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 742 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 743` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row743 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 743 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 744` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row744 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 744 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 745` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row745 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 745 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 746` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row746 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 746 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 747` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row747 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 747 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 748` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row748 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 748 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 749` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row749 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 749 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 750` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row750 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 750 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 751` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row751 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 751 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `736 ≤ j < 752` pass. -/
theorem gradRows_block736 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 736 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 2 := rangeAll_append gradRows_row736 gradRows_row737
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 3 := rangeAll_append h1 gradRows_row738
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 4 := rangeAll_append h2 gradRows_row739
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 5 := rangeAll_append h3 gradRows_row740
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 6 := rangeAll_append h4 gradRows_row741
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 7 := rangeAll_append h5 gradRows_row742
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 8 := rangeAll_append h6 gradRows_row743
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 9 := rangeAll_append h7 gradRows_row744
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 10 := rangeAll_append h8 gradRows_row745
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 11 := rangeAll_append h9 gradRows_row746
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 12 := rangeAll_append h10 gradRows_row747
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 13 := rangeAll_append h11 gradRows_row748
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 14 := rangeAll_append h12 gradRows_row749
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 15 := rangeAll_append h13 gradRows_row750
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      736 16 := rangeAll_append h14 gradRows_row751
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
