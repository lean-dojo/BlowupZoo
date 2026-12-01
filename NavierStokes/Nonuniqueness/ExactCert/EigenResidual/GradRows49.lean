/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows41
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 784 to 799 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
656 to 671 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row784` to `gradRows_row799` (one example): one row each.
* `gradRows_block784` (one example): the rows `784` to `799` together.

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

/-- The node test of the row `j = 784` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row784 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 784 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 785` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row785 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 785 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 786` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row786 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 786 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 787` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row787 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 787 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 788` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row788 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 788 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 789` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row789 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 789 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 790` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row790 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 790 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 791` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row791 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 791 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 792` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row792 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 792 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 793` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row793 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 793 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 794` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row794 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 794 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 795` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row795 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 795 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 796` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row796 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 796 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 797` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row797 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 797 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 798` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row798 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 798 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 799` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row799 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 799 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `784 ≤ j < 800` pass. -/
theorem gradRows_block784 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 784 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 2 := rangeAll_append gradRows_row784 gradRows_row785
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 3 := rangeAll_append h1 gradRows_row786
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 4 := rangeAll_append h2 gradRows_row787
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 5 := rangeAll_append h3 gradRows_row788
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 6 := rangeAll_append h4 gradRows_row789
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 7 := rangeAll_append h5 gradRows_row790
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 8 := rangeAll_append h6 gradRows_row791
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 9 := rangeAll_append h7 gradRows_row792
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 10 := rangeAll_append h8 gradRows_row793
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 11 := rangeAll_append h9 gradRows_row794
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 12 := rangeAll_append h10 gradRows_row795
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 13 := rangeAll_append h11 gradRows_row796
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 14 := rangeAll_append h12 gradRows_row797
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 15 := rangeAll_append h13 gradRows_row798
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      784 16 := rangeAll_append h14 gradRows_row799
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
