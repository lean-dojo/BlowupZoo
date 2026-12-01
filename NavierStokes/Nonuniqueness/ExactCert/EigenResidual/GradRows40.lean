/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows32
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 640 to 655 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
512 to 527 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row640` to `gradRows_row655` (one example): one row each.
* `gradRows_block640` (one example): the rows `640` to `655` together.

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

/-- The node test of the row `j = 640` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row640 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 640 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 641` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row641 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 641 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 642` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row642 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 642 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 643` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row643 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 643 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 644` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row644 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 644 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 645` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row645 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 645 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 646` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row646 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 646 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 647` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row647 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 647 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 648` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row648 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 648 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 649` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row649 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 649 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 650` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row650 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 650 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 651` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row651 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 651 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 652` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row652 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 652 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 653` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row653 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 653 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 654` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row654 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 654 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 655` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row655 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 655 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `640 ≤ j < 656` pass. -/
theorem gradRows_block640 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 640 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 2 := rangeAll_append gradRows_row640 gradRows_row641
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 3 := rangeAll_append h1 gradRows_row642
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 4 := rangeAll_append h2 gradRows_row643
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 5 := rangeAll_append h3 gradRows_row644
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 6 := rangeAll_append h4 gradRows_row645
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 7 := rangeAll_append h5 gradRows_row646
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 8 := rangeAll_append h6 gradRows_row647
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 9 := rangeAll_append h7 gradRows_row648
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 10 := rangeAll_append h8 gradRows_row649
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 11 := rangeAll_append h9 gradRows_row650
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 12 := rangeAll_append h10 gradRows_row651
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 13 := rangeAll_append h11 gradRows_row652
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 14 := rangeAll_append h12 gradRows_row653
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 15 := rangeAll_append h13 gradRows_row654
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      640 16 := rangeAll_append h14 gradRows_row655
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
