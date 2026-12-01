/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows33
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 656 to 671 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
528 to 543 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row656` to `gradRows_row671` (one example): one row each.
* `gradRows_block656` (one example): the rows `656` to `671` together.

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

/-- The node test of the row `j = 656` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row656 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 656 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 657` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row657 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 657 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 658` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row658 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 658 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 659` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row659 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 659 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 660` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row660 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 660 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 661` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row661 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 661 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 662` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row662 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 662 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 663` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row663 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 663 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 664` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row664 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 664 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 665` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row665 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 665 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 666` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row666 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 666 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 667` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row667 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 667 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 668` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row668 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 668 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 669` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row669 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 669 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 670` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row670 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 670 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 671` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row671 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 671 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `656 ≤ j < 672` pass. -/
theorem gradRows_block656 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 656 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 2 := rangeAll_append gradRows_row656 gradRows_row657
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 3 := rangeAll_append h1 gradRows_row658
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 4 := rangeAll_append h2 gradRows_row659
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 5 := rangeAll_append h3 gradRows_row660
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 6 := rangeAll_append h4 gradRows_row661
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 7 := rangeAll_append h5 gradRows_row662
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 8 := rangeAll_append h6 gradRows_row663
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 9 := rangeAll_append h7 gradRows_row664
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 10 := rangeAll_append h8 gradRows_row665
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 11 := rangeAll_append h9 gradRows_row666
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 12 := rangeAll_append h10 gradRows_row667
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 13 := rangeAll_append h11 gradRows_row668
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 14 := rangeAll_append h12 gradRows_row669
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 15 := rangeAll_append h13 gradRows_row670
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      656 16 := rangeAll_append h14 gradRows_row671
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
