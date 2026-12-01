/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows31
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 624 to 639 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
496 to 511 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row624` to `gradRows_row639` (one example): one row each.
* `gradRows_block624` (one example): the rows `624` to `639` together.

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

/-- The node test of the row `j = 624` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row624 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 624 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 625` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row625 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 625 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 626` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row626 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 626 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 627` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row627 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 627 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 628` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row628 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 628 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 629` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row629 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 629 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 630` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row630 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 630 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 631` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row631 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 631 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 632` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row632 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 632 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 633` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row633 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 633 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 634` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row634 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 634 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 635` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row635 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 635 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 636` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row636 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 636 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 637` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row637 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 637 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 638` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row638 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 638 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 639` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row639 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 639 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `624 ≤ j < 640` pass. -/
theorem gradRows_block624 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 624 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 2 := rangeAll_append gradRows_row624 gradRows_row625
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 3 := rangeAll_append h1 gradRows_row626
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 4 := rangeAll_append h2 gradRows_row627
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 5 := rangeAll_append h3 gradRows_row628
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 6 := rangeAll_append h4 gradRows_row629
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 7 := rangeAll_append h5 gradRows_row630
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 8 := rangeAll_append h6 gradRows_row631
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 9 := rangeAll_append h7 gradRows_row632
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 10 := rangeAll_append h8 gradRows_row633
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 11 := rangeAll_append h9 gradRows_row634
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 12 := rangeAll_append h10 gradRows_row635
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 13 := rangeAll_append h11 gradRows_row636
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 14 := rangeAll_append h12 gradRows_row637
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 15 := rangeAll_append h13 gradRows_row638
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      624 16 := rangeAll_append h14 gradRows_row639
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
