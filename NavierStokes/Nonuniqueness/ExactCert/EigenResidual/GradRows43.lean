/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows35
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 688 to 703 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
560 to 575 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row688` to `gradRows_row703` (one example): one row each.
* `gradRows_block688` (one example): the rows `688` to `703` together.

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

/-- The node test of the row `j = 688` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row688 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 688 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 689` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row689 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 689 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 690` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row690 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 690 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 691` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row691 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 691 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 692` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row692 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 692 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 693` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row693 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 693 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 694` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row694 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 694 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 695` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row695 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 695 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 696` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row696 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 696 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 697` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row697 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 697 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 698` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row698 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 698 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 699` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row699 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 699 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 700` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row700 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 700 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 701` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row701 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 701 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 702` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row702 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 702 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 703` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row703 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 703 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `688 ≤ j < 704` pass. -/
theorem gradRows_block688 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 688 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 2 := rangeAll_append gradRows_row688 gradRows_row689
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 3 := rangeAll_append h1 gradRows_row690
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 4 := rangeAll_append h2 gradRows_row691
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 5 := rangeAll_append h3 gradRows_row692
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 6 := rangeAll_append h4 gradRows_row693
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 7 := rangeAll_append h5 gradRows_row694
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 8 := rangeAll_append h6 gradRows_row695
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 9 := rangeAll_append h7 gradRows_row696
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 10 := rangeAll_append h8 gradRows_row697
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 11 := rangeAll_append h9 gradRows_row698
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 12 := rangeAll_append h10 gradRows_row699
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 13 := rangeAll_append h11 gradRows_row700
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 14 := rangeAll_append h12 gradRows_row701
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 15 := rangeAll_append h13 gradRows_row702
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      688 16 := rangeAll_append h14 gradRows_row703
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
