/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows40
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 768 to 783 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
640 to 655 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row768` to `gradRows_row783` (one example): one row each.
* `gradRows_block768` (one example): the rows `768` to `783` together.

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

/-- The node test of the row `j = 768` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row768 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 768 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 769` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row769 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 769 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 770` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row770 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 770 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 771` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row771 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 771 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 772` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row772 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 772 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 773` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row773 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 773 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 774` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row774 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 774 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 775` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row775 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 775 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 776` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row776 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 776 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 777` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row777 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 777 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 778` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row778 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 778 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 779` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row779 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 779 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 780` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row780 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 780 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 781` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row781 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 781 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 782` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row782 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 782 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 783` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row783 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 783 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `768 ≤ j < 784` pass. -/
theorem gradRows_block768 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 768 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 2 := rangeAll_append gradRows_row768 gradRows_row769
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 3 := rangeAll_append h1 gradRows_row770
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 4 := rangeAll_append h2 gradRows_row771
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 5 := rangeAll_append h3 gradRows_row772
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 6 := rangeAll_append h4 gradRows_row773
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 7 := rangeAll_append h5 gradRows_row774
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 8 := rangeAll_append h6 gradRows_row775
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 9 := rangeAll_append h7 gradRows_row776
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 10 := rangeAll_append h8 gradRows_row777
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 11 := rangeAll_append h9 gradRows_row778
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 12 := rangeAll_append h10 gradRows_row779
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 13 := rangeAll_append h11 gradRows_row780
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 14 := rangeAll_append h12 gradRows_row781
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 15 := rangeAll_append h13 gradRows_row782
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      768 16 := rangeAll_append h14 gradRows_row783
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
