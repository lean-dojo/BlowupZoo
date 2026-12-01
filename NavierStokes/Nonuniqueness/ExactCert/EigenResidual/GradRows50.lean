/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows42
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 800 to 815 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
672 to 687 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row800` to `gradRows_row815` (one example): one row each.
* `gradRows_block800` (one example): the rows `800` to `815` together.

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

/-- The node test of the row `j = 800` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row800 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 800 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 801` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row801 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 801 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 802` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row802 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 802 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 803` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row803 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 803 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 804` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row804 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 804 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 805` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row805 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 805 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 806` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row806 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 806 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 807` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row807 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 807 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 808` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row808 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 808 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 809` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row809 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 809 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 810` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row810 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 810 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 811` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row811 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 811 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 812` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row812 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 812 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 813` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row813 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 813 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 814` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row814 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 814 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 815` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row815 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 815 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `800 ≤ j < 816` pass. -/
theorem gradRows_block800 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 800 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 2 := rangeAll_append gradRows_row800 gradRows_row801
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 3 := rangeAll_append h1 gradRows_row802
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 4 := rangeAll_append h2 gradRows_row803
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 5 := rangeAll_append h3 gradRows_row804
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 6 := rangeAll_append h4 gradRows_row805
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 7 := rangeAll_append h5 gradRows_row806
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 8 := rangeAll_append h6 gradRows_row807
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 9 := rangeAll_append h7 gradRows_row808
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 10 := rangeAll_append h8 gradRows_row809
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 11 := rangeAll_append h9 gradRows_row810
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 12 := rangeAll_append h10 gradRows_row811
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 13 := rangeAll_append h11 gradRows_row812
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 14 := rangeAll_append h12 gradRows_row813
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 15 := rangeAll_append h13 gradRows_row814
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      800 16 := rangeAll_append h14 gradRows_row815
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
