/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows48
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 896 to 911 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
768 to 783 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row896` to `gradRows_row911` (one example): one row each.
* `gradRows_block896` (one example): the rows `896` to `911` together.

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

/-- The node test of the row `j = 896` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row896 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 896 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 897` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row897 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 897 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 898` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row898 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 898 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 899` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row899 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 899 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 900` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row900 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 900 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 901` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row901 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 901 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 902` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row902 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 902 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 903` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row903 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 903 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 904` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row904 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 904 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 905` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row905 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 905 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 906` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row906 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 906 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 907` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row907 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 907 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 908` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row908 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 908 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 909` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row909 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 909 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 910` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row910 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 910 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 911` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row911 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 911 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `896 ≤ j < 912` pass. -/
theorem gradRows_block896 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 896 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 2 := rangeAll_append gradRows_row896 gradRows_row897
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 3 := rangeAll_append h1 gradRows_row898
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 4 := rangeAll_append h2 gradRows_row899
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 5 := rangeAll_append h3 gradRows_row900
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 6 := rangeAll_append h4 gradRows_row901
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 7 := rangeAll_append h5 gradRows_row902
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 8 := rangeAll_append h6 gradRows_row903
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 9 := rangeAll_append h7 gradRows_row904
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 10 := rangeAll_append h8 gradRows_row905
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 11 := rangeAll_append h9 gradRows_row906
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 12 := rangeAll_append h10 gradRows_row907
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 13 := rangeAll_append h11 gradRows_row908
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 14 := rangeAll_append h12 gradRows_row909
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 15 := rangeAll_append h13 gradRows_row910
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      896 16 := rangeAll_append h14 gradRows_row911
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
