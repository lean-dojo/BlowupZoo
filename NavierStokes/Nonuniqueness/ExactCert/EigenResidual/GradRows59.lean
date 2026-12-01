/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows51
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 944 to 959 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
816 to 831 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row944` to `gradRows_row959` (one example): one row each.
* `gradRows_block944` (one example): the rows `944` to `959` together.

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

/-- The node test of the row `j = 944` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row944 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 944 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 945` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row945 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 945 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 946` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row946 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 946 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 947` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row947 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 947 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 948` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row948 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 948 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 949` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row949 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 949 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 950` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row950 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 950 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 951` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row951 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 951 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 952` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row952 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 952 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 953` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row953 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 953 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 954` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row954 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 954 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 955` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row955 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 955 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 956` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row956 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 956 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 957` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row957 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 957 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 958` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row958 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 958 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 959` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row959 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 959 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `944 ≤ j < 960` pass. -/
theorem gradRows_block944 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 944 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 2 := rangeAll_append gradRows_row944 gradRows_row945
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 3 := rangeAll_append h1 gradRows_row946
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 4 := rangeAll_append h2 gradRows_row947
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 5 := rangeAll_append h3 gradRows_row948
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 6 := rangeAll_append h4 gradRows_row949
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 7 := rangeAll_append h5 gradRows_row950
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 8 := rangeAll_append h6 gradRows_row951
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 9 := rangeAll_append h7 gradRows_row952
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 10 := rangeAll_append h8 gradRows_row953
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 11 := rangeAll_append h9 gradRows_row954
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 12 := rangeAll_append h10 gradRows_row955
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 13 := rangeAll_append h11 gradRows_row956
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 14 := rangeAll_append h12 gradRows_row957
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 15 := rangeAll_append h13 gradRows_row958
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      944 16 := rangeAll_append h14 gradRows_row959
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
