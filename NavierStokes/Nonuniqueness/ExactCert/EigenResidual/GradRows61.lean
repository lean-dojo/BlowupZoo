/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows53
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 976 to 991 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
848 to 863 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row976` to `gradRows_row991` (one example): one row each.
* `gradRows_block976` (one example): the rows `976` to `991` together.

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

/-- The node test of the row `j = 976` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row976 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 976 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 977` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row977 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 977 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 978` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row978 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 978 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 979` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row979 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 979 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 980` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row980 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 980 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 981` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row981 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 981 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 982` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row982 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 982 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 983` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row983 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 983 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 984` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row984 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 984 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 985` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row985 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 985 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 986` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row986 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 986 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 987` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row987 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 987 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 988` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row988 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 988 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 989` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row989 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 989 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 990` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row990 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 990 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 991` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row991 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 991 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `976 ≤ j < 992` pass. -/
theorem gradRows_block976 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 976 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 2 := rangeAll_append gradRows_row976 gradRows_row977
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 3 := rangeAll_append h1 gradRows_row978
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 4 := rangeAll_append h2 gradRows_row979
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 5 := rangeAll_append h3 gradRows_row980
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 6 := rangeAll_append h4 gradRows_row981
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 7 := rangeAll_append h5 gradRows_row982
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 8 := rangeAll_append h6 gradRows_row983
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 9 := rangeAll_append h7 gradRows_row984
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 10 := rangeAll_append h8 gradRows_row985
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 11 := rangeAll_append h9 gradRows_row986
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 12 := rangeAll_append h10 gradRows_row987
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 13 := rangeAll_append h11 gradRows_row988
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 14 := rangeAll_append h12 gradRows_row989
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 15 := rangeAll_append h13 gradRows_row990
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      976 16 := rangeAll_append h14 gradRows_row991
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
