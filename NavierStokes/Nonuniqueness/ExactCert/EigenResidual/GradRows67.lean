/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows59
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1072 to 1087 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
944 to 959 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1072` to `gradRows_row1087` (one example): one row each.
* `gradRows_block1072` (one example): the rows `1072` to `1087` together.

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

/-- The node test of the row `j = 1072` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1072 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1072 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1073` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1073 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1073 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1074` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1074 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1074 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1075` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1075 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1075 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1076` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1076 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1076 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1077` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1077 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1077 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1078` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1078 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1078 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1079` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1079 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1079 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1080` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1080 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1080 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1081` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1081 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1081 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1082` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1082 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1082 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1083` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1083 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1083 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1084` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1084 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1084 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1085` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1085 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1085 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1086` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1086 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1086 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1087` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1087 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1087 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1072 ≤ j < 1088` pass. -/
theorem gradRows_block1072 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1072 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 2 := rangeAll_append gradRows_row1072 gradRows_row1073
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 3 := rangeAll_append h1 gradRows_row1074
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 4 := rangeAll_append h2 gradRows_row1075
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 5 := rangeAll_append h3 gradRows_row1076
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 6 := rangeAll_append h4 gradRows_row1077
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 7 := rangeAll_append h5 gradRows_row1078
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 8 := rangeAll_append h6 gradRows_row1079
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 9 := rangeAll_append h7 gradRows_row1080
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 10 := rangeAll_append h8 gradRows_row1081
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 11 := rangeAll_append h9 gradRows_row1082
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 12 := rangeAll_append h10 gradRows_row1083
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 13 := rangeAll_append h11 gradRows_row1084
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 14 := rangeAll_append h12 gradRows_row1085
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 15 := rangeAll_append h13 gradRows_row1086
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1072 16 := rangeAll_append h14 gradRows_row1087
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
