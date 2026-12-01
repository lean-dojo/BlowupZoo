/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows63
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1136 to 1151 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1008 to 1023 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1136` to `gradRows_row1151` (one example): one row each.
* `gradRows_block1136` (one example): the rows `1136` to `1151` together.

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

/-- The node test of the row `j = 1136` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1136 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1136 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1137` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1137 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1137 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1138` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1138 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1138 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1139` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1139 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1139 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1140` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1140 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1140 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1141` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1141 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1141 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1142` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1142 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1142 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1143` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1143 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1143 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1144` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1144 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1144 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1145` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1145 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1145 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1146` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1146 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1146 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1147` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1147 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1147 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1148` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1148 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1148 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1149` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1149 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1149 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1150` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1150 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1150 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1151` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1151 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1151 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1136 ≤ j < 1152` pass. -/
theorem gradRows_block1136 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1136 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 2 := rangeAll_append gradRows_row1136 gradRows_row1137
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 3 := rangeAll_append h1 gradRows_row1138
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 4 := rangeAll_append h2 gradRows_row1139
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 5 := rangeAll_append h3 gradRows_row1140
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 6 := rangeAll_append h4 gradRows_row1141
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 7 := rangeAll_append h5 gradRows_row1142
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 8 := rangeAll_append h6 gradRows_row1143
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 9 := rangeAll_append h7 gradRows_row1144
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 10 := rangeAll_append h8 gradRows_row1145
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 11 := rangeAll_append h9 gradRows_row1146
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 12 := rangeAll_append h10 gradRows_row1147
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 13 := rangeAll_append h11 gradRows_row1148
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 14 := rangeAll_append h12 gradRows_row1149
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 15 := rangeAll_append h13 gradRows_row1150
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1136 16 := rangeAll_append h14 gradRows_row1151
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
