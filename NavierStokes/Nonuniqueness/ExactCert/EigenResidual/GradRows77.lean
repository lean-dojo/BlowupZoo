/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows69
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1232 to 1247 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1104 to 1119 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1232` to `gradRows_row1247` (one example): one row each.
* `gradRows_block1232` (one example): the rows `1232` to `1247` together.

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

/-- The node test of the row `j = 1232` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1232 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1232 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1233` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1233 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1233 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1234` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1234 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1234 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1235` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1235 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1235 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1236` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1236 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1236 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1237` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1237 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1237 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1238` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1238 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1238 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1239` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1239 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1239 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1240` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1240 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1240 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1241` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1241 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1241 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1242` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1242 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1242 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1243` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1243 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1243 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1244` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1244 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1244 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1245` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1245 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1245 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1246` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1246 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1246 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1247` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1247 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1247 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1232 ≤ j < 1248` pass. -/
theorem gradRows_block1232 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1232 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 2 := rangeAll_append gradRows_row1232 gradRows_row1233
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 3 := rangeAll_append h1 gradRows_row1234
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 4 := rangeAll_append h2 gradRows_row1235
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 5 := rangeAll_append h3 gradRows_row1236
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 6 := rangeAll_append h4 gradRows_row1237
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 7 := rangeAll_append h5 gradRows_row1238
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 8 := rangeAll_append h6 gradRows_row1239
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 9 := rangeAll_append h7 gradRows_row1240
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 10 := rangeAll_append h8 gradRows_row1241
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 11 := rangeAll_append h9 gradRows_row1242
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 12 := rangeAll_append h10 gradRows_row1243
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 13 := rangeAll_append h11 gradRows_row1244
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 14 := rangeAll_append h12 gradRows_row1245
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 15 := rangeAll_append h13 gradRows_row1246
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1232 16 := rangeAll_append h14 gradRows_row1247
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
