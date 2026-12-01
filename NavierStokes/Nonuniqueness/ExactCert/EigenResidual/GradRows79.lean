/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows71
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1264 to 1279 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1136 to 1151 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1264` to `gradRows_row1279` (one example): one row each.
* `gradRows_block1264` (one example): the rows `1264` to `1279` together.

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

/-- The node test of the row `j = 1264` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1264 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1264 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1265` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1265 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1265 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1266` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1266 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1266 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1267` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1267 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1267 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1268` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1268 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1268 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1269` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1269 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1269 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1270` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1270 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1270 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1271` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1271 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1271 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1272` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1272 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1272 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1273` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1273 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1273 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1274` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1274 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1274 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1275` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1275 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1275 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1276` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1276 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1276 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1277` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1277 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1277 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1278` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1278 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1278 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1279` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1279 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1279 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1264 ≤ j < 1280` pass. -/
theorem gradRows_block1264 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1264 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 2 := rangeAll_append gradRows_row1264 gradRows_row1265
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 3 := rangeAll_append h1 gradRows_row1266
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 4 := rangeAll_append h2 gradRows_row1267
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 5 := rangeAll_append h3 gradRows_row1268
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 6 := rangeAll_append h4 gradRows_row1269
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 7 := rangeAll_append h5 gradRows_row1270
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 8 := rangeAll_append h6 gradRows_row1271
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 9 := rangeAll_append h7 gradRows_row1272
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 10 := rangeAll_append h8 gradRows_row1273
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 11 := rangeAll_append h9 gradRows_row1274
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 12 := rangeAll_append h10 gradRows_row1275
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 13 := rangeAll_append h11 gradRows_row1276
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 14 := rangeAll_append h12 gradRows_row1277
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 15 := rangeAll_append h13 gradRows_row1278
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1264 16 := rangeAll_append h14 gradRows_row1279
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
