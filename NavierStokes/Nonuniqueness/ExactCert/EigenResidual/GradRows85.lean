/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows77
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1360 to 1375 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1232 to 1247 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1360` to `gradRows_row1375` (one example): one row each.
* `gradRows_block1360` (one example): the rows `1360` to `1375` together.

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

/-- The node test of the row `j = 1360` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1360 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1360 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1361` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1361 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1361 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1362` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1362 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1362 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1363` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1363 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1363 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1364` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1364 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1364 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1365` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1365 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1365 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1366` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1366 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1366 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1367` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1367 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1367 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1368` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1368 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1368 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1369` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1369 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1369 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1370` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1370 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1370 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1371` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1371 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1371 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1372` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1372 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1372 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1373` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1373 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1373 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1374` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1374 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1374 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1375` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1375 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1375 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1360 ≤ j < 1376` pass. -/
theorem gradRows_block1360 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1360 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 2 := rangeAll_append gradRows_row1360 gradRows_row1361
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 3 := rangeAll_append h1 gradRows_row1362
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 4 := rangeAll_append h2 gradRows_row1363
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 5 := rangeAll_append h3 gradRows_row1364
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 6 := rangeAll_append h4 gradRows_row1365
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 7 := rangeAll_append h5 gradRows_row1366
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 8 := rangeAll_append h6 gradRows_row1367
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 9 := rangeAll_append h7 gradRows_row1368
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 10 := rangeAll_append h8 gradRows_row1369
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 11 := rangeAll_append h9 gradRows_row1370
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 12 := rangeAll_append h10 gradRows_row1371
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 13 := rangeAll_append h11 gradRows_row1372
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 14 := rangeAll_append h12 gradRows_row1373
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 15 := rangeAll_append h13 gradRows_row1374
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1360 16 := rangeAll_append h14 gradRows_row1375
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
