/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows78
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1376 to 1391 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1248 to 1263 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1376` to `gradRows_row1391` (one example): one row each.
* `gradRows_block1376` (one example): the rows `1376` to `1391` together.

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

/-- The node test of the row `j = 1376` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1376 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1376 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1377` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1377 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1377 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1378` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1378 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1378 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1379` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1379 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1379 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1380` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1380 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1380 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1381` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1381 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1381 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1382` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1382 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1382 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1383` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1383 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1383 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1384` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1384 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1384 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1385` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1385 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1385 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1386` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1386 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1386 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1387` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1387 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1387 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1388` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1388 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1388 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1389` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1389 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1389 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1390` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1390 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1390 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1391` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1391 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1391 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1376 ≤ j < 1392` pass. -/
theorem gradRows_block1376 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1376 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 2 := rangeAll_append gradRows_row1376 gradRows_row1377
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 3 := rangeAll_append h1 gradRows_row1378
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 4 := rangeAll_append h2 gradRows_row1379
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 5 := rangeAll_append h3 gradRows_row1380
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 6 := rangeAll_append h4 gradRows_row1381
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 7 := rangeAll_append h5 gradRows_row1382
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 8 := rangeAll_append h6 gradRows_row1383
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 9 := rangeAll_append h7 gradRows_row1384
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 10 := rangeAll_append h8 gradRows_row1385
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 11 := rangeAll_append h9 gradRows_row1386
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 12 := rangeAll_append h10 gradRows_row1387
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 13 := rangeAll_append h11 gradRows_row1388
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 14 := rangeAll_append h12 gradRows_row1389
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 15 := rangeAll_append h13 gradRows_row1390
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1376 16 := rangeAll_append h14 gradRows_row1391
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
