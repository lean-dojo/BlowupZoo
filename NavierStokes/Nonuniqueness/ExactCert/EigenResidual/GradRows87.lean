/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows79
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1392 to 1407 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1264 to 1279 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1392` to `gradRows_row1407` (one example): one row each.
* `gradRows_block1392` (one example): the rows `1392` to `1407` together.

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

/-- The node test of the row `j = 1392` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1392 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1392 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1393` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1393 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1393 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1394` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1394 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1394 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1395` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1395 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1395 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1396` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1396 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1396 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1397` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1397 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1397 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1398` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1398 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1398 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1399` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1399 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1399 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1400` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1400 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1400 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1401` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1401 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1401 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1402` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1402 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1402 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1403` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1403 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1403 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1404` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1404 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1404 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1405` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1405 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1405 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1406` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1406 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1406 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1407` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1407 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1407 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1392 ≤ j < 1408` pass. -/
theorem gradRows_block1392 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1392 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 2 := rangeAll_append gradRows_row1392 gradRows_row1393
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 3 := rangeAll_append h1 gradRows_row1394
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 4 := rangeAll_append h2 gradRows_row1395
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 5 := rangeAll_append h3 gradRows_row1396
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 6 := rangeAll_append h4 gradRows_row1397
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 7 := rangeAll_append h5 gradRows_row1398
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 8 := rangeAll_append h6 gradRows_row1399
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 9 := rangeAll_append h7 gradRows_row1400
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 10 := rangeAll_append h8 gradRows_row1401
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 11 := rangeAll_append h9 gradRows_row1402
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 12 := rangeAll_append h10 gradRows_row1403
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 13 := rangeAll_append h11 gradRows_row1404
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 14 := rangeAll_append h12 gradRows_row1405
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 15 := rangeAll_append h13 gradRows_row1406
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1392 16 := rangeAll_append h14 gradRows_row1407
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
