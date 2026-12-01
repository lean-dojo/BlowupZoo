/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows83
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1456 to 1471 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1328 to 1343 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1456` to `gradRows_row1471` (one example): one row each.
* `gradRows_block1456` (one example): the rows `1456` to `1471` together.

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

/-- The node test of the row `j = 1456` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1456 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1456 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1457` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1457 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1457 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1458` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1458 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1458 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1459` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1459 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1459 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1460` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1460 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1460 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1461` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1461 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1461 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1462` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1462 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1462 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1463` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1463 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1463 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1464` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1464 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1464 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1465` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1465 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1465 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1466` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1466 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1466 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1467` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1467 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1467 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1468` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1468 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1468 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1469` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1469 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1469 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1470` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1470 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1470 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1471` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1471 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1471 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1456 ≤ j < 1472` pass. -/
theorem gradRows_block1456 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1456 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 2 := rangeAll_append gradRows_row1456 gradRows_row1457
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 3 := rangeAll_append h1 gradRows_row1458
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 4 := rangeAll_append h2 gradRows_row1459
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 5 := rangeAll_append h3 gradRows_row1460
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 6 := rangeAll_append h4 gradRows_row1461
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 7 := rangeAll_append h5 gradRows_row1462
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 8 := rangeAll_append h6 gradRows_row1463
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 9 := rangeAll_append h7 gradRows_row1464
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 10 := rangeAll_append h8 gradRows_row1465
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 11 := rangeAll_append h9 gradRows_row1466
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 12 := rangeAll_append h10 gradRows_row1467
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 13 := rangeAll_append h11 gradRows_row1468
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 14 := rangeAll_append h12 gradRows_row1469
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 15 := rangeAll_append h13 gradRows_row1470
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1456 16 := rangeAll_append h14 gradRows_row1471
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
