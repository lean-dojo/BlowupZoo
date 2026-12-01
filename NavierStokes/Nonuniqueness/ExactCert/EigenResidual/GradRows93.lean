/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows85
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1488 to 1503 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1360 to 1375 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1488` to `gradRows_row1503` (one example): one row each.
* `gradRows_block1488` (one example): the rows `1488` to `1503` together.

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

/-- The node test of the row `j = 1488` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1488 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1488 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1489` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1489 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1489 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1490` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1490 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1490 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1491` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1491 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1491 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1492` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1492 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1492 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1493` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1493 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1493 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1494` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1494 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1494 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1495` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1495 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1495 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1496` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1496 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1496 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1497` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1497 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1497 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1498` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1498 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1498 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1499` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1499 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1499 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1500` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1500 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1500 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1501` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1501 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1501 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1502` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1502 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1502 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1503` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1503 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1503 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1488 ≤ j < 1504` pass. -/
theorem gradRows_block1488 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1488 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 2 := rangeAll_append gradRows_row1488 gradRows_row1489
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 3 := rangeAll_append h1 gradRows_row1490
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 4 := rangeAll_append h2 gradRows_row1491
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 5 := rangeAll_append h3 gradRows_row1492
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 6 := rangeAll_append h4 gradRows_row1493
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 7 := rangeAll_append h5 gradRows_row1494
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 8 := rangeAll_append h6 gradRows_row1495
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 9 := rangeAll_append h7 gradRows_row1496
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 10 := rangeAll_append h8 gradRows_row1497
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 11 := rangeAll_append h9 gradRows_row1498
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 12 := rangeAll_append h10 gradRows_row1499
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 13 := rangeAll_append h11 gradRows_row1500
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 14 := rangeAll_append h12 gradRows_row1501
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 15 := rangeAll_append h13 gradRows_row1502
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1488 16 := rangeAll_append h14 gradRows_row1503
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
