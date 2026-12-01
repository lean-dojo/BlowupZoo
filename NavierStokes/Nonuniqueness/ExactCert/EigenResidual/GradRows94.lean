/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows86
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1504 to 1519 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1376 to 1391 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1504` to `gradRows_row1519` (one example): one row each.
* `gradRows_block1504` (one example): the rows `1504` to `1519` together.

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

/-- The node test of the row `j = 1504` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1504 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1504 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1505` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1505 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1505 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1506` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1506 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1506 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1507` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1507 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1507 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1508` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1508 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1508 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1509` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1509 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1509 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1510` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1510 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1510 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1511` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1511 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1511 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1512` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1512 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1512 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1513` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1513 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1513 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1514` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1514 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1514 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1515` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1515 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1515 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1516` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1516 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1516 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1517` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1517 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1517 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1518` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1518 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1518 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1519` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1519 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1519 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1504 ≤ j < 1520` pass. -/
theorem gradRows_block1504 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1504 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 2 := rangeAll_append gradRows_row1504 gradRows_row1505
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 3 := rangeAll_append h1 gradRows_row1506
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 4 := rangeAll_append h2 gradRows_row1507
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 5 := rangeAll_append h3 gradRows_row1508
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 6 := rangeAll_append h4 gradRows_row1509
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 7 := rangeAll_append h5 gradRows_row1510
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 8 := rangeAll_append h6 gradRows_row1511
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 9 := rangeAll_append h7 gradRows_row1512
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 10 := rangeAll_append h8 gradRows_row1513
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 11 := rangeAll_append h9 gradRows_row1514
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 12 := rangeAll_append h10 gradRows_row1515
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 13 := rangeAll_append h11 gradRows_row1516
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 14 := rangeAll_append h12 gradRows_row1517
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 15 := rangeAll_append h13 gradRows_row1518
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1504 16 := rangeAll_append h14 gradRows_row1519
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
