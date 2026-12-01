/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows75
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1328 to 1343 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1200 to 1215 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1328` to `gradRows_row1343` (one example): one row each.
* `gradRows_block1328` (one example): the rows `1328` to `1343` together.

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

/-- The node test of the row `j = 1328` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1328 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1328 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1329` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1329 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1329 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1330` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1330 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1330 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1331` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1331 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1331 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1332` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1332 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1332 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1333` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1333 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1333 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1334` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1334 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1334 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1335` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1335 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1335 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1336` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1336 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1336 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1337` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1337 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1337 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1338` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1338 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1338 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1339` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1339 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1339 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1340` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1340 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1340 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1341` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1341 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1341 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1342` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1342 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1342 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1343` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1343 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1343 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1328 ≤ j < 1344` pass. -/
theorem gradRows_block1328 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1328 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 2 := rangeAll_append gradRows_row1328 gradRows_row1329
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 3 := rangeAll_append h1 gradRows_row1330
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 4 := rangeAll_append h2 gradRows_row1331
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 5 := rangeAll_append h3 gradRows_row1332
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 6 := rangeAll_append h4 gradRows_row1333
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 7 := rangeAll_append h5 gradRows_row1334
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 8 := rangeAll_append h6 gradRows_row1335
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 9 := rangeAll_append h7 gradRows_row1336
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 10 := rangeAll_append h8 gradRows_row1337
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 11 := rangeAll_append h9 gradRows_row1338
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 12 := rangeAll_append h10 gradRows_row1339
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 13 := rangeAll_append h11 gradRows_row1340
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 14 := rangeAll_append h12 gradRows_row1341
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 15 := rangeAll_append h13 gradRows_row1342
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1328 16 := rangeAll_append h14 gradRows_row1343
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
