/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows73
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1296 to 1311 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1168 to 1183 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1296` to `gradRows_row1311` (one example): one row each.
* `gradRows_block1296` (one example): the rows `1296` to `1311` together.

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

/-- The node test of the row `j = 1296` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1296 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1296 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1297` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1297 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1297 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1298` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1298 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1298 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1299` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1299 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1299 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1300` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1300 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1300 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1301` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1301 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1301 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1302` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1302 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1302 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1303` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1303 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1303 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1304` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1304 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1304 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1305` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1305 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1305 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1306` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1306 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1306 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1307` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1307 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1307 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1308` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1308 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1308 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1309` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1309 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1309 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1310` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1310 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1310 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1311` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1311 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1311 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1296 ≤ j < 1312` pass. -/
theorem gradRows_block1296 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1296 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 2 := rangeAll_append gradRows_row1296 gradRows_row1297
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 3 := rangeAll_append h1 gradRows_row1298
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 4 := rangeAll_append h2 gradRows_row1299
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 5 := rangeAll_append h3 gradRows_row1300
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 6 := rangeAll_append h4 gradRows_row1301
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 7 := rangeAll_append h5 gradRows_row1302
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 8 := rangeAll_append h6 gradRows_row1303
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 9 := rangeAll_append h7 gradRows_row1304
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 10 := rangeAll_append h8 gradRows_row1305
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 11 := rangeAll_append h9 gradRows_row1306
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 12 := rangeAll_append h10 gradRows_row1307
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 13 := rangeAll_append h11 gradRows_row1308
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 14 := rangeAll_append h12 gradRows_row1309
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 15 := rangeAll_append h13 gradRows_row1310
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1296 16 := rangeAll_append h14 gradRows_row1311
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
