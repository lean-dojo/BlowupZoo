/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows70
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1248 to 1263 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1120 to 1135 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1248` to `gradRows_row1263` (one example): one row each.
* `gradRows_block1248` (one example): the rows `1248` to `1263` together.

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

/-- The node test of the row `j = 1248` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1248 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1248 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1249` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1249 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1249 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1250` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1250 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1250 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1251` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1251 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1251 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1252` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1252 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1252 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1253` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1253 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1253 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1254` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1254 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1254 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1255` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1255 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1255 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1256` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1256 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1256 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1257` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1257 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1257 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1258` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1258 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1258 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1259` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1259 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1259 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1260` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1260 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1260 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1261` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1261 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1261 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1262` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1262 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1262 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1263` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1263 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1263 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1248 ≤ j < 1264` pass. -/
theorem gradRows_block1248 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1248 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 2 := rangeAll_append gradRows_row1248 gradRows_row1249
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 3 := rangeAll_append h1 gradRows_row1250
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 4 := rangeAll_append h2 gradRows_row1251
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 5 := rangeAll_append h3 gradRows_row1252
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 6 := rangeAll_append h4 gradRows_row1253
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 7 := rangeAll_append h5 gradRows_row1254
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 8 := rangeAll_append h6 gradRows_row1255
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 9 := rangeAll_append h7 gradRows_row1256
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 10 := rangeAll_append h8 gradRows_row1257
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 11 := rangeAll_append h9 gradRows_row1258
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 12 := rangeAll_append h10 gradRows_row1259
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 13 := rangeAll_append h11 gradRows_row1260
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 14 := rangeAll_append h12 gradRows_row1261
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 15 := rangeAll_append h13 gradRows_row1262
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1248 16 := rangeAll_append h14 gradRows_row1263
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
