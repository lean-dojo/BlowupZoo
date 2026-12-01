/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows74
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1280 to 1295 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1184 to 1199 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1280` to `supRows_row1295` (one example): one row each.
* `supRows_block1280` (one example): the rows `1280` to `1295` together.

## Relations

The test is `supRowCheckAt` of `EigenResidual.SupProgram`. The row checks of (4.66) have the same
form of modules (`Rows*`). `EigenResidual.SupRows` joins the blocks, and `EigenResidual.SupNode`
says what a passing test gives.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The node test of the row `j = 1280` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1280 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1280 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1281` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1281 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1281 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1282` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1282 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1282 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1283` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1283 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1283 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1284` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1284 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1284 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1285` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1285 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1285 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1286` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1286 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1286 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1287` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1287 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1287 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1288` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1288 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1288 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1289` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1289 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1289 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1290` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1290 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1290 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1291` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1291 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1291 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1292` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1292 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1292 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1293` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1293 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1293 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1294` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1294 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1294 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1295` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1295 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1295 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1280 ≤ j < 1296` pass. -/
theorem supRows_block1280 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1280 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 2 := rangeAll_append supRows_row1280 supRows_row1281
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 3 := rangeAll_append h1 supRows_row1282
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 4 := rangeAll_append h2 supRows_row1283
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 5 := rangeAll_append h3 supRows_row1284
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 6 := rangeAll_append h4 supRows_row1285
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 7 := rangeAll_append h5 supRows_row1286
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 8 := rangeAll_append h6 supRows_row1287
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 9 := rangeAll_append h7 supRows_row1288
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 10 := rangeAll_append h8 supRows_row1289
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 11 := rangeAll_append h9 supRows_row1290
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 12 := rangeAll_append h10 supRows_row1291
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 13 := rangeAll_append h11 supRows_row1292
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 14 := rangeAll_append h12 supRows_row1293
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 15 := rangeAll_append h13 supRows_row1294
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1280 16 := rangeAll_append h14 supRows_row1295
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
