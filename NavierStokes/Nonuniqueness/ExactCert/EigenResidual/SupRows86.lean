/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows80
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1376 to 1391 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1280 to 1295 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1376` to `supRows_row1391` (one example): one row each.
* `supRows_block1376` (one example): the rows `1376` to `1391` together.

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

/-- The node test of the row `j = 1376` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1376 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1376 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1377` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1377 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1377 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1378` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1378 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1378 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1379` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1379 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1379 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1380` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1380 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1380 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1381` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1381 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1381 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1382` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1382 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1382 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1383` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1383 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1383 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1384` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1384 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1384 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1385` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1385 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1385 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1386` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1386 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1386 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1387` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1387 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1387 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1388` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1388 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1388 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1389` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1389 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1389 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1390` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1390 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1390 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1391` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1391 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1391 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1376 ≤ j < 1392` pass. -/
theorem supRows_block1376 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1376 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 2 := rangeAll_append supRows_row1376 supRows_row1377
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 3 := rangeAll_append h1 supRows_row1378
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 4 := rangeAll_append h2 supRows_row1379
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 5 := rangeAll_append h3 supRows_row1380
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 6 := rangeAll_append h4 supRows_row1381
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 7 := rangeAll_append h5 supRows_row1382
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 8 := rangeAll_append h6 supRows_row1383
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 9 := rangeAll_append h7 supRows_row1384
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 10 := rangeAll_append h8 supRows_row1385
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 11 := rangeAll_append h9 supRows_row1386
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 12 := rangeAll_append h10 supRows_row1387
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 13 := rangeAll_append h11 supRows_row1388
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 14 := rangeAll_append h12 supRows_row1389
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 15 := rangeAll_append h13 supRows_row1390
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1376 16 := rangeAll_append h14 supRows_row1391
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
