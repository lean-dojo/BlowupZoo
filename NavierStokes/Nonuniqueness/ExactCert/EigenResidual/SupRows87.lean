/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows81
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1392 to 1407 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1296 to 1311 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1392` to `supRows_row1407` (one example): one row each.
* `supRows_block1392` (one example): the rows `1392` to `1407` together.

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

/-- The node test of the row `j = 1392` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1392 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1392 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1393` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1393 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1393 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1394` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1394 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1394 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1395` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1395 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1395 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1396` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1396 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1396 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1397` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1397 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1397 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1398` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1398 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1398 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1399` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1399 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1399 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1400` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1400 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1400 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1401` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1401 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1401 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1402` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1402 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1402 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1403` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1403 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1403 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1404` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1404 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1404 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1405` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1405 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1405 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1406` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1406 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1406 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1407` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1407 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1407 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1392 ≤ j < 1408` pass. -/
theorem supRows_block1392 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1392 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 2 := rangeAll_append supRows_row1392 supRows_row1393
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 3 := rangeAll_append h1 supRows_row1394
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 4 := rangeAll_append h2 supRows_row1395
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 5 := rangeAll_append h3 supRows_row1396
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 6 := rangeAll_append h4 supRows_row1397
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 7 := rangeAll_append h5 supRows_row1398
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 8 := rangeAll_append h6 supRows_row1399
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 9 := rangeAll_append h7 supRows_row1400
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 10 := rangeAll_append h8 supRows_row1401
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 11 := rangeAll_append h9 supRows_row1402
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 12 := rangeAll_append h10 supRows_row1403
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 13 := rangeAll_append h11 supRows_row1404
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 14 := rangeAll_append h12 supRows_row1405
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 15 := rangeAll_append h13 supRows_row1406
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1392 16 := rangeAll_append h14 supRows_row1407
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
