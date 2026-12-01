/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows82
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1408 to 1423 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1312 to 1327 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1408` to `supRows_row1423` (one example): one row each.
* `supRows_block1408` (one example): the rows `1408` to `1423` together.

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

/-- The node test of the row `j = 1408` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1408 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1408 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1409` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1409 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1409 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1410` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1410 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1410 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1411` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1411 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1411 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1412` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1412 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1412 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1413` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1413 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1413 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1414` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1414 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1414 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1415` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1415 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1415 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1416` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1416 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1416 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1417` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1417 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1417 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1418` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1418 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1418 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1419` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1419 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1419 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1420` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1420 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1420 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1421` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1421 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1421 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1422` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1422 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1422 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1423` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1423 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1423 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1408 ≤ j < 1424` pass. -/
theorem supRows_block1408 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1408 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 2 := rangeAll_append supRows_row1408 supRows_row1409
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 3 := rangeAll_append h1 supRows_row1410
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 4 := rangeAll_append h2 supRows_row1411
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 5 := rangeAll_append h3 supRows_row1412
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 6 := rangeAll_append h4 supRows_row1413
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 7 := rangeAll_append h5 supRows_row1414
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 8 := rangeAll_append h6 supRows_row1415
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 9 := rangeAll_append h7 supRows_row1416
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 10 := rangeAll_append h8 supRows_row1417
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 11 := rangeAll_append h9 supRows_row1418
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 12 := rangeAll_append h10 supRows_row1419
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 13 := rangeAll_append h11 supRows_row1420
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 14 := rangeAll_append h12 supRows_row1421
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 15 := rangeAll_append h13 supRows_row1422
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1408 16 := rangeAll_append h14 supRows_row1423
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
