/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows19
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 400 to 415 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 304 to 319 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row400` to `supRows_row415` (one example): one row each.
* `supRows_block400` (one example): the rows `400` to `415` together.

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

/-- The node test of the row `j = 400` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row400 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 400 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 401` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row401 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 401 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 402` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row402 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 402 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 403` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row403 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 403 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 404` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row404 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 404 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 405` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row405 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 405 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 406` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row406 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 406 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 407` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row407 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 407 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 408` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row408 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 408 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 409` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row409 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 409 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 410` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row410 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 410 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 411` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row411 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 411 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 412` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row412 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 412 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 413` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row413 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 413 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 414` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row414 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 414 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 415` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row415 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 415 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `400 ≤ j < 416` pass. -/
theorem supRows_block400 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 400 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 2 := rangeAll_append supRows_row400 supRows_row401
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 3 := rangeAll_append h1 supRows_row402
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 4 := rangeAll_append h2 supRows_row403
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 5 := rangeAll_append h3 supRows_row404
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 6 := rangeAll_append h4 supRows_row405
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 7 := rangeAll_append h5 supRows_row406
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 8 := rangeAll_append h6 supRows_row407
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 9 := rangeAll_append h7 supRows_row408
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 10 := rangeAll_append h8 supRows_row409
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 11 := rangeAll_append h9 supRows_row410
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 12 := rangeAll_append h10 supRows_row411
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 13 := rangeAll_append h11 supRows_row412
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 14 := rangeAll_append h12 supRows_row413
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 15 := rangeAll_append h13 supRows_row414
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      400 16 := rangeAll_append h14 supRows_row415
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
