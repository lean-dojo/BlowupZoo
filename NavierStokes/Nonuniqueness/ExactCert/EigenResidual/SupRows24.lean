/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows18
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 384 to 399 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 288 to 303 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row384` to `supRows_row399` (one example): one row each.
* `supRows_block384` (one example): the rows `384` to `399` together.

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

/-- The node test of the row `j = 384` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row384 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 384 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 385` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row385 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 385 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 386` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row386 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 386 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 387` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row387 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 387 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 388` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row388 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 388 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 389` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row389 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 389 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 390` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row390 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 390 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 391` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row391 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 391 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 392` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row392 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 392 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 393` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row393 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 393 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 394` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row394 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 394 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 395` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row395 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 395 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 396` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row396 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 396 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 397` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row397 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 397 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 398` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row398 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 398 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 399` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row399 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 399 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `384 ≤ j < 400` pass. -/
theorem supRows_block384 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 384 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 2 := rangeAll_append supRows_row384 supRows_row385
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 3 := rangeAll_append h1 supRows_row386
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 4 := rangeAll_append h2 supRows_row387
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 5 := rangeAll_append h3 supRows_row388
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 6 := rangeAll_append h4 supRows_row389
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 7 := rangeAll_append h5 supRows_row390
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 8 := rangeAll_append h6 supRows_row391
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 9 := rangeAll_append h7 supRows_row392
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 10 := rangeAll_append h8 supRows_row393
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 11 := rangeAll_append h9 supRows_row394
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 12 := rangeAll_append h10 supRows_row395
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 13 := rangeAll_append h11 supRows_row396
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 14 := rangeAll_append h12 supRows_row397
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 15 := rangeAll_append h13 supRows_row398
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      384 16 := rangeAll_append h14 supRows_row399
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
