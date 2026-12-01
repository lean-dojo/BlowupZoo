/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows15
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 336 to 351 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 240 to 255 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row336` to `supRows_row351` (one example): one row each.
* `supRows_block336` (one example): the rows `336` to `351` together.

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

/-- The node test of the row `j = 336` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row336 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 336 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 337` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row337 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 337 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 338` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row338 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 338 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 339` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row339 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 339 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 340` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row340 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 340 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 341` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row341 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 341 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 342` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row342 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 342 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 343` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row343 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 343 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 344` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row344 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 344 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 345` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row345 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 345 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 346` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row346 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 346 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 347` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row347 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 347 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 348` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row348 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 348 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 349` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row349 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 349 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 350` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row350 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 350 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 351` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row351 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 351 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `336 ≤ j < 352` pass. -/
theorem supRows_block336 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 336 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 2 := rangeAll_append supRows_row336 supRows_row337
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 3 := rangeAll_append h1 supRows_row338
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 4 := rangeAll_append h2 supRows_row339
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 5 := rangeAll_append h3 supRows_row340
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 6 := rangeAll_append h4 supRows_row341
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 7 := rangeAll_append h5 supRows_row342
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 8 := rangeAll_append h6 supRows_row343
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 9 := rangeAll_append h7 supRows_row344
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 10 := rangeAll_append h8 supRows_row345
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 11 := rangeAll_append h9 supRows_row346
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 12 := rangeAll_append h10 supRows_row347
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 13 := rangeAll_append h11 supRows_row348
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 14 := rangeAll_append h12 supRows_row349
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 15 := rangeAll_append h13 supRows_row350
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      336 16 := rangeAll_append h14 supRows_row351
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
