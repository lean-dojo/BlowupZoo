/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows13
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 304 to 319 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 208 to 223 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row304` to `supRows_row319` (one example): one row each.
* `supRows_block304` (one example): the rows `304` to `319` together.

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

/-- The node test of the row `j = 304` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row304 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 304 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 305` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row305 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 305 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 306` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row306 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 306 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 307` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row307 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 307 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 308` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row308 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 308 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 309` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row309 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 309 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 310` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row310 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 310 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 311` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row311 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 311 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 312` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row312 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 312 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 313` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row313 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 313 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 314` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row314 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 314 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 315` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row315 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 315 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 316` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row316 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 316 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 317` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row317 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 317 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 318` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row318 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 318 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 319` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row319 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 319 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `304 ≤ j < 320` pass. -/
theorem supRows_block304 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 304 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 2 := rangeAll_append supRows_row304 supRows_row305
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 3 := rangeAll_append h1 supRows_row306
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 4 := rangeAll_append h2 supRows_row307
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 5 := rangeAll_append h3 supRows_row308
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 6 := rangeAll_append h4 supRows_row309
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 7 := rangeAll_append h5 supRows_row310
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 8 := rangeAll_append h6 supRows_row311
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 9 := rangeAll_append h7 supRows_row312
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 10 := rangeAll_append h8 supRows_row313
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 11 := rangeAll_append h9 supRows_row314
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 12 := rangeAll_append h10 supRows_row315
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 13 := rangeAll_append h11 supRows_row316
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 14 := rangeAll_append h12 supRows_row317
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 15 := rangeAll_append h13 supRows_row318
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      304 16 := rangeAll_append h14 supRows_row319
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
