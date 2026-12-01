/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows14
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 320 to 335 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 224 to 239 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row320` to `supRows_row335` (one example): one row each.
* `supRows_block320` (one example): the rows `320` to `335` together.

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

/-- The node test of the row `j = 320` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row320 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 320 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 321` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row321 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 321 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 322` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row322 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 322 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 323` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row323 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 323 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 324` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row324 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 324 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 325` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row325 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 325 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 326` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row326 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 326 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 327` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row327 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 327 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 328` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row328 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 328 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 329` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row329 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 329 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 330` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row330 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 330 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 331` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row331 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 331 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 332` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row332 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 332 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 333` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row333 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 333 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 334` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row334 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 334 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 335` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row335 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 335 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `320 ≤ j < 336` pass. -/
theorem supRows_block320 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 320 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 2 := rangeAll_append supRows_row320 supRows_row321
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 3 := rangeAll_append h1 supRows_row322
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 4 := rangeAll_append h2 supRows_row323
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 5 := rangeAll_append h3 supRows_row324
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 6 := rangeAll_append h4 supRows_row325
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 7 := rangeAll_append h5 supRows_row326
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 8 := rangeAll_append h6 supRows_row327
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 9 := rangeAll_append h7 supRows_row328
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 10 := rangeAll_append h8 supRows_row329
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 11 := rangeAll_append h9 supRows_row330
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 12 := rangeAll_append h10 supRows_row331
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 13 := rangeAll_append h11 supRows_row332
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 14 := rangeAll_append h12 supRows_row333
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 15 := rangeAll_append h13 supRows_row334
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      320 16 := rangeAll_append h14 supRows_row335
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
