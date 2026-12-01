/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows22
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 448 to 463 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 352 to 367 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row448` to `supRows_row463` (one example): one row each.
* `supRows_block448` (one example): the rows `448` to `463` together.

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

/-- The node test of the row `j = 448` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row448 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 448 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 449` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row449 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 449 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 450` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row450 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 450 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 451` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row451 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 451 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 452` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row452 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 452 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 453` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row453 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 453 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 454` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row454 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 454 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 455` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row455 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 455 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 456` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row456 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 456 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 457` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row457 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 457 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 458` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row458 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 458 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 459` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row459 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 459 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 460` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row460 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 460 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 461` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row461 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 461 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 462` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row462 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 462 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 463` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row463 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 463 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `448 ≤ j < 464` pass. -/
theorem supRows_block448 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 448 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 2 := rangeAll_append supRows_row448 supRows_row449
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 3 := rangeAll_append h1 supRows_row450
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 4 := rangeAll_append h2 supRows_row451
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 5 := rangeAll_append h3 supRows_row452
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 6 := rangeAll_append h4 supRows_row453
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 7 := rangeAll_append h5 supRows_row454
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 8 := rangeAll_append h6 supRows_row455
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 9 := rangeAll_append h7 supRows_row456
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 10 := rangeAll_append h8 supRows_row457
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 11 := rangeAll_append h9 supRows_row458
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 12 := rangeAll_append h10 supRows_row459
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 13 := rangeAll_append h11 supRows_row460
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 14 := rangeAll_append h12 supRows_row461
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 15 := rangeAll_append h13 supRows_row462
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      448 16 := rangeAll_append h14 supRows_row463
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
