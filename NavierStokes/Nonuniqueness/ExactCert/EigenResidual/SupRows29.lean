/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows23
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 464 to 479 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 368 to 383 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row464` to `supRows_row479` (one example): one row each.
* `supRows_block464` (one example): the rows `464` to `479` together.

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

/-- The node test of the row `j = 464` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row464 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 464 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 465` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row465 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 465 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 466` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row466 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 466 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 467` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row467 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 467 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 468` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row468 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 468 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 469` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row469 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 469 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 470` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row470 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 470 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 471` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row471 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 471 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 472` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row472 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 472 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 473` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row473 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 473 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 474` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row474 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 474 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 475` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row475 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 475 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 476` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row476 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 476 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 477` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row477 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 477 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 478` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row478 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 478 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 479` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row479 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 479 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `464 ≤ j < 480` pass. -/
theorem supRows_block464 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 464 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 2 := rangeAll_append supRows_row464 supRows_row465
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 3 := rangeAll_append h1 supRows_row466
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 4 := rangeAll_append h2 supRows_row467
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 5 := rangeAll_append h3 supRows_row468
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 6 := rangeAll_append h4 supRows_row469
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 7 := rangeAll_append h5 supRows_row470
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 8 := rangeAll_append h6 supRows_row471
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 9 := rangeAll_append h7 supRows_row472
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 10 := rangeAll_append h8 supRows_row473
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 11 := rangeAll_append h9 supRows_row474
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 12 := rangeAll_append h10 supRows_row475
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 13 := rangeAll_append h11 supRows_row476
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 14 := rangeAll_append h12 supRows_row477
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 15 := rangeAll_append h13 supRows_row478
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      464 16 := rangeAll_append h14 supRows_row479
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
