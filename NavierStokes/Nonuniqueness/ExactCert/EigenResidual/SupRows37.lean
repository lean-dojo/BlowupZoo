/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows31
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 592 to 607 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 496 to 511 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row592` to `supRows_row607` (one example): one row each.
* `supRows_block592` (one example): the rows `592` to `607` together.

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

/-- The node test of the row `j = 592` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row592 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 592 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 593` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row593 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 593 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 594` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row594 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 594 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 595` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row595 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 595 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 596` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row596 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 596 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 597` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row597 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 597 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 598` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row598 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 598 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 599` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row599 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 599 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 600` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row600 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 600 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 601` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row601 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 601 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 602` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row602 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 602 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 603` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row603 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 603 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 604` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row604 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 604 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 605` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row605 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 605 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 606` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row606 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 606 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 607` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row607 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 607 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `592 ≤ j < 608` pass. -/
theorem supRows_block592 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 592 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 2 := rangeAll_append supRows_row592 supRows_row593
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 3 := rangeAll_append h1 supRows_row594
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 4 := rangeAll_append h2 supRows_row595
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 5 := rangeAll_append h3 supRows_row596
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 6 := rangeAll_append h4 supRows_row597
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 7 := rangeAll_append h5 supRows_row598
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 8 := rangeAll_append h6 supRows_row599
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 9 := rangeAll_append h7 supRows_row600
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 10 := rangeAll_append h8 supRows_row601
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 11 := rangeAll_append h9 supRows_row602
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 12 := rangeAll_append h10 supRows_row603
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 13 := rangeAll_append h11 supRows_row604
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 14 := rangeAll_append h12 supRows_row605
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 15 := rangeAll_append h13 supRows_row606
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      592 16 := rangeAll_append h14 supRows_row607
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
