/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows37
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 688 to 703 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 592 to 607 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row688` to `supRows_row703` (one example): one row each.
* `supRows_block688` (one example): the rows `688` to `703` together.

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

/-- The node test of the row `j = 688` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row688 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 688 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 689` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row689 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 689 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 690` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row690 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 690 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 691` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row691 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 691 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 692` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row692 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 692 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 693` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row693 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 693 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 694` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row694 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 694 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 695` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row695 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 695 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 696` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row696 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 696 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 697` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row697 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 697 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 698` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row698 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 698 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 699` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row699 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 699 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 700` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row700 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 700 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 701` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row701 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 701 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 702` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row702 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 702 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 703` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row703 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 703 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `688 ≤ j < 704` pass. -/
theorem supRows_block688 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 688 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 2 := rangeAll_append supRows_row688 supRows_row689
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 3 := rangeAll_append h1 supRows_row690
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 4 := rangeAll_append h2 supRows_row691
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 5 := rangeAll_append h3 supRows_row692
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 6 := rangeAll_append h4 supRows_row693
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 7 := rangeAll_append h5 supRows_row694
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 8 := rangeAll_append h6 supRows_row695
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 9 := rangeAll_append h7 supRows_row696
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 10 := rangeAll_append h8 supRows_row697
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 11 := rangeAll_append h9 supRows_row698
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 12 := rangeAll_append h10 supRows_row699
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 13 := rangeAll_append h11 supRows_row700
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 14 := rangeAll_append h12 supRows_row701
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 15 := rangeAll_append h13 supRows_row702
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      688 16 := rangeAll_append h14 supRows_row703
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
