/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows39
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 720 to 735 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 624 to 639 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row720` to `supRows_row735` (one example): one row each.
* `supRows_block720` (one example): the rows `720` to `735` together.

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

/-- The node test of the row `j = 720` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row720 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 720 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 721` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row721 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 721 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 722` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row722 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 722 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 723` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row723 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 723 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 724` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row724 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 724 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 725` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row725 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 725 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 726` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row726 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 726 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 727` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row727 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 727 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 728` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row728 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 728 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 729` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row729 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 729 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 730` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row730 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 730 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 731` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row731 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 731 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 732` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row732 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 732 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 733` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row733 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 733 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 734` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row734 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 734 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 735` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row735 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 735 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `720 ≤ j < 736` pass. -/
theorem supRows_block720 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 720 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 2 := rangeAll_append supRows_row720 supRows_row721
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 3 := rangeAll_append h1 supRows_row722
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 4 := rangeAll_append h2 supRows_row723
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 5 := rangeAll_append h3 supRows_row724
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 6 := rangeAll_append h4 supRows_row725
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 7 := rangeAll_append h5 supRows_row726
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 8 := rangeAll_append h6 supRows_row727
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 9 := rangeAll_append h7 supRows_row728
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 10 := rangeAll_append h8 supRows_row729
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 11 := rangeAll_append h9 supRows_row730
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 12 := rangeAll_append h10 supRows_row731
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 13 := rangeAll_append h11 supRows_row732
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 14 := rangeAll_append h12 supRows_row733
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 15 := rangeAll_append h13 supRows_row734
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      720 16 := rangeAll_append h14 supRows_row735
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
