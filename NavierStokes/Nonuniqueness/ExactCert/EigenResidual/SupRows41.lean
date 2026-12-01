/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows35
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 656 to 671 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 560 to 575 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row656` to `supRows_row671` (one example): one row each.
* `supRows_block656` (one example): the rows `656` to `671` together.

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

/-- The node test of the row `j = 656` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row656 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 656 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 657` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row657 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 657 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 658` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row658 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 658 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 659` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row659 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 659 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 660` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row660 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 660 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 661` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row661 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 661 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 662` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row662 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 662 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 663` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row663 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 663 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 664` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row664 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 664 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 665` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row665 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 665 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 666` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row666 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 666 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 667` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row667 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 667 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 668` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row668 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 668 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 669` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row669 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 669 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 670` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row670 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 670 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 671` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row671 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 671 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `656 ≤ j < 672` pass. -/
theorem supRows_block656 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 656 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 2 := rangeAll_append supRows_row656 supRows_row657
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 3 := rangeAll_append h1 supRows_row658
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 4 := rangeAll_append h2 supRows_row659
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 5 := rangeAll_append h3 supRows_row660
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 6 := rangeAll_append h4 supRows_row661
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 7 := rangeAll_append h5 supRows_row662
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 8 := rangeAll_append h6 supRows_row663
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 9 := rangeAll_append h7 supRows_row664
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 10 := rangeAll_append h8 supRows_row665
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 11 := rangeAll_append h9 supRows_row666
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 12 := rangeAll_append h10 supRows_row667
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 13 := rangeAll_append h11 supRows_row668
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 14 := rangeAll_append h12 supRows_row669
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 15 := rangeAll_append h13 supRows_row670
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      656 16 := rangeAll_append h14 supRows_row671
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
