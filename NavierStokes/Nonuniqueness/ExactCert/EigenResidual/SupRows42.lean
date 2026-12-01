/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows36
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 672 to 687 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 576 to 591 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row672` to `supRows_row687` (one example): one row each.
* `supRows_block672` (one example): the rows `672` to `687` together.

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

/-- The node test of the row `j = 672` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row672 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 672 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 673` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row673 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 673 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 674` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row674 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 674 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 675` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row675 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 675 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 676` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row676 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 676 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 677` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row677 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 677 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 678` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row678 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 678 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 679` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row679 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 679 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 680` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row680 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 680 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 681` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row681 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 681 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 682` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row682 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 682 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 683` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row683 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 683 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 684` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row684 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 684 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 685` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row685 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 685 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 686` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row686 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 686 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 687` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row687 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 687 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `672 ≤ j < 688` pass. -/
theorem supRows_block672 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 672 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 2 := rangeAll_append supRows_row672 supRows_row673
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 3 := rangeAll_append h1 supRows_row674
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 4 := rangeAll_append h2 supRows_row675
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 5 := rangeAll_append h3 supRows_row676
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 6 := rangeAll_append h4 supRows_row677
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 7 := rangeAll_append h5 supRows_row678
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 8 := rangeAll_append h6 supRows_row679
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 9 := rangeAll_append h7 supRows_row680
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 10 := rangeAll_append h8 supRows_row681
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 11 := rangeAll_append h9 supRows_row682
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 12 := rangeAll_append h10 supRows_row683
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 13 := rangeAll_append h11 supRows_row684
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 14 := rangeAll_append h12 supRows_row685
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 15 := rangeAll_append h13 supRows_row686
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      672 16 := rangeAll_append h14 supRows_row687
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
