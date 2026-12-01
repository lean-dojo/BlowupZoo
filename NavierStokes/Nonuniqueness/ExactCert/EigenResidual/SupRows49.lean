/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows43
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 784 to 799 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 688 to 703 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row784` to `supRows_row799` (one example): one row each.
* `supRows_block784` (one example): the rows `784` to `799` together.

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

/-- The node test of the row `j = 784` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row784 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 784 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 785` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row785 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 785 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 786` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row786 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 786 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 787` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row787 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 787 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 788` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row788 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 788 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 789` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row789 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 789 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 790` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row790 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 790 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 791` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row791 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 791 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 792` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row792 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 792 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 793` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row793 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 793 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 794` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row794 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 794 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 795` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row795 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 795 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 796` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row796 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 796 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 797` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row797 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 797 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 798` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row798 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 798 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 799` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row799 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 799 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `784 ≤ j < 800` pass. -/
theorem supRows_block784 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 784 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 2 := rangeAll_append supRows_row784 supRows_row785
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 3 := rangeAll_append h1 supRows_row786
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 4 := rangeAll_append h2 supRows_row787
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 5 := rangeAll_append h3 supRows_row788
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 6 := rangeAll_append h4 supRows_row789
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 7 := rangeAll_append h5 supRows_row790
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 8 := rangeAll_append h6 supRows_row791
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 9 := rangeAll_append h7 supRows_row792
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 10 := rangeAll_append h8 supRows_row793
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 11 := rangeAll_append h9 supRows_row794
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 12 := rangeAll_append h10 supRows_row795
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 13 := rangeAll_append h11 supRows_row796
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 14 := rangeAll_append h12 supRows_row797
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 15 := rangeAll_append h13 supRows_row798
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      784 16 := rangeAll_append h14 supRows_row799
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
