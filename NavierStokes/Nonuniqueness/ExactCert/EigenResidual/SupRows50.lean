/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows44
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 800 to 815 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 704 to 719 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row800` to `supRows_row815` (one example): one row each.
* `supRows_block800` (one example): the rows `800` to `815` together.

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

/-- The node test of the row `j = 800` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row800 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 800 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 801` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row801 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 801 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 802` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row802 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 802 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 803` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row803 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 803 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 804` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row804 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 804 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 805` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row805 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 805 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 806` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row806 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 806 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 807` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row807 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 807 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 808` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row808 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 808 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 809` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row809 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 809 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 810` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row810 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 810 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 811` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row811 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 811 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 812` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row812 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 812 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 813` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row813 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 813 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 814` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row814 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 814 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 815` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row815 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 815 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `800 ≤ j < 816` pass. -/
theorem supRows_block800 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 800 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 2 := rangeAll_append supRows_row800 supRows_row801
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 3 := rangeAll_append h1 supRows_row802
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 4 := rangeAll_append h2 supRows_row803
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 5 := rangeAll_append h3 supRows_row804
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 6 := rangeAll_append h4 supRows_row805
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 7 := rangeAll_append h5 supRows_row806
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 8 := rangeAll_append h6 supRows_row807
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 9 := rangeAll_append h7 supRows_row808
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 10 := rangeAll_append h8 supRows_row809
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 11 := rangeAll_append h9 supRows_row810
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 12 := rangeAll_append h10 supRows_row811
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 13 := rangeAll_append h11 supRows_row812
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 14 := rangeAll_append h12 supRows_row813
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 15 := rangeAll_append h13 supRows_row814
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      800 16 := rangeAll_append h14 supRows_row815
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
