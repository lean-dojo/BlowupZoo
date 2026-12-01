/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows96
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1632 to 1647 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1536 to 1551 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1632` to `supRows_row1647` (one example): one row each.
* `supRows_block1632` (one example): the rows `1632` to `1647` together.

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

/-- The node test of the row `j = 1632` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1632 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1632 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1633` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1633 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1633 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1634` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1634 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1634 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1635` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1635 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1635 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1636` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1636 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1636 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1637` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1637 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1637 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1638` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1638 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1638 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1639` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1639 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1639 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1640` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1640 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1640 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1641` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1641 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1641 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1642` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1642 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1642 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1643` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1643 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1643 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1644` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1644 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1644 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1645` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1645 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1645 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1646` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1646 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1646 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1647` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1647 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1647 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1632 ≤ j < 1648` pass. -/
theorem supRows_block1632 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1632 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 2 := rangeAll_append supRows_row1632 supRows_row1633
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 3 := rangeAll_append h1 supRows_row1634
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 4 := rangeAll_append h2 supRows_row1635
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 5 := rangeAll_append h3 supRows_row1636
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 6 := rangeAll_append h4 supRows_row1637
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 7 := rangeAll_append h5 supRows_row1638
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 8 := rangeAll_append h6 supRows_row1639
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 9 := rangeAll_append h7 supRows_row1640
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 10 := rangeAll_append h8 supRows_row1641
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 11 := rangeAll_append h9 supRows_row1642
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 12 := rangeAll_append h10 supRows_row1643
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 13 := rangeAll_append h11 supRows_row1644
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 14 := rangeAll_append h12 supRows_row1645
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 15 := rangeAll_append h13 supRows_row1646
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1632 16 := rangeAll_append h14 supRows_row1647
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
