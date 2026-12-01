/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows98
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1664 to 1679 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1568 to 1583 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1664` to `supRows_row1679` (one example): one row each.
* `supRows_block1664` (one example): the rows `1664` to `1679` together.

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

/-- The node test of the row `j = 1664` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1664 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1664 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1665` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1665 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1665 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1666` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1666 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1666 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1667` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1667 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1667 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1668` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1668 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1668 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1669` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1669 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1669 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1670` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1670 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1670 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1671` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1671 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1671 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1672` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1672 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1672 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1673` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1673 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1673 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1674` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1674 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1674 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1675` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1675 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1675 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1676` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1676 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1676 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1677` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1677 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1677 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1678` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1678 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1678 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1679` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1679 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1679 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1664 ≤ j < 1680` pass. -/
theorem supRows_block1664 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1664 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 2 := rangeAll_append supRows_row1664 supRows_row1665
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 3 := rangeAll_append h1 supRows_row1666
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 4 := rangeAll_append h2 supRows_row1667
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 5 := rangeAll_append h3 supRows_row1668
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 6 := rangeAll_append h4 supRows_row1669
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 7 := rangeAll_append h5 supRows_row1670
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 8 := rangeAll_append h6 supRows_row1671
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 9 := rangeAll_append h7 supRows_row1672
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 10 := rangeAll_append h8 supRows_row1673
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 11 := rangeAll_append h9 supRows_row1674
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 12 := rangeAll_append h10 supRows_row1675
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 13 := rangeAll_append h11 supRows_row1676
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 14 := rangeAll_append h12 supRows_row1677
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 15 := rangeAll_append h13 supRows_row1678
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1664 16 := rangeAll_append h14 supRows_row1679
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
