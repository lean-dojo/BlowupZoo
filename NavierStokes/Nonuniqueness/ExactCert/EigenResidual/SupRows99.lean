/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows93
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1584 to 1599 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1488 to 1503 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1584` to `supRows_row1599` (one example): one row each.
* `supRows_block1584` (one example): the rows `1584` to `1599` together.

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

/-- The node test of the row `j = 1584` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1584 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1584 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1585` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1585 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1585 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1586` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1586 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1586 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1587` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1587 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1587 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1588` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1588 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1588 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1589` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1589 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1589 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1590` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1590 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1590 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1591` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1591 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1591 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1592` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1592 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1592 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1593` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1593 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1593 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1594` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1594 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1594 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1595` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1595 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1595 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1596` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1596 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1596 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1597` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1597 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1597 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1598` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1598 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1598 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1599` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1599 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1599 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1584 ≤ j < 1600` pass. -/
theorem supRows_block1584 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1584 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 2 := rangeAll_append supRows_row1584 supRows_row1585
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 3 := rangeAll_append h1 supRows_row1586
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 4 := rangeAll_append h2 supRows_row1587
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 5 := rangeAll_append h3 supRows_row1588
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 6 := rangeAll_append h4 supRows_row1589
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 7 := rangeAll_append h5 supRows_row1590
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 8 := rangeAll_append h6 supRows_row1591
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 9 := rangeAll_append h7 supRows_row1592
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 10 := rangeAll_append h8 supRows_row1593
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 11 := rangeAll_append h9 supRows_row1594
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 12 := rangeAll_append h10 supRows_row1595
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 13 := rangeAll_append h11 supRows_row1596
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 14 := rangeAll_append h12 supRows_row1597
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 15 := rangeAll_append h13 supRows_row1598
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1584 16 := rangeAll_append h14 supRows_row1599
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
