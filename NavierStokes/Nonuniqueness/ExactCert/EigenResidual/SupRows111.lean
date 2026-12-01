/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows105
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1776 to 1791 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1680 to 1695 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1776` to `supRows_row1791` (one example): one row each.
* `supRows_block1776` (one example): the rows `1776` to `1791` together.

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

/-- The node test of the row `j = 1776` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1776 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1776 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1777` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1777 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1777 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1778` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1778 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1778 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1779` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1779 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1779 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1780` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1780 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1780 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1781` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1781 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1781 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1782` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1782 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1782 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1783` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1783 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1783 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1784` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1784 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1784 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1785` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1785 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1785 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1786` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1786 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1786 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1787` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1787 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1787 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1788` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1788 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1788 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1789` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1789 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1789 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1790` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1790 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1790 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1791` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1791 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1791 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1776 ≤ j < 1792` pass. -/
theorem supRows_block1776 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1776 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 2 := rangeAll_append supRows_row1776 supRows_row1777
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 3 := rangeAll_append h1 supRows_row1778
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 4 := rangeAll_append h2 supRows_row1779
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 5 := rangeAll_append h3 supRows_row1780
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 6 := rangeAll_append h4 supRows_row1781
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 7 := rangeAll_append h5 supRows_row1782
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 8 := rangeAll_append h6 supRows_row1783
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 9 := rangeAll_append h7 supRows_row1784
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 10 := rangeAll_append h8 supRows_row1785
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 11 := rangeAll_append h9 supRows_row1786
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 12 := rangeAll_append h10 supRows_row1787
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 13 := rangeAll_append h11 supRows_row1788
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 14 := rangeAll_append h12 supRows_row1789
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 15 := rangeAll_append h13 supRows_row1790
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1776 16 := rangeAll_append h14 supRows_row1791
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
