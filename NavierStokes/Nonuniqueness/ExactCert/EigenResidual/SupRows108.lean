/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows102
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1728 to 1743 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1632 to 1647 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1728` to `supRows_row1743` (one example): one row each.
* `supRows_block1728` (one example): the rows `1728` to `1743` together.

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

/-- The node test of the row `j = 1728` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1728 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1728 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1729` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1729 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1729 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1730` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1730 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1730 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1731` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1731 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1731 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1732` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1732 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1732 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1733` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1733 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1733 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1734` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1734 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1734 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1735` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1735 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1735 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1736` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1736 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1736 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1737` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1737 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1737 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1738` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1738 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1738 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1739` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1739 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1739 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1740` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1740 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1740 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1741` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1741 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1741 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1742` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1742 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1742 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1743` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1743 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1743 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1728 ≤ j < 1744` pass. -/
theorem supRows_block1728 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1728 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 2 := rangeAll_append supRows_row1728 supRows_row1729
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 3 := rangeAll_append h1 supRows_row1730
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 4 := rangeAll_append h2 supRows_row1731
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 5 := rangeAll_append h3 supRows_row1732
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 6 := rangeAll_append h4 supRows_row1733
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 7 := rangeAll_append h5 supRows_row1734
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 8 := rangeAll_append h6 supRows_row1735
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 9 := rangeAll_append h7 supRows_row1736
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 10 := rangeAll_append h8 supRows_row1737
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 11 := rangeAll_append h9 supRows_row1738
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 12 := rangeAll_append h10 supRows_row1739
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 13 := rangeAll_append h11 supRows_row1740
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 14 := rangeAll_append h12 supRows_row1741
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 15 := rangeAll_append h13 supRows_row1742
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1728 16 := rangeAll_append h14 supRows_row1743
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
