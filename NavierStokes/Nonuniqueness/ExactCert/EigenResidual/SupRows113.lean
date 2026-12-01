/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows107
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1808 to 1823 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1712 to 1727 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1808` to `supRows_row1823` (one example): one row each.
* `supRows_block1808` (one example): the rows `1808` to `1823` together.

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

/-- The node test of the row `j = 1808` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1808 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1808 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1809` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1809 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1809 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1810` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1810 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1810 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1811` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1811 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1811 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1812` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1812 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1812 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1813` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1813 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1813 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1814` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1814 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1814 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1815` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1815 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1815 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1816` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1816 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1816 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1817` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1817 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1817 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1818` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1818 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1818 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1819` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1819 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1819 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1820` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1820 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1820 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1821` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1821 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1821 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1822` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1822 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1822 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1823` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1823 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1823 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1808 ≤ j < 1824` pass. -/
theorem supRows_block1808 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1808 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 2 := rangeAll_append supRows_row1808 supRows_row1809
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 3 := rangeAll_append h1 supRows_row1810
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 4 := rangeAll_append h2 supRows_row1811
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 5 := rangeAll_append h3 supRows_row1812
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 6 := rangeAll_append h4 supRows_row1813
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 7 := rangeAll_append h5 supRows_row1814
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 8 := rangeAll_append h6 supRows_row1815
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 9 := rangeAll_append h7 supRows_row1816
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 10 := rangeAll_append h8 supRows_row1817
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 11 := rangeAll_append h9 supRows_row1818
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 12 := rangeAll_append h10 supRows_row1819
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 13 := rangeAll_append h11 supRows_row1820
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 14 := rangeAll_append h12 supRows_row1821
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 15 := rangeAll_append h13 supRows_row1822
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1808 16 := rangeAll_append h14 supRows_row1823
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
