/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows108
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1824 to 1839 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1728 to 1743 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1824` to `supRows_row1839` (one example): one row each.
* `supRows_block1824` (one example): the rows `1824` to `1839` together.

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

/-- The node test of the row `j = 1824` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1824 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1824 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1825` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1825 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1825 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1826` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1826 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1826 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1827` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1827 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1827 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1828` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1828 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1828 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1829` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1829 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1829 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1830` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1830 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1830 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1831` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1831 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1831 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1832` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1832 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1832 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1833` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1833 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1833 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1834` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1834 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1834 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1835` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1835 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1835 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1836` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1836 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1836 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1837` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1837 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1837 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1838` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1838 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1838 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1839` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1839 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1839 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1824 ≤ j < 1840` pass. -/
theorem supRows_block1824 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1824 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 2 := rangeAll_append supRows_row1824 supRows_row1825
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 3 := rangeAll_append h1 supRows_row1826
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 4 := rangeAll_append h2 supRows_row1827
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 5 := rangeAll_append h3 supRows_row1828
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 6 := rangeAll_append h4 supRows_row1829
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 7 := rangeAll_append h5 supRows_row1830
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 8 := rangeAll_append h6 supRows_row1831
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 9 := rangeAll_append h7 supRows_row1832
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 10 := rangeAll_append h8 supRows_row1833
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 11 := rangeAll_append h9 supRows_row1834
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 12 := rangeAll_append h10 supRows_row1835
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 13 := rangeAll_append h11 supRows_row1836
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 14 := rangeAll_append h12 supRows_row1837
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 15 := rangeAll_append h13 supRows_row1838
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1824 16 := rangeAll_append h14 supRows_row1839
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
