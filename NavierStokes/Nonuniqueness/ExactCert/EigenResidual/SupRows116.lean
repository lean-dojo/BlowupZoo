/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows110
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1856 to 1871 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1760 to 1775 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1856` to `supRows_row1871` (one example): one row each.
* `supRows_block1856` (one example): the rows `1856` to `1871` together.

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

/-- The node test of the row `j = 1856` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1856 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1856 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1857` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1857 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1857 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1858` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1858 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1858 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1859` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1859 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1859 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1860` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1860 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1860 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1861` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1861 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1861 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1862` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1862 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1862 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1863` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1863 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1863 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1864` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1864 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1864 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1865` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1865 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1865 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1866` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1866 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1866 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1867` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1867 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1867 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1868` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1868 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1868 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1869` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1869 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1869 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1870` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1870 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1870 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1871` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1871 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1871 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1856 ≤ j < 1872` pass. -/
theorem supRows_block1856 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1856 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 2 := rangeAll_append supRows_row1856 supRows_row1857
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 3 := rangeAll_append h1 supRows_row1858
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 4 := rangeAll_append h2 supRows_row1859
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 5 := rangeAll_append h3 supRows_row1860
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 6 := rangeAll_append h4 supRows_row1861
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 7 := rangeAll_append h5 supRows_row1862
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 8 := rangeAll_append h6 supRows_row1863
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 9 := rangeAll_append h7 supRows_row1864
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 10 := rangeAll_append h8 supRows_row1865
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 11 := rangeAll_append h9 supRows_row1866
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 12 := rangeAll_append h10 supRows_row1867
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 13 := rangeAll_append h11 supRows_row1868
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 14 := rangeAll_append h12 supRows_row1869
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 15 := rangeAll_append h13 supRows_row1870
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1856 16 := rangeAll_append h14 supRows_row1871
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
