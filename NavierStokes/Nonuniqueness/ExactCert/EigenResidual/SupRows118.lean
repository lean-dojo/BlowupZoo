/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows112
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1888 to 1903 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1792 to 1807 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1888` to `supRows_row1903` (one example): one row each.
* `supRows_block1888` (one example): the rows `1888` to `1903` together.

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

/-- The node test of the row `j = 1888` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1888 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1888 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1889` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1889 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1889 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1890` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1890 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1890 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1891` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1891 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1891 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1892` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1892 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1892 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1893` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1893 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1893 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1894` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1894 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1894 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1895` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1895 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1895 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1896` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1896 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1896 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1897` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1897 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1897 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1898` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1898 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1898 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1899` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1899 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1899 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1900` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1900 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1900 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1901` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1901 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1901 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1902` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1902 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1902 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1903` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1903 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1903 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1888 ≤ j < 1904` pass. -/
theorem supRows_block1888 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1888 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 2 := rangeAll_append supRows_row1888 supRows_row1889
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 3 := rangeAll_append h1 supRows_row1890
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 4 := rangeAll_append h2 supRows_row1891
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 5 := rangeAll_append h3 supRows_row1892
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 6 := rangeAll_append h4 supRows_row1893
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 7 := rangeAll_append h5 supRows_row1894
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 8 := rangeAll_append h6 supRows_row1895
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 9 := rangeAll_append h7 supRows_row1896
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 10 := rangeAll_append h8 supRows_row1897
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 11 := rangeAll_append h9 supRows_row1898
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 12 := rangeAll_append h10 supRows_row1899
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 13 := rangeAll_append h11 supRows_row1900
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 14 := rangeAll_append h12 supRows_row1901
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 15 := rangeAll_append h13 supRows_row1902
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1888 16 := rangeAll_append h14 supRows_row1903
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
