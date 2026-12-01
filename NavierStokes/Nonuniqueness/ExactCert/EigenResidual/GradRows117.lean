/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows109
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1872 to 1887 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1744 to 1759 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1872` to `gradRows_row1887` (one example): one row each.
* `gradRows_block1872` (one example): the rows `1872` to `1887` together.

## Relations

The test is `gradRowCheckAt` of `EigenResidual.GradProgram`. The row checks of (4.66) and the node
tests of (4.68) have the same form of modules (`Rows*`, `SupRows*`). `EigenResidual.GradRows` joins
the blocks, and `EigenResidual.GradNode` says what a passing test gives.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The node test of the row `j = 1872` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1872 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1872 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1873` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1873 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1873 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1874` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1874 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1874 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1875` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1875 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1875 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1876` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1876 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1876 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1877` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1877 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1877 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1878` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1878 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1878 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1879` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1879 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1879 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1880` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1880 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1880 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1881` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1881 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1881 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1882` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1882 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1882 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1883` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1883 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1883 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1884` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1884 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1884 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1885` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1885 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1885 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1886` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1886 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1886 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1887` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1887 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1887 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1872 ≤ j < 1888` pass. -/
theorem gradRows_block1872 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1872 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 2 := rangeAll_append gradRows_row1872 gradRows_row1873
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 3 := rangeAll_append h1 gradRows_row1874
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 4 := rangeAll_append h2 gradRows_row1875
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 5 := rangeAll_append h3 gradRows_row1876
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 6 := rangeAll_append h4 gradRows_row1877
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 7 := rangeAll_append h5 gradRows_row1878
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 8 := rangeAll_append h6 gradRows_row1879
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 9 := rangeAll_append h7 gradRows_row1880
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 10 := rangeAll_append h8 gradRows_row1881
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 11 := rangeAll_append h9 gradRows_row1882
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 12 := rangeAll_append h10 gradRows_row1883
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 13 := rangeAll_append h11 gradRows_row1884
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 14 := rangeAll_append h12 gradRows_row1885
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 15 := rangeAll_append h13 gradRows_row1886
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1872 16 := rangeAll_append h14 gradRows_row1887
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
