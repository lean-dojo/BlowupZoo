/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows108
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1856 to 1871 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1728 to 1743 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1856` to `gradRows_row1871` (one example): one row each.
* `gradRows_block1856` (one example): the rows `1856` to `1871` together.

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

/-- The node test of the row `j = 1856` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1856 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1856 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1857` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1857 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1857 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1858` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1858 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1858 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1859` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1859 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1859 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1860` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1860 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1860 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1861` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1861 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1861 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1862` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1862 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1862 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1863` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1863 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1863 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1864` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1864 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1864 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1865` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1865 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1865 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1866` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1866 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1866 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1867` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1867 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1867 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1868` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1868 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1868 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1869` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1869 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1869 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1870` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1870 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1870 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1871` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1871 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1871 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1856 ≤ j < 1872` pass. -/
theorem gradRows_block1856 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1856 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 2 := rangeAll_append gradRows_row1856 gradRows_row1857
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 3 := rangeAll_append h1 gradRows_row1858
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 4 := rangeAll_append h2 gradRows_row1859
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 5 := rangeAll_append h3 gradRows_row1860
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 6 := rangeAll_append h4 gradRows_row1861
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 7 := rangeAll_append h5 gradRows_row1862
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 8 := rangeAll_append h6 gradRows_row1863
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 9 := rangeAll_append h7 gradRows_row1864
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 10 := rangeAll_append h8 gradRows_row1865
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 11 := rangeAll_append h9 gradRows_row1866
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 12 := rangeAll_append h10 gradRows_row1867
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 13 := rangeAll_append h11 gradRows_row1868
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 14 := rangeAll_append h12 gradRows_row1869
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 15 := rangeAll_append h13 gradRows_row1870
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1856 16 := rangeAll_append h14 gradRows_row1871
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
