/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows110
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1888 to 1903 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1760 to 1775 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1888` to `gradRows_row1903` (one example): one row each.
* `gradRows_block1888` (one example): the rows `1888` to `1903` together.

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

/-- The node test of the row `j = 1888` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1888 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1888 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1889` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1889 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1889 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1890` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1890 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1890 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1891` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1891 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1891 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1892` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1892 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1892 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1893` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1893 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1893 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1894` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1894 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1894 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1895` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1895 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1895 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1896` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1896 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1896 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1897` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1897 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1897 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1898` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1898 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1898 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1899` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1899 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1899 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1900` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1900 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1900 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1901` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1901 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1901 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1902` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1902 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1902 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1903` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1903 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1903 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1888 ≤ j < 1904` pass. -/
theorem gradRows_block1888 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1888 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 2 := rangeAll_append gradRows_row1888 gradRows_row1889
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 3 := rangeAll_append h1 gradRows_row1890
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 4 := rangeAll_append h2 gradRows_row1891
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 5 := rangeAll_append h3 gradRows_row1892
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 6 := rangeAll_append h4 gradRows_row1893
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 7 := rangeAll_append h5 gradRows_row1894
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 8 := rangeAll_append h6 gradRows_row1895
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 9 := rangeAll_append h7 gradRows_row1896
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 10 := rangeAll_append h8 gradRows_row1897
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 11 := rangeAll_append h9 gradRows_row1898
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 12 := rangeAll_append h10 gradRows_row1899
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 13 := rangeAll_append h11 gradRows_row1900
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 14 := rangeAll_append h12 gradRows_row1901
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 15 := rangeAll_append h13 gradRows_row1902
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1888 16 := rangeAll_append h14 gradRows_row1903
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
