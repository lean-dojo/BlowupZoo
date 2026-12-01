/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows112
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1920 to 1935 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1792 to 1807 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1920` to `gradRows_row1935` (one example): one row each.
* `gradRows_block1920` (one example): the rows `1920` to `1935` together.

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

/-- The node test of the row `j = 1920` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1920 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1920 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1921` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1921 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1921 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1922` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1922 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1922 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1923` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1923 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1923 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1924` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1924 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1924 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1925` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1925 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1925 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1926` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1926 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1926 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1927` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1927 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1927 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1928` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1928 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1928 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1929` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1929 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1929 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1930` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1930 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1930 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1931` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1931 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1931 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1932` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1932 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1932 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1933` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1933 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1933 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1934` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1934 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1934 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1935` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1935 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1935 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1920 ≤ j < 1936` pass. -/
theorem gradRows_block1920 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1920 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 2 := rangeAll_append gradRows_row1920 gradRows_row1921
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 3 := rangeAll_append h1 gradRows_row1922
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 4 := rangeAll_append h2 gradRows_row1923
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 5 := rangeAll_append h3 gradRows_row1924
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 6 := rangeAll_append h4 gradRows_row1925
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 7 := rangeAll_append h5 gradRows_row1926
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 8 := rangeAll_append h6 gradRows_row1927
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 9 := rangeAll_append h7 gradRows_row1928
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 10 := rangeAll_append h8 gradRows_row1929
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 11 := rangeAll_append h9 gradRows_row1930
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 12 := rangeAll_append h10 gradRows_row1931
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 13 := rangeAll_append h11 gradRows_row1932
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 14 := rangeAll_append h12 gradRows_row1933
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 15 := rangeAll_append h13 gradRows_row1934
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1920 16 := rangeAll_append h14 gradRows_row1935
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
