/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows113
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1936 to 1951 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1808 to 1823 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1936` to `gradRows_row1951` (one example): one row each.
* `gradRows_block1936` (one example): the rows `1936` to `1951` together.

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

/-- The node test of the row `j = 1936` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1936 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1936 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1937` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1937 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1937 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1938` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1938 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1938 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1939` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1939 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1939 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1940` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1940 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1940 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1941` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1941 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1941 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1942` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1942 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1942 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1943` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1943 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1943 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1944` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1944 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1944 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1945` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1945 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1945 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1946` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1946 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1946 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1947` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1947 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1947 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1948` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1948 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1948 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1949` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1949 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1949 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1950` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1950 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1950 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1951` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1951 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1951 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1936 ≤ j < 1952` pass. -/
theorem gradRows_block1936 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1936 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 2 := rangeAll_append gradRows_row1936 gradRows_row1937
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 3 := rangeAll_append h1 gradRows_row1938
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 4 := rangeAll_append h2 gradRows_row1939
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 5 := rangeAll_append h3 gradRows_row1940
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 6 := rangeAll_append h4 gradRows_row1941
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 7 := rangeAll_append h5 gradRows_row1942
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 8 := rangeAll_append h6 gradRows_row1943
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 9 := rangeAll_append h7 gradRows_row1944
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 10 := rangeAll_append h8 gradRows_row1945
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 11 := rangeAll_append h9 gradRows_row1946
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 12 := rangeAll_append h10 gradRows_row1947
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 13 := rangeAll_append h11 gradRows_row1948
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 14 := rangeAll_append h12 gradRows_row1949
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 15 := rangeAll_append h13 gradRows_row1950
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1936 16 := rangeAll_append h14 gradRows_row1951
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
