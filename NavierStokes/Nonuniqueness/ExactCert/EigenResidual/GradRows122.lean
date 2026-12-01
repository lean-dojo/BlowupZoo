/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows114
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1952 to 1967 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1824 to 1839 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1952` to `gradRows_row1967` (one example): one row each.
* `gradRows_block1952` (one example): the rows `1952` to `1967` together.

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

/-- The node test of the row `j = 1952` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1952 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1952 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1953` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1953 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1953 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1954` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1954 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1954 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1955` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1955 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1955 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1956` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1956 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1956 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1957` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1957 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1957 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1958` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1958 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1958 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1959` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1959 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1959 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1960` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1960 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1960 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1961` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1961 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1961 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1962` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1962 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1962 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1963` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1963 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1963 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1964` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1964 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1964 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1965` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1965 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1965 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1966` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1966 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1966 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1967` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1967 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1967 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1952 ≤ j < 1968` pass. -/
theorem gradRows_block1952 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1952 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 2 := rangeAll_append gradRows_row1952 gradRows_row1953
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 3 := rangeAll_append h1 gradRows_row1954
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 4 := rangeAll_append h2 gradRows_row1955
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 5 := rangeAll_append h3 gradRows_row1956
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 6 := rangeAll_append h4 gradRows_row1957
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 7 := rangeAll_append h5 gradRows_row1958
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 8 := rangeAll_append h6 gradRows_row1959
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 9 := rangeAll_append h7 gradRows_row1960
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 10 := rangeAll_append h8 gradRows_row1961
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 11 := rangeAll_append h9 gradRows_row1962
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 12 := rangeAll_append h10 gradRows_row1963
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 13 := rangeAll_append h11 gradRows_row1964
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 14 := rangeAll_append h12 gradRows_row1965
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 15 := rangeAll_append h13 gradRows_row1966
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1952 16 := rangeAll_append h14 gradRows_row1967
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
