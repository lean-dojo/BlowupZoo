/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows115
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1968 to 1983 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1840 to 1855 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1968` to `gradRows_row1983` (one example): one row each.
* `gradRows_block1968` (one example): the rows `1968` to `1983` together.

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

/-- The node test of the row `j = 1968` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1968 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1968 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1969` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1969 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1969 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1970` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1970 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1970 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1971` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1971 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1971 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1972` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1972 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1972 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1973` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1973 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1973 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1974` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1974 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1974 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1975` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1975 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1975 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1976` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1976 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1976 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1977` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1977 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1977 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1978` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1978 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1978 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1979` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1979 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1979 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1980` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1980 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1980 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1981` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1981 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1981 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1982` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1982 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1982 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1983` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1983 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1983 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1968 ≤ j < 1984` pass. -/
theorem gradRows_block1968 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1968 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 2 := rangeAll_append gradRows_row1968 gradRows_row1969
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 3 := rangeAll_append h1 gradRows_row1970
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 4 := rangeAll_append h2 gradRows_row1971
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 5 := rangeAll_append h3 gradRows_row1972
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 6 := rangeAll_append h4 gradRows_row1973
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 7 := rangeAll_append h5 gradRows_row1974
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 8 := rangeAll_append h6 gradRows_row1975
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 9 := rangeAll_append h7 gradRows_row1976
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 10 := rangeAll_append h8 gradRows_row1977
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 11 := rangeAll_append h9 gradRows_row1978
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 12 := rangeAll_append h10 gradRows_row1979
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 13 := rangeAll_append h11 gradRows_row1980
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 14 := rangeAll_append h12 gradRows_row1981
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 15 := rangeAll_append h13 gradRows_row1982
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1968 16 := rangeAll_append h14 gradRows_row1983
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
