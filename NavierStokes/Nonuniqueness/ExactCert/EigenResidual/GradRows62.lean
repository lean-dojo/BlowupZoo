/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows54
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 992 to 1007 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
864 to 879 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row992` to `gradRows_row1007` (one example): one row each.
* `gradRows_block992` (one example): the rows `992` to `1007` together.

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

/-- The node test of the row `j = 992` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row992 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 992 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 993` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row993 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 993 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 994` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row994 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 994 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 995` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row995 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 995 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 996` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row996 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 996 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 997` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row997 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 997 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 998` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row998 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 998 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 999` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row999 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 999 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1000` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1000 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1000 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1001` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1001 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1001 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1002` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1002 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1002 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1003` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1003 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1003 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1004` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1004 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1004 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1005` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1005 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1005 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1006` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1006 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1006 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1007` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1007 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1007 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `992 ≤ j < 1008` pass. -/
theorem gradRows_block992 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 992 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 2 := rangeAll_append gradRows_row992 gradRows_row993
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 3 := rangeAll_append h1 gradRows_row994
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 4 := rangeAll_append h2 gradRows_row995
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 5 := rangeAll_append h3 gradRows_row996
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 6 := rangeAll_append h4 gradRows_row997
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 7 := rangeAll_append h5 gradRows_row998
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 8 := rangeAll_append h6 gradRows_row999
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 9 := rangeAll_append h7 gradRows_row1000
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 10 := rangeAll_append h8 gradRows_row1001
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 11 := rangeAll_append h9 gradRows_row1002
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 12 := rangeAll_append h10 gradRows_row1003
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 13 := rangeAll_append h11 gradRows_row1004
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 14 := rangeAll_append h12 gradRows_row1005
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 15 := rangeAll_append h13 gradRows_row1006
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      992 16 := rangeAll_append h14 gradRows_row1007
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
