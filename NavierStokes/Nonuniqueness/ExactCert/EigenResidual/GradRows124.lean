/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows116
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 1984 to 1999 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
1856 to 1871 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row1984` to `gradRows_row1999` (one example): one row each.
* `gradRows_block1984` (one example): the rows `1984` to `1999` together.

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

/-- The node test of the row `j = 1984` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1984 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1984 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1985` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1985 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1985 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1986` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1986 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1986 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1987` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1987 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1987 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1988` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1988 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1988 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1989` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1989 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1989 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1990` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1990 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1990 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1991` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1991 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1991 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1992` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1992 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1992 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1993` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1993 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1993 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1994` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1994 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1994 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1995` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1995 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1995 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1996` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1996 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1996 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1997` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1997 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1997 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1998` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1998 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1998 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1999` passes: for both signs of the part of column 0 the sum of
the squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row1999 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1999 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1984 ≤ j < 2000` pass. -/
theorem gradRows_block1984 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 1984 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 2 := rangeAll_append gradRows_row1984 gradRows_row1985
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 3 := rangeAll_append h1 gradRows_row1986
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 4 := rangeAll_append h2 gradRows_row1987
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 5 := rangeAll_append h3 gradRows_row1988
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 6 := rangeAll_append h4 gradRows_row1989
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 7 := rangeAll_append h5 gradRows_row1990
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 8 := rangeAll_append h6 gradRows_row1991
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 9 := rangeAll_append h7 gradRows_row1992
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 10 := rangeAll_append h8 gradRows_row1993
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 11 := rangeAll_append h9 gradRows_row1994
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 12 := rangeAll_append h10 gradRows_row1995
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 13 := rangeAll_append h11 gradRows_row1996
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 14 := rangeAll_append h12 gradRows_row1997
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 15 := rangeAll_append h13 gradRows_row1998
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      1984 16 := rangeAll_append h14 gradRows_row1999
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
