/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows50
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradProgram -- shake: keep

/-!
# Rows 928 to 943 of the node test of the gradient of the November eigenfunction

## Motivation

Is the gradient of the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the nine entries of the gradient in the
spherical frame at 706 nodes in `θ`, every second node of the row, for both signs of the part of
column 0, and compares the sum of their squares at each node with the threshold that stands for the
Frobenius norm `0.039`. There is one declaration for each row, checked one after the other, so that
the kernel releases the numbers of a row before the next. This module imports the module of the rows
800 to 815 only to be built after it: the 8 chains of modules keep the number of tests that run at
the same time at 8.

## Main results

* `gradRows_row928` to `gradRows_row943` (one example): one row each.
* `gradRows_block928` (one example): the rows `928` to `943` together.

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

/-- The node test of the row `j = 928` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row928 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 928 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 929` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row929 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 929 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 930` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row930 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 930 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 931` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row931 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 931 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 932` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row932 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 932 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 933` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row933 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 933 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 934` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row934 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 934 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 935` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row935 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 935 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 936` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row936 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 936 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 937` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row937 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 937 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 938` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row938 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 938 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 939` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row939 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 939 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 940` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row940 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 940 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 941` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row941 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 941 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 942` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row942 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 942 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 943` passes: for both signs of the part of column 0 the sum of the
squares of the nine entries of `22` times the gradient of the program values is at most
`(22 · 0.039)²` at every second node of the row `β_j = j π / 4016`. -/
theorem gradRows_row943 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 943 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `928 ≤ j < 944` pass. -/
theorem gradRows_block928 :
    RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true) 928 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 2 := rangeAll_append gradRows_row928 gradRows_row929
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 3 := rangeAll_append h1 gradRows_row930
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 4 := rangeAll_append h2 gradRows_row931
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 5 := rangeAll_append h3 gradRows_row932
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 6 := rangeAll_append h4 gradRows_row933
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 7 := rangeAll_append h5 gradRows_row934
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 8 := rangeAll_append h6 gradRows_row935
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 9 := rangeAll_append h7 gradRows_row936
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 10 := rangeAll_append h8 gradRows_row937
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 11 := rangeAll_append h9 gradRows_row938
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 12 := rangeAll_append h10 gradRows_row939
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 13 := rangeAll_append h11 gradRows_row940
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 14 := rangeAll_append h12 gradRows_row941
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 15 := rangeAll_append h13 gradRows_row942
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ gradRowCheckAt j = true)
      928 16 := rangeAll_append h14 gradRows_row943
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
