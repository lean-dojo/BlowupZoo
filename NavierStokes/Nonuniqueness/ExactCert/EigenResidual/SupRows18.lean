/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows12
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 288 to 303 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 192 to 207 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row288` to `supRows_row303` (one example): one row each.
* `supRows_block288` (one example): the rows `288` to `303` together.

## Relations

The test is `supRowCheckAt` of `EigenResidual.SupProgram`. The row checks of (4.66) have the same
form of modules (`Rows*`). `EigenResidual.SupRows` joins the blocks, and `EigenResidual.SupNode`
says what a passing test gives.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The node test of the row `j = 288` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row288 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 288 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 289` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row289 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 289 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 290` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row290 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 290 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 291` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row291 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 291 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 292` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row292 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 292 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 293` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row293 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 293 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 294` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row294 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 294 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 295` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row295 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 295 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 296` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row296 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 296 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 297` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row297 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 297 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 298` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row298 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 298 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 299` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row299 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 299 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 300` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row300 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 300 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 301` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row301 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 301 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 302` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row302 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 302 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 303` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row303 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 303 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `288 ≤ j < 304` pass. -/
theorem supRows_block288 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 288 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 2 := rangeAll_append supRows_row288 supRows_row289
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 3 := rangeAll_append h1 supRows_row290
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 4 := rangeAll_append h2 supRows_row291
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 5 := rangeAll_append h3 supRows_row292
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 6 := rangeAll_append h4 supRows_row293
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 7 := rangeAll_append h5 supRows_row294
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 8 := rangeAll_append h6 supRows_row295
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 9 := rangeAll_append h7 supRows_row296
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 10 := rangeAll_append h8 supRows_row297
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 11 := rangeAll_append h9 supRows_row298
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 12 := rangeAll_append h10 supRows_row299
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 13 := rangeAll_append h11 supRows_row300
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 14 := rangeAll_append h12 supRows_row301
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 15 := rangeAll_append h13 supRows_row302
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      288 16 := rangeAll_append h14 supRows_row303
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
