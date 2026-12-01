/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows20
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 416 to 431 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 320 to 335 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row416` to `supRows_row431` (one example): one row each.
* `supRows_block416` (one example): the rows `416` to `431` together.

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

/-- The node test of the row `j = 416` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row416 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 416 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 417` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row417 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 417 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 418` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row418 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 418 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 419` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row419 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 419 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 420` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row420 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 420 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 421` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row421 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 421 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 422` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row422 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 422 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 423` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row423 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 423 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 424` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row424 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 424 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 425` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row425 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 425 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 426` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row426 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 426 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 427` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row427 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 427 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 428` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row428 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 428 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 429` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row429 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 429 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 430` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row430 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 430 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 431` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row431 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 431 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `416 ≤ j < 432` pass. -/
theorem supRows_block416 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 416 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 2 := rangeAll_append supRows_row416 supRows_row417
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 3 := rangeAll_append h1 supRows_row418
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 4 := rangeAll_append h2 supRows_row419
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 5 := rangeAll_append h3 supRows_row420
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 6 := rangeAll_append h4 supRows_row421
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 7 := rangeAll_append h5 supRows_row422
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 8 := rangeAll_append h6 supRows_row423
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 9 := rangeAll_append h7 supRows_row424
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 10 := rangeAll_append h8 supRows_row425
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 11 := rangeAll_append h9 supRows_row426
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 12 := rangeAll_append h10 supRows_row427
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 13 := rangeAll_append h11 supRows_row428
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 14 := rangeAll_append h12 supRows_row429
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 15 := rangeAll_append h13 supRows_row430
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      416 16 := rangeAll_append h14 supRows_row431
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
