/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows25
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 496 to 511 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 400 to 415 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row496` to `supRows_row511` (one example): one row each.
* `supRows_block496` (one example): the rows `496` to `511` together.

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

/-- The node test of the row `j = 496` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row496 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 496 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 497` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row497 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 497 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 498` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row498 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 498 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 499` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row499 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 499 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 500` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row500 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 500 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 501` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row501 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 501 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 502` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row502 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 502 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 503` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row503 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 503 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 504` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row504 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 504 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 505` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row505 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 505 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 506` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row506 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 506 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 507` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row507 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 507 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 508` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row508 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 508 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 509` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row509 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 509 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 510` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row510 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 510 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 511` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row511 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 511 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `496 ≤ j < 512` pass. -/
theorem supRows_block496 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 496 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 2 := rangeAll_append supRows_row496 supRows_row497
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 3 := rangeAll_append h1 supRows_row498
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 4 := rangeAll_append h2 supRows_row499
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 5 := rangeAll_append h3 supRows_row500
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 6 := rangeAll_append h4 supRows_row501
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 7 := rangeAll_append h5 supRows_row502
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 8 := rangeAll_append h6 supRows_row503
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 9 := rangeAll_append h7 supRows_row504
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 10 := rangeAll_append h8 supRows_row505
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 11 := rangeAll_append h9 supRows_row506
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 12 := rangeAll_append h10 supRows_row507
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 13 := rangeAll_append h11 supRows_row508
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 14 := rangeAll_append h12 supRows_row509
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 15 := rangeAll_append h13 supRows_row510
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      496 16 := rangeAll_append h14 supRows_row511
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
