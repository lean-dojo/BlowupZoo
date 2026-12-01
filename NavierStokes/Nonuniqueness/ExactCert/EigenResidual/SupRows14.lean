/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows8
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 224 to 239 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 128 to 143 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row224` to `supRows_row239` (one example): one row each.
* `supRows_block224` (one example): the rows `224` to `239` together.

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

/-- The node test of the row `j = 224` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row224 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 224 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 225` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row225 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 225 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 226` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row226 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 226 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 227` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row227 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 227 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 228` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row228 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 228 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 229` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row229 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 229 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 230` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row230 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 230 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 231` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row231 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 231 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 232` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row232 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 232 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 233` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row233 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 233 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 234` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row234 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 234 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 235` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row235 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 235 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 236` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row236 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 236 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 237` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row237 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 237 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 238` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row238 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 238 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 239` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row239 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 239 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `224 ≤ j < 240` pass. -/
theorem supRows_block224 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 224 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 2 := rangeAll_append supRows_row224 supRows_row225
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 3 := rangeAll_append h1 supRows_row226
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 4 := rangeAll_append h2 supRows_row227
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 5 := rangeAll_append h3 supRows_row228
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 6 := rangeAll_append h4 supRows_row229
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 7 := rangeAll_append h5 supRows_row230
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 8 := rangeAll_append h6 supRows_row231
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 9 := rangeAll_append h7 supRows_row232
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 10 := rangeAll_append h8 supRows_row233
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 11 := rangeAll_append h9 supRows_row234
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 12 := rangeAll_append h10 supRows_row235
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 13 := rangeAll_append h11 supRows_row236
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 14 := rangeAll_append h12 supRows_row237
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 15 := rangeAll_append h13 supRows_row238
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      224 16 := rangeAll_append h14 supRows_row239
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
