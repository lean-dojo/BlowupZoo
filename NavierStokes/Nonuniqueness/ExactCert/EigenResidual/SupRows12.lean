/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows6
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 192 to 207 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 96 to 111 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row192` to `supRows_row207` (one example): one row each.
* `supRows_block192` (one example): the rows `192` to `207` together.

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

/-- The node test of the row `j = 192` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row192 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 192 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 193` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row193 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 193 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 194` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row194 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 194 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 195` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row195 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 195 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 196` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row196 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 196 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 197` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row197 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 197 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 198` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row198 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 198 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 199` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row199 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 199 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 200` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row200 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 200 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 201` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row201 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 201 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 202` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row202 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 202 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 203` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row203 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 203 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 204` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row204 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 204 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 205` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row205 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 205 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 206` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row206 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 206 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 207` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row207 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 207 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `192 ≤ j < 208` pass. -/
theorem supRows_block192 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 192 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 2 := rangeAll_append supRows_row192 supRows_row193
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 3 := rangeAll_append h1 supRows_row194
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 4 := rangeAll_append h2 supRows_row195
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 5 := rangeAll_append h3 supRows_row196
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 6 := rangeAll_append h4 supRows_row197
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 7 := rangeAll_append h5 supRows_row198
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 8 := rangeAll_append h6 supRows_row199
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 9 := rangeAll_append h7 supRows_row200
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 10 := rangeAll_append h8 supRows_row201
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 11 := rangeAll_append h9 supRows_row202
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 12 := rangeAll_append h10 supRows_row203
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 13 := rangeAll_append h11 supRows_row204
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 14 := rangeAll_append h12 supRows_row205
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 15 := rangeAll_append h13 supRows_row206
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      192 16 := rangeAll_append h14 supRows_row207
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
