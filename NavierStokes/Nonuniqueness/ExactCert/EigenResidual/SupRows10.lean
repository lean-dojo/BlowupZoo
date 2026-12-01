/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows4
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 160 to 175 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 64 to 79 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row160` to `supRows_row175` (one example): one row each.
* `supRows_block160` (one example): the rows `160` to `175` together.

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

/-- The node test of the row `j = 160` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row160 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 160 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 161` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row161 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 161 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 162` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row162 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 162 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 163` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row163 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 163 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 164` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row164 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 164 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 165` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row165 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 165 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 166` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row166 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 166 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 167` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row167 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 167 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 168` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row168 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 168 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 169` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row169 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 169 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 170` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row170 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 170 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 171` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row171 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 171 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 172` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row172 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 172 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 173` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row173 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 173 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 174` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row174 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 174 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 175` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row175 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 175 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `160 ≤ j < 176` pass. -/
theorem supRows_block160 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 160 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 2 := rangeAll_append supRows_row160 supRows_row161
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 3 := rangeAll_append h1 supRows_row162
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 4 := rangeAll_append h2 supRows_row163
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 5 := rangeAll_append h3 supRows_row164
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 6 := rangeAll_append h4 supRows_row165
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 7 := rangeAll_append h5 supRows_row166
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 8 := rangeAll_append h6 supRows_row167
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 9 := rangeAll_append h7 supRows_row168
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 10 := rangeAll_append h8 supRows_row169
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 11 := rangeAll_append h9 supRows_row170
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 12 := rangeAll_append h10 supRows_row171
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 13 := rangeAll_append h11 supRows_row172
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 14 := rangeAll_append h12 supRows_row173
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 15 := rangeAll_append h13 supRows_row174
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      160 16 := rangeAll_append h14 supRows_row175
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
