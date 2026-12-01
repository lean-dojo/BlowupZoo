/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows64
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1120 to 1135 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 1024 to 1039 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1120` to `supRows_row1135` (one example): one row each.
* `supRows_block1120` (one example): the rows `1120` to `1135` together.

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

/-- The node test of the row `j = 1120` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1120 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1120 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1121` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1121 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1121 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1122` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1122 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1122 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1123` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1123 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1123 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1124` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1124 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1124 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1125` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1125 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1125 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1126` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1126 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1126 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1127` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1127 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1127 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1128` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1128 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1128 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1129` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1129 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1129 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1130` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1130 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1130 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1131` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1131 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1131 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1132` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1132 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1132 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1133` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1133 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1133 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1134` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1134 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1134 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1135` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1135 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1135 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1120 ≤ j < 1136` pass. -/
theorem supRows_block1120 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1120 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 2 := rangeAll_append supRows_row1120 supRows_row1121
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 3 := rangeAll_append h1 supRows_row1122
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 4 := rangeAll_append h2 supRows_row1123
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 5 := rangeAll_append h3 supRows_row1124
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 6 := rangeAll_append h4 supRows_row1125
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 7 := rangeAll_append h5 supRows_row1126
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 8 := rangeAll_append h6 supRows_row1127
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 9 := rangeAll_append h7 supRows_row1128
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 10 := rangeAll_append h8 supRows_row1129
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 11 := rangeAll_append h9 supRows_row1130
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 12 := rangeAll_append h10 supRows_row1131
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 13 := rangeAll_append h11 supRows_row1132
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 14 := rangeAll_append h12 supRows_row1133
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 15 := rangeAll_append h13 supRows_row1134
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1120 16 := rangeAll_append h14 supRows_row1135
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
