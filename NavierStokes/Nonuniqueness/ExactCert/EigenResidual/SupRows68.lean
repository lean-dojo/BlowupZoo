/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows62
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1088 to 1103 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 992 to 1007 only to be built after it: the 6 chains of modules keep the number of tests
that run at the same time at 6.

## Main results

* `supRows_row1088` to `supRows_row1103` (one example): one row each.
* `supRows_block1088` (one example): the rows `1088` to `1103` together.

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

/-- The node test of the row `j = 1088` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1088 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1088 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1089` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1089 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1089 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1090` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1090 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1090 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1091` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1091 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1091 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1092` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1092 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1092 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1093` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1093 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1093 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1094` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1094 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1094 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1095` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1095 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1095 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1096` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1096 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1096 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1097` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1097 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1097 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1098` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1098 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1098 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1099` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1099 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1099 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1100` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1100 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1100 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1101` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1101 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1101 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1102` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1102 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1102 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1103` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1103 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1103 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1088 ≤ j < 1104` pass. -/
theorem supRows_block1088 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1088 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 2 := rangeAll_append supRows_row1088 supRows_row1089
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 3 := rangeAll_append h1 supRows_row1090
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 4 := rangeAll_append h2 supRows_row1091
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 5 := rangeAll_append h3 supRows_row1092
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 6 := rangeAll_append h4 supRows_row1093
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 7 := rangeAll_append h5 supRows_row1094
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 8 := rangeAll_append h6 supRows_row1095
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 9 := rangeAll_append h7 supRows_row1096
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 10 := rangeAll_append h8 supRows_row1097
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 11 := rangeAll_append h9 supRows_row1098
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 12 := rangeAll_append h10 supRows_row1099
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 13 := rangeAll_append h11 supRows_row1100
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 14 := rangeAll_append h12 supRows_row1101
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 15 := rangeAll_append h13 supRows_row1102
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1088 16 := rangeAll_append h14 supRows_row1103
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
