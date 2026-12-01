/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows60
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 1056 to 1071 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 960 to 975 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row1056` to `supRows_row1071` (one example): one row each.
* `supRows_block1056` (one example): the rows `1056` to `1071` together.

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

/-- The node test of the row `j = 1056` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1056 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1056 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1057` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1057 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1057 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1058` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1058 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1058 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1059` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1059 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1059 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1060` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1060 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1060 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1061` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1061 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1061 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1062` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1062 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1062 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1063` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1063 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1063 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1064` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1064 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1064 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1065` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1065 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1065 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1066` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1066 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1066 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1067` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1067 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1067 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1068` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1068 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1068 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1069` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1069 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1069 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1070` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1070 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1070 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 1071` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row1071 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1071 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `1056 ≤ j < 1072` pass. -/
theorem supRows_block1056 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 1056 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 2 := rangeAll_append supRows_row1056 supRows_row1057
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 3 := rangeAll_append h1 supRows_row1058
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 4 := rangeAll_append h2 supRows_row1059
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 5 := rangeAll_append h3 supRows_row1060
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 6 := rangeAll_append h4 supRows_row1061
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 7 := rangeAll_append h5 supRows_row1062
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 8 := rangeAll_append h6 supRows_row1063
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 9 := rangeAll_append h7 supRows_row1064
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 10 := rangeAll_append h8 supRows_row1065
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 11 := rangeAll_append h9 supRows_row1066
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 12 := rangeAll_append h10 supRows_row1067
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 13 := rangeAll_append h11 supRows_row1068
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 14 := rangeAll_append h12 supRows_row1069
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 15 := rangeAll_append h13 supRows_row1070
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      1056 16 := rangeAll_append h14 supRows_row1071
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
