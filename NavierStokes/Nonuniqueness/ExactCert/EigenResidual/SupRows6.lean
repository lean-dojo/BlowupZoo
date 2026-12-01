/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows0
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 96 to 111 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 0 to 15 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row96` to `supRows_row111` (one example): one row each.
* `supRows_block96` (one example): the rows `96` to `111` together.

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

/-- The node test of the row `j = 96` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row96 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 96 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 97` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row97 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 97 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 98` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row98 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 98 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 99` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row99 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 99 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 100` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row100 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 100 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 101` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row101 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 101 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 102` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row102 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 102 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 103` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row103 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 103 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 104` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row104 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 104 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 105` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row105 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 105 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 106` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row106 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 106 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 107` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row107 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 107 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 108` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row108 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 108 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 109` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row109 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 109 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 110` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row110 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 110 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 111` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row111 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 111 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `96 ≤ j < 112` pass. -/
theorem supRows_block96 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 96 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 2 := rangeAll_append supRows_row96 supRows_row97
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 3 := rangeAll_append h1 supRows_row98
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 4 := rangeAll_append h2 supRows_row99
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 5 := rangeAll_append h3 supRows_row100
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 6 := rangeAll_append h4 supRows_row101
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 7 := rangeAll_append h5 supRows_row102
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 8 := rangeAll_append h6 supRows_row103
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 9 := rangeAll_append h7 supRows_row104
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 10 := rangeAll_append h8 supRows_row105
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 11 := rangeAll_append h9 supRows_row106
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 12 := rangeAll_append h10 supRows_row107
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 13 := rangeAll_append h11 supRows_row108
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 14 := rangeAll_append h12 supRows_row109
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 15 := rangeAll_append h13 supRows_row110
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      96 16 := rangeAll_append h14 supRows_row111
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
