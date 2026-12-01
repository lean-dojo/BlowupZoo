/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows1
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 112 to 127 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 16 to 31 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row112` to `supRows_row127` (one example): one row each.
* `supRows_block112` (one example): the rows `112` to `127` together.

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

/-- The node test of the row `j = 112` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row112 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 112 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 113` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row113 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 113 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 114` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row114 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 114 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 115` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row115 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 115 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 116` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row116 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 116 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 117` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row117 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 117 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 118` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row118 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 118 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 119` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row119 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 119 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 120` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row120 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 120 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 121` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row121 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 121 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 122` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row122 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 122 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 123` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row123 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 123 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 124` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row124 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 124 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 125` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row125 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 125 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 126` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row126 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 126 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 127` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row127 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 127 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `112 ≤ j < 128` pass. -/
theorem supRows_block112 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 112 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 2 := rangeAll_append supRows_row112 supRows_row113
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 3 := rangeAll_append h1 supRows_row114
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 4 := rangeAll_append h2 supRows_row115
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 5 := rangeAll_append h3 supRows_row116
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 6 := rangeAll_append h4 supRows_row117
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 7 := rangeAll_append h5 supRows_row118
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 8 := rangeAll_append h6 supRows_row119
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 9 := rangeAll_append h7 supRows_row120
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 10 := rangeAll_append h8 supRows_row121
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 11 := rangeAll_append h9 supRows_row122
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 12 := rangeAll_append h10 supRows_row123
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 13 := rangeAll_append h11 supRows_row124
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 14 := rangeAll_append h12 supRows_row125
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 15 := rangeAll_append h13 supRows_row126
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      112 16 := rangeAll_append h14 supRows_row127
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
