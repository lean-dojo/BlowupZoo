/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 48 to 63 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. The modules of the rows form 6
chains by their imports, and this one starts a chain.

## Main results

* `supRows_row48` to `supRows_row63` (one example): one row each.
* `supRows_block48` (one example): the rows `48` to `63` together.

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

/-- The node test of the row `j = 48` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row48 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 48 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 49` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row49 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 49 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 50` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row50 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 50 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 51` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row51 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 51 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 52` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row52 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 52 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 53` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row53 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 53 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 54` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row54 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 54 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 55` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row55 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 55 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 56` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row56 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 56 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 57` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row57 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 57 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 58` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row58 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 58 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 59` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row59 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 59 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 60` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row60 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 60 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 61` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row61 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 61 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 62` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row62 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 62 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 63` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row63 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 63 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `48 ≤ j < 64` pass. -/
theorem supRows_block48 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 48 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 2 := rangeAll_append supRows_row48 supRows_row49
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 3 := rangeAll_append h1 supRows_row50
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 4 := rangeAll_append h2 supRows_row51
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 5 := rangeAll_append h3 supRows_row52
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 6 := rangeAll_append h4 supRows_row53
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 7 := rangeAll_append h5 supRows_row54
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 8 := rangeAll_append h6 supRows_row55
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 9 := rangeAll_append h7 supRows_row56
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 10 := rangeAll_append h8 supRows_row57
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 11 := rangeAll_append h9 supRows_row58
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 12 := rangeAll_append h10 supRows_row59
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 13 := rangeAll_append h11 supRows_row60
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 14 := rangeAll_append h12 supRows_row61
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 15 := rangeAll_append h13 supRows_row62
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      48 16 := rangeAll_append h14 supRows_row63
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
