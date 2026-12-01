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
# Rows 64 to 79 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. The modules of the rows form 6
chains by their imports, and this one starts a chain.

## Main results

* `supRows_row64` to `supRows_row79` (one example): one row each.
* `supRows_block64` (one example): the rows `64` to `79` together.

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

/-- The node test of the row `j = 64` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row64 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 64 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 65` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row65 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 65 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 66` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row66 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 66 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 67` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row67 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 67 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 68` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row68 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 68 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 69` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row69 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 69 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 70` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row70 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 70 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 71` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row71 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 71 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 72` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row72 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 72 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 73` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row73 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 73 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 74` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row74 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 74 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 75` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row75 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 75 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 76` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row76 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 76 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 77` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row77 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 77 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 78` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row78 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 78 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 79` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row79 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 79 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `64 ≤ j < 80` pass. -/
theorem supRows_block64 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 64 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 2 := rangeAll_append supRows_row64 supRows_row65
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 3 := rangeAll_append h1 supRows_row66
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 4 := rangeAll_append h2 supRows_row67
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 5 := rangeAll_append h3 supRows_row68
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 6 := rangeAll_append h4 supRows_row69
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 7 := rangeAll_append h5 supRows_row70
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 8 := rangeAll_append h6 supRows_row71
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 9 := rangeAll_append h7 supRows_row72
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 10 := rangeAll_append h8 supRows_row73
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 11 := rangeAll_append h9 supRows_row74
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 12 := rangeAll_append h10 supRows_row75
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 13 := rangeAll_append h11 supRows_row76
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 14 := rangeAll_append h12 supRows_row77
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 15 := rangeAll_append h13 supRows_row78
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      64 16 := rangeAll_append h14 supRows_row79
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
