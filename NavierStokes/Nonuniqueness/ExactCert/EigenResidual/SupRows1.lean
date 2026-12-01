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
# Rows 16 to 31 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. The modules of the rows form 6
chains by their imports, and this one starts a chain.

## Main results

* `supRows_row16` to `supRows_row31` (one example): one row each.
* `supRows_block16` (one example): the rows `16` to `31` together.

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

/-- The node test of the row `j = 16` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row16 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 16 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 17` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row17 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 17 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 18` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row18 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 18 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 19` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row19 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 19 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 20` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row20 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 20 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 21` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row21 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 21 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 22` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row22 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 22 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 23` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row23 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 23 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 24` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row24 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 24 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 25` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row25 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 25 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 26` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row26 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 26 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 27` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row27 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 27 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 28` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row28 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 28 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 29` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row29 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 29 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 30` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row30 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 30 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 31` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row31 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 31 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `16 ≤ j < 32` pass. -/
theorem supRows_block16 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 16 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 2 := rangeAll_append supRows_row16 supRows_row17
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 3 := rangeAll_append h1 supRows_row18
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 4 := rangeAll_append h2 supRows_row19
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 5 := rangeAll_append h3 supRows_row20
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 6 := rangeAll_append h4 supRows_row21
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 7 := rangeAll_append h5 supRows_row22
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 8 := rangeAll_append h6 supRows_row23
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 9 := rangeAll_append h7 supRows_row24
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 10 := rangeAll_append h8 supRows_row25
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 11 := rangeAll_append h9 supRows_row26
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 12 := rangeAll_append h10 supRows_row27
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 13 := rangeAll_append h11 supRows_row28
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 14 := rangeAll_append h12 supRows_row29
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 15 := rangeAll_append h13 supRows_row30
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      16 16 := rangeAll_append h14 supRows_row31
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
