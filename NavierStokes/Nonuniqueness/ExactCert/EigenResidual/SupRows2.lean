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
# Rows 32 to 47 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. The modules of the rows form 6
chains by their imports, and this one starts a chain.

## Main results

* `supRows_row32` to `supRows_row47` (one example): one row each.
* `supRows_block32` (one example): the rows `32` to `47` together.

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

/-- The node test of the row `j = 32` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row32 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 32 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 33` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row33 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 33 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 34` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row34 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 34 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 35` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row35 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 35 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 36` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row36 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 36 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 37` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row37 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 37 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 38` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row38 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 38 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 39` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row39 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 39 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 40` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row40 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 40 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 41` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row41 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 41 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 42` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row42 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 42 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 43` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row43 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 43 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 44` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row44 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 44 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 45` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row45 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 45 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 46` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row46 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 46 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 47` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row47 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 47 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `32 ≤ j < 48` pass. -/
theorem supRows_block32 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 32 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 2 := rangeAll_append supRows_row32 supRows_row33
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 3 := rangeAll_append h1 supRows_row34
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 4 := rangeAll_append h2 supRows_row35
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 5 := rangeAll_append h3 supRows_row36
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 6 := rangeAll_append h4 supRows_row37
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 7 := rangeAll_append h5 supRows_row38
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 8 := rangeAll_append h6 supRows_row39
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 9 := rangeAll_append h7 supRows_row40
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 10 := rangeAll_append h8 supRows_row41
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 11 := rangeAll_append h9 supRows_row42
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 12 := rangeAll_append h10 supRows_row43
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 13 := rangeAll_append h11 supRows_row44
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 14 := rangeAll_append h12 supRows_row45
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 15 := rangeAll_append h13 supRows_row46
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      32 16 := rangeAll_append h14 supRows_row47
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
