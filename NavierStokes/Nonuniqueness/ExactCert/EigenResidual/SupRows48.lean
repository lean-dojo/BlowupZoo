/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows42
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 768 to 783 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 672 to 687 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row768` to `supRows_row783` (one example): one row each.
* `supRows_block768` (one example): the rows `768` to `783` together.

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

/-- The node test of the row `j = 768` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row768 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 768 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 769` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row769 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 769 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 770` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row770 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 770 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 771` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row771 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 771 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 772` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row772 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 772 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 773` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row773 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 773 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 774` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row774 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 774 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 775` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row775 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 775 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 776` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row776 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 776 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 777` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row777 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 777 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 778` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row778 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 778 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 779` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row779 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 779 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 780` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row780 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 780 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 781` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row781 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 781 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 782` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row782 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 782 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 783` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row783 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 783 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `768 ≤ j < 784` pass. -/
theorem supRows_block768 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 768 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 2 := rangeAll_append supRows_row768 supRows_row769
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 3 := rangeAll_append h1 supRows_row770
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 4 := rangeAll_append h2 supRows_row771
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 5 := rangeAll_append h3 supRows_row772
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 6 := rangeAll_append h4 supRows_row773
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 7 := rangeAll_append h5 supRows_row774
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 8 := rangeAll_append h6 supRows_row775
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 9 := rangeAll_append h7 supRows_row776
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 10 := rangeAll_append h8 supRows_row777
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 11 := rangeAll_append h9 supRows_row778
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 12 := rangeAll_append h10 supRows_row779
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 13 := rangeAll_append h11 supRows_row780
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 14 := rangeAll_append h12 supRows_row781
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 15 := rangeAll_append h13 supRows_row782
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      768 16 := rangeAll_append h14 supRows_row783
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
