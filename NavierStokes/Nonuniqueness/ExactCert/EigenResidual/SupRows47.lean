/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows41
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupProgram -- shake: keep

/-!
# Rows 752 to 767 of the node test of the size of the November eigenfunction

## Motivation

Is the stored eigenfunction small at the nodes of these rows?

## The idea

Yes. For each row `β_j` of the range the kernel forms the three tables of the velocity and the two
numbers of column 0 at the 1411 nodes in `θ` and compares the squared size of the field at each node
with the threshold `9 / 10^4`. There is one declaration for each row, checked one after the other,
so that the kernel releases the numbers of a row before the next. This module imports the module of
the rows 656 to 671 only to be built after it: the 6 chains of modules keep the number of tests that
run at the same time at 6.

## Main results

* `supRows_row752` to `supRows_row767` (one example): one row each.
* `supRows_block752` (one example): the rows `752` to `767` together.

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

/-- The node test of the row `j = 752` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row752 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 752 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 753` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row753 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 753 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 754` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row754 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 754 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 755` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row755 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 755 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 756` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row756 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 756 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 757` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row757 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 757 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 758` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row758 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 758 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 759` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row759 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 759 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 760` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row760 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 760 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 761` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row761 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 761 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 762` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row762 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 762 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 763` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row763 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 763 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 764` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row764 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 764 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 765` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row765 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 765 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 766` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row766 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 766 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node test of the row `j = 767` passes: the squared size of the program values is at most
`9 / 10^4` at every node of the row `β_j = j π / 4016`. -/
theorem supRows_row767 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 767 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The node tests of the rows `752 ≤ j < 768` pass. -/
theorem supRows_block752 :
    RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true) 752 16 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 2 := rangeAll_append supRows_row752 supRows_row753
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 3 := rangeAll_append h1 supRows_row754
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 4 := rangeAll_append h2 supRows_row755
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 5 := rangeAll_append h3 supRows_row756
  have h5 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 6 := rangeAll_append h4 supRows_row757
  have h6 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 7 := rangeAll_append h5 supRows_row758
  have h7 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 8 := rangeAll_append h6 supRows_row759
  have h8 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 9 := rangeAll_append h7 supRows_row760
  have h9 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 10 := rangeAll_append h8 supRows_row761
  have h10 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 11 := rangeAll_append h9 supRows_row762
  have h11 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 12 := rangeAll_append h10 supRows_row763
  have h12 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 13 := rangeAll_append h11 supRows_row764
  have h13 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 14 := rangeAll_append h12 supRows_row765
  have h14 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 15 := rangeAll_append h13 supRows_row766
  have h15 : RangeAll (fun j : Fin (2008 + 1) ↦ supRowCheckAt j = true)
      752 16 := rangeAll_append h14 supRows_row767
  exact h15

end NavierStokes.Nonuniqueness.Exact.EigenResidual
