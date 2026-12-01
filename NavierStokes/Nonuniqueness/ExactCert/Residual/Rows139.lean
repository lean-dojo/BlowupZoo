/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Rows133
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# Rows 695 to 699 of the residual rule of the November profile

## Motivation

Do the row checks of the residual of the November profile pass at these nodes?

## The idea

Yes. For each node `β_j` of the range the kernel runs the row program: it forms the 26 factor rows
at the 1411 nodes in `θ`, evaluates the three components of the node formula on pairs, and compares
the weighted sum of their squares with the stored bound. There is one declaration for each row,
checked one after the other, so that the kernel releases the numbers of a row before the next. This
module imports the module of the rows 665 to 669 only to be built after it: a row check holds about
6 GB in the kernel, and the 6 chains of modules keep the number of row checks that run at the same
time at 6.

## Main results

* `profileRows_row695` to `profileRows_row699` (one example): one row each.
* `profileRows_block695`: the rows `695` to `699` together.

## Relations

The check is `profileRowCheck` of `Residual.RowBounds`. Level 8 has the same form of modules for its
refined candidate (`Profile/Certificates/RefinedResidualRows*`). `Residual.Rows` joins the blocks.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The row check of the node `j = 695` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row695 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 695 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 696` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row696 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 696 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 697` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row697 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 697 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 698` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row698 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 698 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 699` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row699 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 699 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the nodes `695 ≤ j < 700` pass. -/
theorem profileRows_block695 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 695 5 := by
  have h1 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      695 2 := rangeAll_append profileRows_row695 profileRows_row696
  have h2 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      695 3 := rangeAll_append h1 profileRows_row697
  have h3 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      695 4 := rangeAll_append h2 profileRows_row698
  have h4 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      695 5 := rangeAll_append h3 profileRows_row699
  exact h4

end NavierStokes.Nonuniqueness.Exact.Residual
