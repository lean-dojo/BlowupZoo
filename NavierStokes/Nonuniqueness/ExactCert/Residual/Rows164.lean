/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Rows158
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# Rows 820 to 824 of the residual rule of the November profile

## Motivation

Do the row checks of the residual of the November profile pass at these nodes?

## The idea

Yes. For each node `β_j` of the range the kernel runs the row program: it forms the 26 factor rows
at the 1411 nodes in `θ`, evaluates the three components of the node formula on pairs, and compares
the weighted sum of their squares with the stored bound. There is one declaration for each row,
checked one after the other, so that the kernel releases the numbers of a row before the next. This
module imports the module of the rows 790 to 794 only to be built after it: a row check holds about
6 GB in the kernel, and the 6 chains of modules keep the number of row checks that run at the same
time at 6.

## Main results

* `profileRows_row820` to `profileRows_row824` (one example): one row each.
* `profileRows_block820`: the rows `820` to `824` together.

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

/-- The row check of the node `j = 820` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row820 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 820 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 821` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row821 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 821 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 822` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row822 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 822 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 823` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row823 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 823 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 824` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row824 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 824 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the nodes `820 ≤ j < 825` pass. -/
theorem profileRows_block820 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 820 5 := by
  have h1 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      820 2 := rangeAll_append profileRows_row820 profileRows_row821
  have h2 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      820 3 := rangeAll_append h1 profileRows_row822
  have h3 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      820 4 := rangeAll_append h2 profileRows_row823
  have h4 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      820 5 := rangeAll_append h3 profileRows_row824
  exact h4

end NavierStokes.Nonuniqueness.Exact.Residual
