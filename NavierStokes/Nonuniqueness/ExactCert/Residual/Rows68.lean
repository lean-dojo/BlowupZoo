/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Rows62
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# Rows 340 to 344 of the residual rule of the November profile

## Motivation

Do the row checks of the residual of the November profile pass at these nodes?

## The idea

Yes. For each node `β_j` of the range the kernel runs the row program: it forms the 26 factor rows
at the 1411 nodes in `θ`, evaluates the three components of the node formula on pairs, and compares
the weighted sum of their squares with the stored bound. There is one declaration for each row,
checked one after the other, so that the kernel releases the numbers of a row before the next. This
module imports the module of the rows 310 to 314 only to be built after it: a row check holds about
6 GB in the kernel, and the 6 chains of modules keep the number of row checks that run at the same
time at 6.

## Main results

* `profileRows_row340` to `profileRows_row344` (one example): one row each.
* `profileRows_block340`: the rows `340` to `344` together.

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

/-- The row check of the node `j = 340` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row340 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 340 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 341` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row341 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 341 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 342` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row342 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 342 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 343` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row343 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 343 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 344` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row344 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 344 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the nodes `340 ≤ j < 345` pass. -/
theorem profileRows_block340 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 340 5 := by
  have h1 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      340 2 := rangeAll_append profileRows_row340 profileRows_row341
  have h2 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      340 3 := rangeAll_append h1 profileRows_row342
  have h3 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      340 4 := rangeAll_append h2 profileRows_row343
  have h4 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      340 5 := rangeAll_append h3 profileRows_row344
  exact h4

end NavierStokes.Nonuniqueness.Exact.Residual
