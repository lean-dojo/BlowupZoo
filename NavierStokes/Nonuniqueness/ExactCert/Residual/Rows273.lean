/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Rows267
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# Rows 1365 to 1369 of the residual rule of the November profile

## Motivation

Do the row checks of the residual of the November profile pass at these nodes?

## The idea

Yes. For each node `β_j` of the range the kernel runs the row program: it forms the 26 factor rows
at the 1411 nodes in `θ`, evaluates the three components of the node formula on pairs, and compares
the weighted sum of their squares with the stored bound. There is one declaration for each row,
checked one after the other, so that the kernel releases the numbers of a row before the next. This
module imports the module of the rows 1335 to 1339 only to be built after it: a row check holds
about 6 GB in the kernel, and the 6 chains of modules keep the number of row checks that run at the
same time at 6.

## Main results

* `profileRows_row1365` to `profileRows_row1369` (one example): one row each.
* `profileRows_block1365`: the rows `1365` to `1369` together.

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

/-- The row check of the node `j = 1365` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row1365 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 1365 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 1366` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row1366 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 1366 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 1367` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row1367 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 1367 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 1368` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row1368 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 1368 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 1369` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row1369 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 1369 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the nodes `1365 ≤ j < 1370` pass. -/
theorem profileRows_block1365 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 1365 5 := by
  have h1 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      1365 2 := rangeAll_append profileRows_row1365 profileRows_row1366
  have h2 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      1365 3 := rangeAll_append h1 profileRows_row1367
  have h3 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      1365 4 := rangeAll_append h2 profileRows_row1368
  have h4 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      1365 5 := rangeAll_append h3 profileRows_row1369
  exact h4

end NavierStokes.Nonuniqueness.Exact.Residual
