/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Deltas2
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# Rows 0 to 4 of the residual rule of the November profile

## Motivation

Do the row checks of the residual of the November profile pass at these nodes?

## The idea

Yes. For each node `β_j` of the range the kernel runs the row program: it forms the 26 factor rows
at the 1411 nodes in `θ`, evaluates the three components of the node formula on pairs, and compares
the weighted sum of their squares with the stored bound. There is one declaration for each row,
checked one after the other, so that the kernel releases the numbers of a row before the next. The
modules of the rows form 6 chains by their imports, and this one starts a chain. It imports the last
check of the norms only to be built after it, so that the row checks do not run next to the norm
checks.

## Main results

* `profileRows_row0` to `profileRows_row4` (one example): one row each.
* `profileRows_block0`: the rows `0` to `4` together.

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

/-- The row check of the node `j = 0` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row0 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 0 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 1` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row1 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 1 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 2` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row2 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 2 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 3` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row3 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 3 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 4` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row4 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 4 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the nodes `0 ≤ j < 5` pass. -/
theorem profileRows_block0 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 0 5 := by
  have h1 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      0 2 := rangeAll_append profileRows_row0 profileRows_row1
  have h2 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      0 3 := rangeAll_append h1 profileRows_row2
  have h3 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      0 4 := rangeAll_append h2 profileRows_row3
  have h4 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      0 5 := rangeAll_append h3 profileRows_row4
  exact h4

end NavierStokes.Nonuniqueness.Exact.Residual
