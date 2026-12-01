/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Rows0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# Rows 30 to 34 of the residual rule of the November profile

## Motivation

Do the row checks of the residual of the November profile pass at these nodes?

## The idea

Yes. For each node `β_j` of the range the kernel runs the row program: it forms the 26 factor rows
at the 1411 nodes in `θ`, evaluates the three components of the node formula on pairs, and compares
the weighted sum of their squares with the stored bound. There is one declaration for each row,
checked one after the other, so that the kernel releases the numbers of a row before the next. This
module imports the module of the rows 0 to 4 only to be built after it: a row check holds about 6 GB
in the kernel, and the 6 chains of modules keep the number of row checks that run at the same time
at 6.

## Main results

* `profileRows_row30` to `profileRows_row34` (one example): one row each.
* `profileRows_block30`: the rows `30` to `34` together.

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

/-- The row check of the node `j = 30` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row30 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 30 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 31` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row31 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 31 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 32` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row32 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 32 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 33` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row33 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 33 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the node `j = 34` passes: the weighted sum of the squared node formulas at
`β_j = j π / 2820` is at most `rowBound j`. -/
theorem profileRows_row34 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 34 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the nodes `30 ≤ j < 35` pass. -/
theorem profileRows_block30 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 30 5 := by
  have h1 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      30 2 := rangeAll_append profileRows_row30 profileRows_row31
  have h2 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      30 3 := rangeAll_append h1 profileRows_row32
  have h3 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      30 4 := rangeAll_append h2 profileRows_row33
  have h4 : RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true)
      30 5 := rangeAll_append h3 profileRows_row34
  exact h4

end NavierStokes.Nonuniqueness.Exact.Residual
