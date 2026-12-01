/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Rows126
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds -- shake: keep

/-!
# Rows 655 to 659 of the residual rule of the November eigenpair

## Motivation

Do the row checks of the residual of the eigenpair pass at these rows?

## The idea

Yes. For each row `β_j` of the range the kernel runs the row program and compares the six weighted
sums with the stored numbers. There is one declaration for each row, checked one after the other, so
that the kernel releases the numbers of a row before the next. This module imports the module of the
rows 630 to 634 only to be built after it: the 5 chains of modules keep the number of row checks
that run at the same time at 5.

## Main results

* `eigenRows_row655` to `eigenRows_row659` (one example): one row each.
* `eigenRows_block655` (one example): the rows `655` to `659` together.

## Relations

The check is `eigenRowCheckAt` of `EigenResidual.RowBounds`. The (4.65) certificate has the same
form of modules (`ExactCert/Residual/Rows*`). `EigenResidual.Rows` joins the blocks.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The row check of the row `j = 655` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row655 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 655 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 656` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row656 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 656 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 657` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row657 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 657 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 658` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row658 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 658 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 659` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row659 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 659 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the rows `655 ≤ j < 660` pass. -/
theorem eigenRows_block655 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 655 5 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      655 2 := rangeAll_append eigenRows_row655 eigenRows_row656
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      655 3 := rangeAll_append h1 eigenRows_row657
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      655 4 := rangeAll_append h2 eigenRows_row658
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      655 5 := rangeAll_append h3 eigenRows_row659
  exact h4

end NavierStokes.Nonuniqueness.Exact.EigenResidual
