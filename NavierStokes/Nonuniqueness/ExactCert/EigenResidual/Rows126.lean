/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Rows121
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds -- shake: keep

/-!
# Rows 630 to 634 of the residual rule of the November eigenpair

## Motivation

Do the row checks of the residual of the eigenpair pass at these rows?

## The idea

Yes. For each row `β_j` of the range the kernel runs the row program and compares the six weighted
sums with the stored numbers. There is one declaration for each row, checked one after the other, so
that the kernel releases the numbers of a row before the next. This module imports the module of the
rows 605 to 609 only to be built after it: the 5 chains of modules keep the number of row checks
that run at the same time at 5.

## Main results

* `eigenRows_row630` to `eigenRows_row634` (one example): one row each.
* `eigenRows_block630` (one example): the rows `630` to `634` together.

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

/-- The row check of the row `j = 630` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row630 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 630 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 631` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row631 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 631 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 632` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row632 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 632 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 633` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row633 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 633 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 634` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row634 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 634 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the rows `630 ≤ j < 635` pass. -/
theorem eigenRows_block630 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 630 5 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      630 2 := rangeAll_append eigenRows_row630 eigenRows_row631
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      630 3 := rangeAll_append h1 eigenRows_row632
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      630 4 := rangeAll_append h2 eigenRows_row633
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      630 5 := rangeAll_append h3 eigenRows_row634
  exact h4

end NavierStokes.Nonuniqueness.Exact.EigenResidual
