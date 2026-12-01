/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Rows44
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds -- shake: keep

/-!
# Rows 245 to 249 of the residual rule of the November eigenpair

## Motivation

Do the row checks of the residual of the eigenpair pass at these rows?

## The idea

Yes. For each row `β_j` of the range the kernel runs the row program and compares the six weighted
sums with the stored numbers. There is one declaration for each row, checked one after the other, so
that the kernel releases the numbers of a row before the next. This module imports the module of the
rows 220 to 224 only to be built after it: the 5 chains of modules keep the number of row checks
that run at the same time at 5.

## Main results

* `eigenRows_row245` to `eigenRows_row249` (one example): one row each.
* `eigenRows_block245` (one example): the rows `245` to `249` together.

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

/-- The row check of the row `j = 245` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row245 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 245 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 246` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row246 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 246 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 247` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row247 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 247 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 248` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row248 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 248 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 249` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row249 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 249 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the rows `245 ≤ j < 250` pass. -/
theorem eigenRows_block245 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 245 5 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      245 2 := rangeAll_append eigenRows_row245 eigenRows_row246
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      245 3 := rangeAll_append h1 eigenRows_row247
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      245 4 := rangeAll_append h2 eigenRows_row248
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      245 5 := rangeAll_append h3 eigenRows_row249
  exact h4

end NavierStokes.Nonuniqueness.Exact.EigenResidual
