/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Rows163
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds -- shake: keep

/-!
# Rows 840 to 844 of the residual rule of the November eigenpair

## Motivation

Do the row checks of the residual of the eigenpair pass at these rows?

## The idea

Yes. For each row `β_j` of the range the kernel runs the row program and compares the six weighted
sums with the stored numbers. There is one declaration for each row, checked one after the other, so
that the kernel releases the numbers of a row before the next. This module imports the module of the
rows 815 to 819 only to be built after it: the 5 chains of modules keep the number of row checks
that run at the same time at 5.

## Main results

* `eigenRows_row840` to `eigenRows_row844` (one example): one row each.
* `eigenRows_block840` (one example): the rows `840` to `844` together.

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

/-- The row check of the row `j = 840` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row840 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 840 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 841` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row841 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 841 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 842` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row842 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 842 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 843` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row843 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 843 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 844` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row844 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 844 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the rows `840 ≤ j < 845` pass. -/
theorem eigenRows_block840 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 840 5 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      840 2 := rangeAll_append eigenRows_row840 eigenRows_row841
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      840 3 := rangeAll_append h1 eigenRows_row842
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      840 4 := rangeAll_append h2 eigenRows_row843
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      840 5 := rangeAll_append h3 eigenRows_row844
  exact h4

end NavierStokes.Nonuniqueness.Exact.EigenResidual
