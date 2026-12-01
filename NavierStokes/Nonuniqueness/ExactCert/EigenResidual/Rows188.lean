/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Rows183
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds -- shake: keep

/-!
# Rows 940 to 944 of the residual rule of the November eigenpair

## Motivation

Do the row checks of the residual of the eigenpair pass at these rows?

## The idea

Yes. For each row `β_j` of the range the kernel runs the row program and compares the six weighted
sums with the stored numbers. There is one declaration for each row, checked one after the other, so
that the kernel releases the numbers of a row before the next. This module imports the module of the
rows 915 to 919 only to be built after it: the 5 chains of modules keep the number of row checks
that run at the same time at 5.

## Main results

* `eigenRows_row940` to `eigenRows_row944` (one example): one row each.
* `eigenRows_block940` (one example): the rows `940` to `944` together.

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

/-- The row check of the row `j = 940` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row940 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 940 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 941` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row941 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 941 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 942` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row942 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 942 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 943` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row943 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 943 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row check of the row `j = 944` passes: the six sums at `β_j = j π / 4016` are within their
tolerances of the stored numbers. -/
theorem eigenRows_row944 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 944 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The row checks of the rows `940 ≤ j < 945` pass. -/
theorem eigenRows_block940 :
    RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true) 940 5 := by
  have h1 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      940 2 := rangeAll_append eigenRows_row940 eigenRows_row941
  have h2 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      940 3 := rangeAll_append h1 eigenRows_row942
  have h3 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      940 4 := rangeAll_append h2 eigenRows_row943
  have h4 : RangeAll (fun j : Fin (2008 + 1) ↦ eigenRowCheckAt j = true)
      940 5 := rangeAll_append h3 eigenRows_row944
  exact h4

end NavierStokes.Nonuniqueness.Exact.EigenResidual
