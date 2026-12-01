/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenA0Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenDataChecks
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenA0Rows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenDataChecks -- shake: keep

/-!
# The stored radial rows of column 0 of the November eigenfunction are checked

## Motivation

Are the stored radial numbers of column 0 the coefficients of the authors' file, up to the rounding
to the grid `2^-120`?

## The idea

Yes. For each of the 300 rows the kernel decodes the first binary64 word of the radial row, rounds
it toward zero on the grid and compares with the stored row of one slot.

## Main results

* `eigenA0_check` (one example): all 300 indices.

## Relations

The test is `firstDataCheck` of `EigenResidual.EigenDataChecks`. `EigenResidual.EigenArrays` draws
the consequence: column 0 of the radial array of the stored eigenfunction is within `2^-120` of the
numbers of these rows, which is the hypothesis `hdata` of `abs_eigenExactVars_firstRadial_sub_le`
(`EigenResidual.FirstScalars`). The sizes of these rows are checked in
`EigenResidual.FirstRowsCheck`.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- For all 300 indices, the stored radial row of column 0 is the numerator of the first word of its
radial row on the grid `2^-120`, rounded toward zero. -/
theorem eigenA0_check : ∀ m : Fin 300,
    firstDataCheck (eigenA0 m) (Data.word Data.Eigenpair.u1 m) = true := by
  cega [fast, batch := 50]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
