/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolRows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolRows -- shake: keep

/-!
# The stored polar rows of the columns `l ≥ 1` of the November eigenfunction are guarded

## Motivation

The polar rows of the columns `l ≥ 1` are the rounded stencils of the radial rows. The row program
needs packed data: are their slots at most `2^125`?

## The idea

Yes. For each of the 301 rows the kernel compares the absolute value of each of the 150 signed slots
with `2^125`. The bound of the stencil alone would give `26 · 2^125`, so the guard is a test of the
stored rows.

## Main results

* `eigenPol_guard` (one example): all 301 indices.

## Relations

The test is `guardCheck` of `Residual.DataRows`. That the stored rows are the rounded stencils is
`eigenPol_eq_oddPolarRound` (`EigenResidual.PolarRowChecks`). `EigenResidual.EigenArrays` draws the
consequence `packedData_eigenPol`.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- For all 301 indices, every signed slot of the stored polar row of the columns `l ≥ 1` is at most
`2^125` in absolute value. -/
theorem eigenPol_guard : ∀ m : Fin 301,
    guardCheck 150 (eigenPol m) = true := by
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
