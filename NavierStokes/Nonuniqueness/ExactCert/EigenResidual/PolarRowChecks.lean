/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenB0Rows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolRows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenB0Rows -- shake: keep

/-!
# The stored polar rows of the November eigenfunction are the rounded stencils of the radial rows

## Motivation

The polar rows of the stored odd layout are not data of the authors: the generator computes them
from the radial rows by the divergence relation and stores the results as literals
(`nat_literal%`, which evaluates with compiled code). The soundness of the row program needs
the relation between the stored polar rows and the radial rows. Does the kernel confirm it?

## The idea

Yes. For each of the 301 rows the kernel evaluates the rounded stencil of the stored radial
rows and compares it with the stored polar row: `firstPolarRoundRowOf` for column 0 and
`oddPolarRoundRowOf` for the 150 slots of the later columns (`cega`).

## Main results

Both for one example, the November eigenfunction.

* `eigenB0_eq_firstPolarRound`: `eigenB0 m = firstPolarRoundRowOf 300 eigenA0 m` for
  `m < 301`.
* `eigenPol_eq_oddPolarRound`: `eigenPol m = oddPolarRoundRowOf 150 300 eigenRad m` for
  `m < 301`.

## Relations

The stencils are those of `EigenResidual.EigenDataRows`, the rows those of
`EigenResidual.EigenA0Rows`, `EigenB0Rows`, `EigenRadRows` and `EigenPolRows`. The first
equation is the row fact that the polar half of `EigenResidual.FirstScalars` needs (its
hypothesis `hdata` for the rows `eigenB0`), next to `eigenB0_firstRows` and `eigenB0_norms`.

## What stays open

Nothing here. That a rounded stencil is within one half of a unit of the exact stencil is
`EigenResidual.FirstPolarRound` (column 0) and `EigenResidual.LaterPolarRound` (the later
columns). That the exact stencil of the radial coefficients is the polar overwrite of
`Eigenpair.CandidateCoefficients` is `EigenResidual.FirstPolarData` and `LaterPolarData`.
`EigenResidual.EigenArrays` puts them together: the distance of the polar coefficients of the
stored eigenpair from the polar rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- For all 301 rows, the stored polar number of column 0 is the rounded stencil of the stored
radial numbers of column 0. -/
theorem eigenB0_eq_firstPolarRound :
    ∀ m : Fin 301, eigenB0 m = firstPolarRoundRowOf 300 eigenA0 m := by
  cega [fast, batch := 50]

/-- For all 301 rows, the stored polar row of the later columns is the rounded stencil of the
stored radial rows of the later columns, in all 150 slots. -/
theorem eigenPol_eq_oddPolarRound :
    ∀ m : Fin 301, eigenPol m = oddPolarRoundRowOf 150 300 eigenRad m := by
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
