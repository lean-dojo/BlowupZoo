/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.RowBounds -- shake: keep

/-!
# A pilot of the row checks of the November profile: the node 1409

## Motivation

Do the row checks of the residual of the November profile pass at these nodes?

## The idea

Yes. For each node `β_j` of the range the kernel runs the row program: it forms the 26 factor rows
at the 1411 nodes in `θ`, evaluates the three components of the node formula on pairs, and compares
the weighted sum of their squares with the stored bound. One declaration is checked after the other.
This module holds one row, to measure the time and the memory of a row check before all of them are
written.

## Main results

* `pilotRow_1409` (one example): the rows `1409` to `1409`.

## Relations

The check is `profileRowCheck` of `Residual.RowBounds`. Level 8 has the same form of modules for its
refined candidate (`Profile/Certificates/RefinedResidualRows*`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The row checks of the nodes `1409 ≤ j < 1410` pass: the weighted sum of the squared node
formulas at `β_j = j π / 2820` is at most `rowBound j`. -/
theorem pilotRow_1409 :
    RangeAll (fun j : Fin (1410 + 1) ↦ profileRowCheck j = true) 1409 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.Residual
