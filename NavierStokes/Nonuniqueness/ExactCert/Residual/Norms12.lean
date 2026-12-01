/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.NormBounds
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Norms11
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.NormBounds -- shake: keep

/-!
# The norm bounds of the factors of the November profile are checked: the indices 24 to 25

## Motivation

Are the stored bounds of the norms of the 26 factor tables right?

## The idea

Yes. For each factor the kernel forms the weighted sum of the absolute data slots and compares it
with the stored bound, one declaration per factor. This module imports the check module before it
only to be built after it: these checks hold several GB in the kernel, and the chain keeps them from
running at the same time.

## Main results

* `normBounds_range24` (one example): the indices `24` to `24`.
* `normBounds_range25` (one example): the indices `25` to `25`.

## Relations

The sum is `normNumerator` of `Residual.NormSums`, and `l1Norm_factorTable_le` turns it into a bound
of the norm.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- For the indices `24 ≤ t < 25`, the weighted sum of the absolute data slots of the factor table
is at most `normBound t`. -/
theorem normBounds_range24 :
    RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t) 24 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For the indices `25 ≤ t < 26`, the weighted sum of the absolute data slots of the factor table
is at most `normBound t`. -/
theorem normBounds_range25 :
    RangeAll (fun t : Fin 26 ↦
      normNumerator 350 700 profileRadNum profilePolNum profileRad profilePol
      profileSw profilePr t ≤ normBound t) 25 1 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Exact.Residual
