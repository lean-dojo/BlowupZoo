/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.PolRows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.PolRows -- shake: keep

/-!
# The stored polar rows of the November profile are checked: the indices 400 to 700

## Motivation

The polar component of the profile is not read from the file: it is the polar overwrite of the
radial coefficients by the divergence relation. Are the stored polar rows that overwrite, up to
rounding?

## The idea

Yes. For each of the 701 rows the kernel runs level 8's stencil test against the stored radial rows
and checks that every slot is at most `2^125`.

## Main results

* `profilePol_range400` (one example): the indices `400` to `499`.
* `profilePol_range500` (one example): the indices `500` to `599`.
* `profilePol_range600` (one example): the indices `600` to `699`.
* `profilePol_range700` (one example): the indices `700` to `700`.

## Relations

The test is level 8's `polarStencilCheck`, with `abs_polarOverwrite_sub_le_of_polarStencilCheck`;
`Residual.ProfileRows` draws the consequences.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- For the indices `400 ≤ m < 500`, the stored polar row has slots of at most `2^125` and is within
half a unit of the polar overwrite of the radial rows. -/
theorem profilePol_range400 :
    RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true) 400 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `500 ≤ m < 600`, the stored polar row has slots of at most `2^125` and is within
half a unit of the polar overwrite of the radial rows. -/
theorem profilePol_range500 :
    RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true) 500 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `600 ≤ m < 700`, the stored polar row has slots of at most `2^125` and is within
half a unit of the polar overwrite of the radial rows. -/
theorem profilePol_range600 :
    RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true) 600 100 := by
  unfold RangeAll
  cega [fast, batch := 10]

/-- For the indices `700 ≤ m < 701`, the stored polar row has slots of at most `2^125` and is within
half a unit of the polar overwrite of the radial rows. -/
theorem profilePol_range700 :
    RangeAll (fun m : Fin 701 ↦
      guardCheck 350 (profilePol m) = true ∧
        polarStencilCheck 224 224 700 350 profileRad profilePol m = true) 700 1 := by
  unfold RangeAll
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Exact.Residual
