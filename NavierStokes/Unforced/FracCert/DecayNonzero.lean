/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StDecay
public import NavierStokes.Unforced.FreqTr.Realization
import PDE.Analysis.Complex.Definitions

/-!
# A nonzero element with all moments has a velocity field that is not identically zero

## Motivation

A profile must be different from zero at some point. A weak rotating profile is a nonzero
element `U` of the Hilbert space `Freq.X`. This module passes from `U ≠ 0` to a point where
the field `profileField U` is not zero. It serves the analogue with fractional dissipation
of the step "a weak profile is a profile" (question `unforced`).

## The idea

Suppose that `profileField U` vanishes at every point. For `U` with all moments the
velocity of `U` equals `profileField U` almost everywhere, so it is zero almost everywhere.
The map from `Freq.X` to the velocity is injective, hence `U = 0`.

## Main results

* **all** `Breakdown.FracCert.profileNonzero_of`: the proposition `ProfileNonzeroStatement`:
  for every `U ≠ 0` with all moments there is `y` with `profileField U y ≠ 0`. Hypotheses:
  `SymbolL1OfMomentsStatement`, and `FieldSmoothOfMomentsStatement`, which the proof does
  not use.

## Relations

`Breakdown.FracCert.ProfileNonzeroStatement` is defined in
`NavierStokes.Unforced.FracCert.StDecay`. The proof uses
`Breakdown.Freq.velocityInjective_holds` of `NavierStokes.Unforced.FreqTr.Realization`.
`NavierStokes.Unforced.FracCert.Main` closes the hypotheses
(`Breakdown.SteadyCert.ChainInternal.profileNonzero_holds`) and passes the result to
`Breakdown.FracCert.weakToProfile_of`.

## What stays open

Nothing inside the module. That the velocity equals the field of the symbol almost
everywhere is a hypothesis here, proved by `Breakdown.FracCert.symbolL1OfMoments`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq

theorem profileNonzero_of (h1 : SymbolL1OfMomentsStatement) (_h2 : FieldSmoothOfMomentsStatement) :
    ProfileNonzeroStatement := by
  intro U hU hm
  by_contra hz
  push Not at hz
  apply hU
  apply velocityInjective_holds
  filter_upwards [(h1 U hm).2] with y hy
  rw [hy]
  exact hz y

end Breakdown.FracCert
