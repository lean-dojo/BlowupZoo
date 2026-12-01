/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.TopStatements
public import NavierStokes.Unforced.CertTorus.SmoothFieldClosed
public import NavierStokes.Unforced.CertTorus.IntegralEquationClosed
public import NavierStokes.Unforced.CertTorus.FarFieldDecayClosed

/-!
# From a weak profile to a profile, and to the breakdown statement on the torus

If a weak profile exists (a weak solution of the profile equations in the energy class), then a
profile exists: a smooth solution with a pressure and with decay. The main result is
`Breakdown.FarField.breakdownOnTorus_of_weak`: if a weak profile exists
(`WeakPeriodicSimilarityProfileExists`), then `BreakdownOnTorus` holds. No weak profile is known in
Lean, so both theorems are implications. `NavierStokes.Unforced.CertTorus.CertificateCorollary` uses
`breakdownOnTorus_of_weak` for the statement from a cell system.

## Motivation

A certificate gives a weak profile: a weak solution of the profile equations in the energy
class. The construction on the torus needs a profile: a smooth solution with a pressure and
with decay. This module closes the gap. It is the end of the folder, and the step that lets
the chain from a cell system reach the statement on the torus (question `unforced`).

## The idea

A weak profile gives an orbit of the flow in self-similar variables in the space `X` (the
folder `Weak`). The three statements of this folder treat an arbitrary orbit. It is the
velocity of a smooth field with a pressure, with bounded derivatives, a vanishing tail and a
square integrable pressure gradient. This field satisfies the integral equation
`W = profileBilin W W`. A field with these properties decays like a profile. So a profile
exists; this implication is the theorem `periodicLerayProfileExists_of_weak` of this module.
The construction on the torus from a profile (the folder `Torus`) then gives the second
theorem.

## Main results

* **all** `Breakdown.FarField.breakdownOnTorus_of_weak`: if a weak profile exists
  (`WeakPeriodicSimilarityProfileExists`), then `BreakdownOnTorus` holds.

## Relations

The module applies `Breakdown.FarField.periodicLerayProfileExists_of_weak_of_parts` and
`Breakdown.FarField.breakdownOnTorus_of_weak_of_parts` of
`NavierStokes.Unforced.CertTorus.TopStatements` to
`Breakdown.FarField.smoothFieldOfOrbit_holds`,
`Breakdown.FarField.integralEquationOfOrbit_holds` and
`Breakdown.FarField.farFieldDecay_holds`. Behind them are
`Breakdown.WeakProfile.weakOrbitOfParts_holds` and
`Breakdown.Periodic.breakdownOnTorus_of_profile`.
`NavierStokes.Unforced.CertTorus.CertificateCorollary` uses `breakdownOnTorus_of_weak` for
the statement from a cell system.

## What stays open

The hypothesis: both theorems are implications from the existence of a weak profile, and no
weak profile is known in Lean. The first implication is between two existence statements.
It does not say that the profile is the weak profile; the link between the two fields is
inside the proof only.
-/

@[expose] public section

namespace Breakdown.FarField

/-- If a weak profile exists, then a profile exists. That is, `WeakPeriodicSimilarityProfileExists`
implies `PeriodicSimilarityProfileExists`; the statement does not say that the two fields are the
same. The proof is `periodicLerayProfileExists_of_weak_of_parts` applied to the three statements on
orbits, `smoothFieldOfOrbit_holds`, `integralEquationOfOrbit_holds` and `farFieldDecay_holds`. -/
theorem periodicLerayProfileExists_of_weak :
    WeakPeriodicSimilarityProfileExists → PeriodicSimilarityProfileExists :=
  periodicLerayProfileExists_of_weak_of_parts smoothFieldOfOrbit_holds integralEquationOfOrbit_holds
    farFieldDecay_holds

theorem breakdownOnTorus_of_weak : WeakPeriodicSimilarityProfileExists → BreakdownOnTorus :=
  breakdownOnTorus_of_weak_of_parts smoothFieldOfOrbit_holds integralEquationOfOrbit_holds
    farFieldDecay_holds

end Breakdown.FarField
