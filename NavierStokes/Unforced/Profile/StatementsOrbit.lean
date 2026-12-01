/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsPhysical
public import NavierStokes.Unforced.Profile.StatementsFlow

/-!
# Statement: five properties give an orbit from a profile

## Motivation

The step from a profile to an orbit, `Breakdown.ProfileOrbitHolds`, is proved by an assembly
of five properties. This module states the assembly as one proposition, so that its proof and
the proofs of the five properties stay in separate modules. It serves step 1 of the chain
(question `unforced`). The chains space, torus, weak, cell and fractional reach the module.

## The idea

The five properties are: differences of decay fields are decay fields; each time slice of a
similarity profile is a decay field; the profile is continuous in `s` in the gradient norm;
the profile in physical variables is a mild solution in every realization; and a mild
solution of the form `u(r) = D_{1/(1-r)} w(s₀ - log(1 - r))` satisfies the flow identity. The
proposition says that together they imply that a profile gives an orbit in every
realization.

## Main results

The module has one definition.

* **definition** `Breakdown.OrbitOfParts`: the implication `DecayFieldSub → SliceDecay →
  SliceGradientContinuous → PhysicalMild → FlowOfMild → ProfileOrbitHolds`.

## Relations

The module imports `NavierStokes.Unforced.Profile.StatementsPhysical` and
`NavierStokes.Unforced.Profile.StatementsFlow`; `Breakdown.ProfileOrbitHolds` is defined in
`NavierStokes.Unforced.Base.Realization`. `NavierStokes.Unforced.Profile.OrbitParts` proves the
proposition (`Breakdown.orbitOfParts_holds`).

## What stays open

Nothing is claimed here: the module only states.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- The implication `DecayFieldSub → SliceDecay → SliceGradientContinuous → PhysicalMild →
FlowOfMild → ProfileOrbitHolds`, as a proposition. Its conclusion `ProfileOrbitHolds` says that if a
periodic similarity profile exists (`PeriodicSimilarityProfileExists`), then every realization has
an orbit. -/
def OrbitOfParts : Prop :=
  DecayFieldSub → SliceDecay → SliceGradientContinuous → PhysicalMild → FlowOfMild →
    ProfileOrbitHolds

end Breakdown
