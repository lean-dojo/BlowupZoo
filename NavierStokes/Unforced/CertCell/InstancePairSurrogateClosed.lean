/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstancePairSurrogate
public import NavierStokes.Unforced.CertCell.InstancePairGradModes
public import NavierStokes.Unforced.CertCell.InstancePairByParts
public import NavierStokes.Unforced.CertCell.InstanceRegular

/-!
# The bound of the pair shares with surrogate profiles, without hypotheses

The bound of the pair shares with surrogate profiles is proved elsewhere from four other
propositions, and here we supply them. The result is
`Breakdown.CertCell.InstancePair.pairSharesFromSurrogateProfiles_holds`: the proposition
`PairSharesFromSurrogateProfiles` holds without further hypotheses. Its own hypotheses on the cell
layer data, in particular the pair surrogate with its error bounds, remain conditions of a cell
system. `NavierStokes.Unforced.CertCell.CellLayerClosed` uses it as a part of the cell layer.

## Motivation

The proposition `PairSharesFromSurrogateProfiles` is proved in
`NavierStokes.Unforced.CertCell.InstancePairSurrogate` from four other propositions. This
module supplies them, so that the cell layer can use the proposition directly. It serves
the cell layer (question `unforced`).

## The idea

The module is one line. It applies the theorem for surrogate profiles to the regularity of
matrix fields on the cells, to the theorem on the modes of the gradient of an actuator, to
the half plane pairing, and to the integration by parts for the actuators, which itself
uses the theorem on the modes.

## Main results

* **all** `Breakdown.CertCell.InstancePair.pairSharesFromSurrogateProfiles_holds`: the
  proposition `PairSharesFromSurrogateProfiles`. For every cell layer data with a mode class,
  an actuator instance, actuators of the prescribed shape supported over the cells, a pin
  instance and a pair surrogate whose errors have sum at most `e`: for every parameter of
  the certificate, every perturbation of the linearized equation and all `κ`, `ζ`, the sum of
  the pair shares of the cells is at most
  `(∑ κ_i multiplierRight_i + 2 ∑ ζ_i pinValue_i)/(4π) + e ∑ κ_i²` plus the sum of the strain
  slacks of the cells.

## Relations

The theorem combines `Breakdown.CertCell.InstancePair.pairSharesFromSurrogateProfiles`,
`Breakdown.CertCell.Instance.cellMatFieldRegular`,
`Breakdown.CertCell.InstancePair.actuatorGradientModes`,
`Breakdown.CertCell.InstancePair.halfPlanePairing` and
`Breakdown.CertCell.InstancePair.actuatorPairingByParts`. It is used in
`NavierStokes.Unforced.CertCell.CellLayerClosed`, as the first argument of
`Breakdown.CertCell.cellLayerParts_of_stages`.

## What stays open

Nothing in the proposition itself. Its hypotheses on the cell layer data, in particular the
pair surrogate with its error bounds, are conditions of the cell system.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstancePair

/-- The bound of the pair shares with surrogate profiles holds for every pair surrogate. For cell
layer data with a mode class, an actuator instance, actuators of the prescribed shape supported over
the cells, a pin instance and a pair surrogate whose errors have sum at most `e`, the pair shares
sum to at most `(∑ κ_i multiplierRight_i + 2 ∑ ζ_i pinValue_i)/(4π) + e ∑ κ_i²` plus the strain
slacks of the cells, for every parameter of the certificate and every perturbation. The proof
applies `Breakdown.CertCell.InstancePair.pairSharesFromSurrogateProfiles` to
`Breakdown.CertCell.Instance.cellMatFieldRegular`,
`Breakdown.CertCell.InstancePair.actuatorGradientModes`,
`Breakdown.CertCell.InstancePair.halfPlanePairing` and
`Breakdown.CertCell.InstancePair.actuatorPairingByParts`, the last applied to
`actuatorGradientModes` again. -/
theorem pairSharesFromSurrogateProfiles_holds : PairSharesFromSurrogateProfiles :=
  pairSharesFromSurrogateProfiles Instance.cellMatFieldRegular actuatorGradientModes halfPlanePairing
    (actuatorPairingByParts actuatorGradientModes)

end InstancePair

end CertCell

end Breakdown
