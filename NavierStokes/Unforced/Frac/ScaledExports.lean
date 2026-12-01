/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.ScaledScale
public import NavierStokes.Unforced.Frac.ScaledOrbitPhysical
public import NavierStokes.Unforced.Frac.ScaledOrbitNorm
public import NavierStokes.Unforced.Frac.ScaledProfilePiece
public import NavierStokes.Unforced.Frac.ScaledGlue
public import NavierStokes.Unforced.Frac.ScaledMonodromy
public import NavierStokes.Unforced.Frac.ScaledStepData
public import NavierStokes.Unforced.Frac.ScaledMain
public import NavierStokes.Unforced.Transfer.Exports
public import NavierStokes.Unforced.Spectral.RealDichotomy

/-!
# The transfer theorem for a dilation exponent `κ`, closed

## Motivation

The modules `Scaled*` prove the steps of the transfer theorem for a `ScaledMildFramework` one
implication at a time. This module feeds them into each other, together with the abstract
statements of the folder `Transfer` and the spectral dichotomy, and exports the theorem
without hypotheses. It is the step "a solution that follows the orbit" of the analogue with
fractional dissipation (question `unforced`).

## The idea

Each theorem is one application. The local statements of `Transfer` for a `HeatBilinear`
(integrals of the bilinear term, uniqueness, small data, concatenation, shift, piece
operators, compactness) do not involve the dilation and are used as they are. The statements
that involve the dilation are proved again in the modules `Scaled*`. The order is: rescaling
and the orbit in the time `t`; the lower bound and the pieces of the orbit; gluing; the
monodromy; the step data, where the dichotomy enters; and the transfer theorem.

## Main results

* **all** `Breakdown.scaledTransferHolds`: `ScaledTransferHolds`: for every `κ > 0`, every
  `ScaledMildFramework X κ`, every isometry `ρ` that commutes with it, every orbit `w` with
  period `P`, every dense subspace `C'` and every `ε > 0` there is a mild solution `u` on
  `[0, 1)` with `u 0 ∈ C'`, `‖u 0 - w 0‖ < ε` and
  `‖D (1 - t) (u t) - w (-log (1 - t))‖ ≤ C (1 - t)^κ'` for some `C` and `κ' > 0`.
* **all** `Breakdown.scaledStepData`: `ScaledStepDataStatement`.
* **all** `Breakdown.scaledMonodromy`: `ScaledMonodromyStatement`.
* **all** `Breakdown.scaledProfilePiece`: `ScaledProfilePieceStatement`.
* **all** `Breakdown.scaledOrbitNorm`: `ScaledOrbitNormStatement`: the norm of an orbit is
  bounded below by a positive constant.
* **all** `Breakdown.scaledGlue`, `Breakdown.scaledScale`, `Breakdown.scaledOrbitPhysical`:
  `ScaledGlueStatement`, `ScaledScaleStatement`, `ScaledOrbitPhysicalStatement`.

## Relations

The module imports the eight proof modules `NavierStokes.Unforced.Frac.ScaledScale` to
`NavierStokes.Unforced.Frac.ScaledMain`, `NavierStokes.Unforced.Transfer.Exports` and
`NavierStokes.Unforced.Spectral.RealDichotomy` (`Breakdown.dichotomyHolds`).
`scaledTransferHolds` is used in `NavierStokes.Unforced.Frac.SpaceExports`;
`scaledOrbitNorm`, `scaledProfilePiece` and `scaledStepData` in
`NavierStokes.Unforced.Frac.TorusBlowupExports`.

## What stays open

Nothing: the statements are proved for every scaled framework. The theorem is abstract; it
gives a mild solution in `X`, and an orbit is its hypothesis.
-/

@[expose] public section

namespace Breakdown

theorem scaledScale : ScaledScaleStatement := scaledScale_of varConstIntegral

theorem scaledOrbitPhysical : ScaledOrbitPhysicalStatement := scaledOrbitPhysical_of varConstIntegral

theorem scaledOrbitNorm : ScaledOrbitNormStatement :=
  scaledOrbitNorm_of scaledOrbitPhysical mildUnique mildSmallData

theorem scaledProfilePiece : ScaledProfilePieceStatement := scaledProfilePiece_of scaledOrbitPhysical

theorem scaledGlue : ScaledGlueStatement := scaledGlue_of scaledScale concat shift

theorem scaledMonodromy : ScaledMonodromyStatement :=
  scaledMonodromy_of pieceOperator compactPiece scaledProfilePiece

theorem scaledStepData : ScaledStepDataStatement :=
  scaledStepData_of scaledMonodromy scaledProfilePiece scaledOrbitBound pieceOperator periodicInverse
    exists_section dichotomyHolds

theorem scaledTransferHolds : ScaledTransferHolds :=
  scaledTransferHolds_of scaledStepData contraction piecePerturbation scaledProfilePiece scaledGlue

end Breakdown
