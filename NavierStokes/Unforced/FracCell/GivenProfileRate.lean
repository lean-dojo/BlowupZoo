/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenProfileDefs

/-!
# The rotation rate and the multiplier of the given profile are continuous in the parameter

## Motivation

The fixed point argument of the steady fractional certificate needs that the rotation rate
and the multiplier of the approximate profile depend continuously on the parameter in the
box. In the cell system both are given by formulas. This module records their continuity. It
serves the analogue with fractional dissipation (question `unforced`), in the step from the
cell system to the cell certificate.

## The idea

The rate is `D.rate p = baseRate + Σ_j rateSlope_j p_j`, an affine function of `p`. The
multiplier is `D.multiplier p j = Σ_μ p^μ multCoef_μ,j`, a polynomial in `p`, where the sum
runs over the finite index set of the profile data. Both are continuous on the whole
parameter space, so on the box.

## Main results

* **all** `Breakdown.CellCert.GivenFields.rotationRate_continuous_of`: for profile data `D`
  and certificate data `d` with `IsProfileInstance D d`, `d.rotationRate` is continuous on
  `box d.radius`.
* **all** `Breakdown.CellCert.GivenFields.multiplier_continuous_of`: under the same
  hypotheses `d.multiplier` is continuous on `box d.radius`.

## Relations

The module uses only the definitions of `NavierStokes.Unforced.FracCell.GivenProfileDefs`.
`NavierStokes.Unforced.FracCell.FinalChain` uses the two theorems to close
`Breakdown.CellCert.FinalCellSystem.RotationRateContinuousOfStatement` and
`Breakdown.CellCert.FinalCellSystem.MultiplierContinuousOfStatement`.

## What stays open

Nothing. That the rate and the multiplier of the certificate are those of the profile data
is the hypothesis `IsProfileInstance`, which the cell system condition states.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

theorem rotationRate_continuous_of {k N : ℕ} (D : ProfileData k) (d : FracCertData k N)
    (_hD : IsProfileData D) (hd : IsProfileInstance D d) :
    ContinuousOn d.rotationRate (box d.radius) := by
  rw [hd.rate_eq]
  apply Continuous.continuousOn
  unfold ProfileData.rate
  fun_prop

theorem multiplier_continuous_of {k N : ℕ} (D : ProfileData k) (d : FracCertData k N)
    (_hD : IsProfileData D) (hd : IsProfileInstance D d) :
    ContinuousOn d.multiplier (box d.radius) := by
  rw [hd.multiplier_eq]
  apply Continuous.continuousOn
  apply continuous_pi
  intro j
  unfold ProfileData.multiplier ProfileData.monomialOf
  fun_prop

end GivenFields

end CellCert

end Breakdown
