/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityWeak
public import NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityPoint
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityStretch

/-!
# The hypotheses on one time slice for the stretch identity with a weak second derivative

A time slice for the stretch identity with a weak second derivative is a perturbation `u`, a model
`W₀` and a field `H` that stands for the second derivative of `W₀`.
`Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.WeakSliceData` lists fourteen hypotheses on them,
among them that `u` is smooth, `W₀` is `C¹`, both are divergence free, and `H` is the weak
derivative of `∇W₀`. `NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityCross` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityStretch` assume the structure, and
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentity` builds it for the time slices of a model
and a smooth perturbation.

## Motivation

The stretch identity for a model with a weak second derivative is proved at a fixed time, in
three modules. They share one list of hypotheses on the time slice. This module states that
list as a structure. It serves the coercive estimate of an extended certificate (question
`unforced`), in the chains coercive and cell.

## The idea

A time slice consists of a perturbation `u`, a model `W₀` and a field `H` that stands for
the second derivative of `W₀`. The perturbation is smooth and divergence free, with
`|u|/(1 + |y|)`, `|∇u|` and `|∇²u|` square integrable. The model is continuously
differentiable and divergence free with `|W₀| ≤ D`, `|∇W₀| ≤ D/(1 + |y|)`. The field `H` is
measurable, bounded by `D/(1 + |y|)`, is the weak derivative of `∇W₀`, and is symmetric at
almost every point. These are the properties that the integrations by parts use.

## Main results

The module has one definition and no theorem.

* **definition** `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.WeakSliceData`: the
  structure `WeakSliceData u W₀ H D` with the fourteen hypotheses described above, among them
  `0 ≤ D`.

## Relations

The module imports `NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityWeak`,
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityPoint` and
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityStretch`. The structure is used by
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityCross` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityStretch`, and
`Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.slice_data` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentity` shows that the time slices of a
model with a weak second derivative and of a smooth perturbation satisfy it.

## What stays open

Nothing is proved here: the structure is a list of hypotheses.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace EnergyIdentityWeakInternal

open Coercive Coercive.EnergyIdentityInternal Coercive.SmoothEnergyIdentityInternal

/-- The hypotheses on one time slice: a perturbation `u`, a model `W₀` and a field `H` that stands
for the second derivative of `W₀`. `u` is smooth and divergence free with `|u|/(1 + |y|)`, `|∇u|`
and `|∇²u|` square integrable, and `W₀` is `C¹` and divergence free with `|W₀| ≤ D` and
`|∇W₀| ≤ D/(1 + |y|)`, where `0 ≤ D`. `H` is measurable, bounded by `D/(1 + |y|)`, a weak gradient
of each column of `∇W₀`, and symmetric at almost every point. -/
structure WeakSliceData (u W₀ : Space → Space) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) :
    Prop where
  hu : ContDiff ℝ ∞ u
  hd : ∀ y, divergenceAt u y = 0
  i0 : Integrable (fun y => ‖u y‖ ^ 2 / (1 + ‖y‖) ^ 2)
  i1 : Integrable (fun y => ‖fderiv ℝ u y‖ ^ 2)
  i2 : Integrable (fun y => ‖fderiv ℝ (fun x => fderiv ℝ u x) y‖ ^ 2)
  hW : ContDiff ℝ 1 W₀
  hWd : ∀ y, divergenceAt W₀ y = 0
  D0 : 0 ≤ D
  W0 : ∀ y, ‖W₀ y‖ ≤ D
  W1 : ∀ y, ‖fderiv ℝ W₀ y‖ ≤ D / (1 + ‖y‖)
  W2 : ∀ y, ‖H y‖ ≤ D / (1 + ‖y‖)
  hHm : AEStronglyMeasurable H
  hweak : ∀ a : Fin 3,
    IsWeakGradient (fun y => fderiv ℝ W₀ y (unitVector a)) (fun y => (H y).flip (unitVector a))
  hsym : ∀ᵐ y, ∀ a b, H y a b = H y b a

end EnergyIdentityWeakInternal

end CoerciveWeak

end Breakdown
