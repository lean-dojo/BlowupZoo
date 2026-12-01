/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.DecayCompose
public import NavierStokes.Unforced.CertTorus.IntegralEquationClosed
public import NavierStokes.Unforced.CertTorus.KernelMassBound
public import NavierStokes.Unforced.CertTorus.RadialWeightBound
public import NavierStokes.Unforced.CertTorus.InnerSplitBound
public import NavierStokes.Unforced.CertTorus.OuterFarBound
public import NavierStokes.Unforced.CertTorus.OuterNearBound
public import NavierStokes.Unforced.CertTorus.SmallTimeIntegrable
public import NavierStokes.Unforced.CertTorus.OpWeightedBound
public import NavierStokes.Unforced.CertTorus.OpLinear
public import NavierStokes.Unforced.CertTorus.OpMeasurable
public import NavierStokes.Unforced.CertTorus.TensorWeight
public import NavierStokes.Unforced.CertTorus.NeumannDecay
public import NavierStokes.Unforced.CertTorus.KernelConvDeriv
public import NavierStokes.Unforced.CertTorus.ProfileOpDeriv
public import NavierStokes.Unforced.CertTorus.DerivRepresentation
public import NavierStokes.Unforced.CertTorus.FirstDerivBootstrap
public import NavierStokes.Unforced.CertTorus.SecondDerivBootstrap
public import NavierStokes.Unforced.CertTorus.PressureSumSecondPartials
public import NavierStokes.Unforced.CertTorus.PressureSourceDivDiv
public import NavierStokes.Unforced.CertTorus.PressureSourceBound
public import NavierStokes.Unforced.CertTorus.TensorDerivDecay
public import NavierStokes.Unforced.CertTorus.HarmonicMeanValue
public import NavierStokes.Unforced.CertTorus.HarmonicGradientBound
public import NavierStokes.Unforced.CertTorus.TruncatedNewton
public import NavierStokes.Unforced.CertTorus.PressureIdentification
public import NavierStokes.Unforced.CertTorus.NewtonNear
public import NavierStokes.Unforced.CertTorus.NewtonFarIdentity
public import NavierStokes.Unforced.CertTorus.NewtonFarEstimate
public import NavierStokes.Unforced.CertTorus.NewtonFar
public import NavierStokes.Unforced.CertTorus.ClassFormOfWeights

/-!
# The decay of a regular orbit field, without hypotheses

A regular orbit field decays like a profile: `|∇ʲW(s, y)| ≤ C/(1 + |y|)^{j+1}` for `j ≤ 2`, and
`|∇q(s, y)| ≤ C/(1 + |y|)³` for its pressure. This is `Breakdown.FarField.farFieldDecay_holds`, the
proposition `FarFieldDecay`, which we get without hypotheses by applying
`Breakdown.FarField.farFieldDecay_of_parts` to the proofs of its 32 hypotheses.
`Breakdown.FarField.breakdownOnTorus_of_weak` in `NavierStokes.Unforced.CertTorus.Main` uses it.

## Motivation

The decay statement `FarFieldDecay` is composed from 32 propositions, each proved in its own
module. This module feeds the proofs into the composition and obtains the statement without
hypotheses. This closes the third of the three statements in the proof that a weak profile
gives a profile, on the way from a cell system to the statement on the torus (question
`unforced`).

## The idea

The module applies `farFieldDecay_of_parts` to the proofs of its hypotheses: the bounds of
the Leray kernel, the weighted bounds of the operator `profileOp`, the first decay
`(1 + |y|)^{-3/4}`, the formulas and the bootstraps for the derivatives, and the
identification and the two estimates of the pressure gradient.

## Main results

* **all** `Breakdown.FarField.farFieldDecay_holds`: the proposition `FarFieldDecay`. For every
  `W`, `q`, `P`, `R` with `IsRegularOrbitField W q P R` there is `C` with `DecayBounds W q C`:
  `|∇ʲW(s, y)| ≤ C/(1 + |y|)^{j+1}` for `j ≤ 2` and `|∇q(s, y)| ≤ C/(1 + |y|)³`.

## Relations

The module uses `Breakdown.FarField.farFieldDecay_of_parts` of
`NavierStokes.Unforced.CertTorus.DecayCompose`, the kernel bounds
`Breakdown.FarField.lerayKernelBound_holds`
and `Breakdown.FarField.kernelConvSup_holds` of
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`, the measurability of the kernel,
`Breakdown.FarField.Internal.lerayKernel_measurable_all` of
`NavierStokes.Unforced.CertTorus.LerayKernelContinuity`, and the theorems of 29 further
modules of the folder. `NavierStokes.Unforced.CertTorus.Main` uses the theorem in
`Breakdown.FarField.breakdownOnTorus_of_weak`.

## What stays open

Nothing: the statement is proved for every regular orbit field. That the orbit of a weak
profile gives such a field is the content of the two other statements.
-/

@[expose] public section

namespace Breakdown.FarField

/-- A regular orbit field and the gradient of its pressure decay like a profile. For every `W`, `q`,
`P`, `R` with `IsRegularOrbitField W q P R` there is `C` with `‖∇ʲW(s, y)‖ ≤ C/(1 + ‖y‖)^{j+1}` for
`j ≤ 2` and `‖∇q(s, y)‖ ≤ C/(1 + ‖y‖)³`. The proof is `farFieldDecay_of_parts` applied to the proofs
of its 32 hypotheses, among them `lerayKernelBound_holds`, `opWeightedBound_of_split`,
`firstDerivBootstrap_of_op` and `pressureIdentification_of_harmonic`. -/
theorem farFieldDecay_holds : FarFieldDecay :=
  farFieldDecay_of_parts lerayKernelBound_holds Breakdown.FarField.Internal.lerayKernel_measurable_all kernelConvSup_holds
    kernelMassBound_holds radialWeightBound_holds innerSplitBound_of_mass
    outerFarBound_holds outerNearBound_holds smallTimeIntegrable_holds
    opWeightedBound_of_split opLinear_of_kernel opMeasurable_of_kernel tensorWeight_holds
    neumannDecay_of_op kernelConvDeriv_of_mass profileOpDeriv_holds derivRepresentation_of_op
    firstDerivBootstrap_of_op secondDerivBootstrap_of_op
    pressureLaplacian_holds pressureSourceDivDiv_holds pressureSourceBound_holds
    tensorDerivDecay_holds harmonicMeanValue_holds harmonicGradientBound_of_meanValue
    truncatedNewton_holds pressureIdentification_of_harmonic
    newtonNear_holds newtonFarIdentity_holds newtonFarEstimate_holds newtonFar_of_identity
    classFormOfWeights_holds

end Breakdown.FarField
