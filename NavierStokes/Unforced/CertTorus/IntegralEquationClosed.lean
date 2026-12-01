/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral
public import NavierStokes.Unforced.CertTorus.HeatKernelBounds
public import NavierStokes.Unforced.CertTorus.HeatKernelPartials
public import NavierStokes.Unforced.CertTorus.LerayKernelOdd
public import NavierStokes.Unforced.CertTorus.KernelScaling
public import NavierStokes.Unforced.CertTorus.IntervalIntegralL6
public import NavierStokes.Unforced.CertTorus.LerayKernelBound
public import NavierStokes.Unforced.CertTorus.LerayKernelContinuity
public import NavierStokes.Unforced.CertTorus.LerayKernelC1
public import NavierStokes.Unforced.CertTorus.LerayKernelDivFree
public import NavierStokes.Unforced.CertTorus.KernelL1Bound
public import NavierStokes.Unforced.CertTorus.KernelConvSup
public import NavierStokes.Unforced.CertTorus.HeatConvTest
public import NavierStokes.Unforced.CertTorus.HeatVelocity
public import NavierStokes.Unforced.CertTorus.KernelContraction
public import NavierStokes.Unforced.CertTorus.KernelConvTestDecay
public import NavierStokes.Unforced.CertTorus.BilinTestKernel
public import NavierStokes.Unforced.CertTorus.KernelConvL3Pointwise
public import NavierStokes.Unforced.CertTorus.BilinKernel
public import NavierStokes.Unforced.CertTorus.DuhamelVelocityAE
public import NavierStokes.Unforced.CertTorus.DuhamelChangeOfVariables
public import NavierStokes.Unforced.CertTorus.DuhamelContinuous
public import NavierStokes.Unforced.CertTorus.HeatPartVanishes
public import NavierStokes.Unforced.CertTorus.TruncTendsto

/-!
# The integral equation of an orbit, and the bounds of the Leray kernel, without hypotheses

A smooth orbit field `W` that is the velocity of an orbit of the realization on the Fourier side
satisfies `W s y = profileBilin W W s y` at every `s` and `y`. This is
`Breakdown.FarField.integralEquationOfOrbit_holds`, the proposition `IntegralEquationOfOrbit`
without hypotheses, from 23 statements on the kernels and the Duhamel formula, each proved in a
module of the folder. `NavierStokes.Unforced.CertTorus.Main` uses it, and
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses the bounds
`Breakdown.FarField.lerayKernelBound_holds` and `Breakdown.FarField.kernelConvSup_holds` recorded
here.

## Motivation

The second statement of the folder, `IntegralEquationOfOrbit`, is reduced to twenty-three
propositions on the kernels and on the Duhamel formula, each proved in its own module. This
module feeds the proofs into the reduction. It also records the bounds of the Leray kernel
without hypotheses, for the decay part. This closes the second of the three statements in
the proof that a weak profile gives a profile, on the way from a cell system to the statement
on the torus (question `unforced`).

## The idea

The reduction `integralEquationOfOrbit_of_kernel` takes the bounds and derivatives of the
heat kernel, the oddness and the scaling of the Leray kernel, the identification of integrals
with values in `L⁶`, and eighteen implications between propositions of the folder. It
derives in order: the bound, continuity, smoothness and zero divergence of the Leray kernel;
its `L¹` bound and the sup bound of the convolution; the identification of the heat flow and
of the bilinear term with convolutions; the Duhamel formula of an orbit on velocities; its
form in the variable `τ`; and the limit `T → ∞`, in which the heat term vanishes and the
truncated integral converges to `profileBilin W W`.

## Main results

* **all** `Breakdown.FarField.integralEquationOfOrbit_holds`: the proposition
  `IntegralEquationOfOrbit`. For every orbit `w` of the realization on the Fourier side and
  every smooth orbit field `W` that is the velocity of `w`, `W s y = profileBilin W W s y` at
  every `s` and `y`.
* **general lemma** `Breakdown.FarField.lerayKernelBound_holds`: `LerayKernelBound`: there is `C`
  with `|lerayKernel i j k τ x| ≤ C/(‖x‖ + √τ)⁴` for `τ > 0`.
* **general lemma** `Breakdown.FarField.kernelConvSup_holds`: `KernelConvSup`: there is `C` with
  `‖kernelConv τ F y‖ ≤ C τ^{-1/2} A` for a measurable tensor `F` with `‖F‖ ≤ A`.
* **general lemma** `Breakdown.FarField.lerayKernelC1_holds`,
  `Breakdown.FarField.lerayKernelDivFree_holds`, `Breakdown.FarField.kernelL1Bound_holds`,
  `Breakdown.FarField.kernelConvTestDecay_holds`: the kernel is `C¹` in `x` for `τ > 0`; its
  divergence in the first index vanishes; `∫ |lerayKernel i j k τ| ≤ C τ^{-1/2}`; and
  `-kernelConv τ (φ ⊗ φ)` is a decay field for a test field `φ`.

## Relations

The module uses `Breakdown.FarField.integralEquationOfOrbit_of_kernel` of
`NavierStokes.Unforced.CertTorus.KernelStatementsIntegral` and the theorems of 23 further
modules of the folder, among them the measurability of the kernel,
`Breakdown.FarField.Internal.lerayKernel_measurable_all`.
`NavierStokes.Unforced.CertTorus.Main` uses
`integralEquationOfOrbit_holds`, and `NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`
uses `lerayKernelBound_holds` and `kernelConvSup_holds`.

## What stays open

Nothing: the statements are proved without hypotheses. The integral equation is for a field
that is already known to be a smooth orbit field and the velocity of an orbit; that such a
field exists is the first statement of the folder.
-/

@[expose] public section

noncomputable section

namespace Breakdown.FarField

/-- `LerayKernelBound`: there is `C` with `|lerayKernel i j k τ x| ≤ C/(‖x‖ + √τ)⁴` for `τ > 0`. -/
theorem lerayKernelBound_holds : LerayKernelBound :=
  lerayKernelBound_of_heatKernelBounds heatKernelBounds_holds

theorem lerayKernelC1_holds : LerayKernelC1 :=
  lerayKernelC1_of_heat heatKernelBounds_holds heatKernelPartials_holds

theorem lerayKernelDivFree_holds : LerayKernelDivFree :=
  lerayKernelDivFree_of_c1 heatKernelBounds_holds heatKernelPartials_holds lerayKernelC1_holds

theorem kernelL1Bound_holds : KernelL1Bound :=
  kernelL1Bound_of_bound lerayKernelBound_holds Breakdown.FarField.Internal.lerayKernel_measurable_all

/-- `KernelConvSup`: there is `C` with `‖kernelConv τ F y‖ ≤ C τ^{-1/2} A` for `τ > 0` and a
measurable tensor `F` with `‖F‖ ≤ A`. -/
theorem kernelConvSup_holds : KernelConvSup :=
  kernelConvSup_of_l1 kernelL1Bound_holds Breakdown.FarField.Internal.lerayKernel_measurable_all

theorem kernelConvTestDecay_holds : KernelConvTestDecay :=
  kernelConvTestDecay_of_kernel lerayKernelBound_holds Breakdown.FarField.Internal.lerayKernel_measurable_all
    lerayKernelC1_holds lerayKernelDivFree_holds

/-- A smooth orbit field that is the velocity of an orbit satisfies the integral equation
`W = profileBilin W W`. For every orbit `w` of the realization on the Fourier side and every `W`
with `IsSmoothOrbitField W q P R` and `IsVelocityOf w W`, `W s y = profileBilin W W s y` at every
`s` and `y`; this is `IntegralEquationOfOrbit`, without hypotheses. The proof is
`Breakdown.FarField.integralEquationOfOrbit_of_kernel` applied to five propositions (the bounds and
the derivatives of the heat kernel, the oddness of the Leray kernel, the scaling of both kernels,
integrals with values in `L⁶`) and to eighteen implications between propositions of the folder. -/
theorem integralEquationOfOrbit_holds : IntegralEquationOfOrbit :=
  integralEquationOfOrbit_of_kernel heatKernelBounds_holds heatKernelPartials_holds
    lerayKernelOdd_holds kernelScaling_holds intervalIntegralL6_holds
    lerayKernelBound_of_heatKernelBounds lerayKernel_continuous_measurable lerayKernelC1_of_heat
    lerayKernelDivFree_of_c1 kernelL1Bound_of_bound kernelConvSup_of_l1 heatConvTest_of_heat
    heatVelocity_of_heatConvTest kernelContraction_of_heat kernelConvTestDecay_of_kernel
    bilinTestKernel_of_kernel kernelConvL3Pointwise_of_bound
    (fun bt lp => bilinKernel_of_test_decay bt kernelConvTestDecay_holds lp)
    duhamelVelocityAE_holds duhamelChangeOfVariables_of_kernel duhamelContinuous_of_kernel
    heatPartVanishes_of_heat truncTendsto_of_kernel

end Breakdown.FarField
