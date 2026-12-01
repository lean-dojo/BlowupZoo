/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.Defs

/-!
# Statements on the heat kernel and the Leray kernel

We state here, one proposition per lemma, the properties of the heat kernel and of the Leray kernel
that the integral equation and the decay estimates rest on. Among them is
`Breakdown.FarField.LerayKernelBound`: there is `C` with `|lerayKernel i j k τ x| ≤ C/(‖x‖ + √τ)⁴`
for `τ > 0`. The others cover the heat kernel and its derivatives, the continuity, smoothness, zero
divergence, oddness and scaling of the Leray kernel, its `L¹` norm and the sup bound of the
convolution. `NavierStokes.Unforced.CertTorus.IntegralEquationClosed` records `LerayKernelBound` and
four others without hypotheses.

## Motivation

The integral equation of a profile and the decay estimates rest on properties of two explicit
kernels. This module states them, one proposition per lemma: bounds, derivatives, continuity,
smoothness, zero divergence, oddness, scaling, the `L¹` norm and the sup bound of the
convolution. It serves the integral equation of an orbit and the decay of the far field in
the proof that a weak profile gives a profile, on the way from a cell system to the
statement on the torus (question `unforced`).

## The idea

The kernel `lerayKernel i j k τ` is `δᵢⱼ ∂ₖ G_τ + ∫ ∂ᵢ∂ⱼ∂ₖ G_ρ dρ` over `ρ > τ`, with `G` the
heat kernel. Every property of it comes from the heat kernel. Bounds of `G` and of its first
and third derivatives in the variable `|x| + √τ` give `|K| ≤ C (|x| + √τ)⁻⁴`. This bound is
integrable in `x` with integral of the order `τ^{-1/2}`, which gives the bound of the
convolution with a bounded tensor. The zero divergence in the first index expresses that the
kernel contains the projection on divergence free fields. The scaling
`K(μτ, √μ x) = μ⁻² K(τ, x)` is the parabolic scaling of the equations.

## Main results

* **definition** `Breakdown.FarField.HeatKernelBounds`,
  `Breakdown.FarField.HeatKernelPartials`: there is `C` with `G_τ ≤ C/(|x| + √τ)³`,
  `|x_k/(2τ) G_τ| ≤ C/(|x| + √τ)⁴` and `|heatKernelThird| ≤ C/(|x| + √τ)⁶`; and the formulas
  for the first derivative of `G_τ` and for `heatKernelThird` as a derivative.
* **definition** `Breakdown.FarField.LerayKernelBound`: there is `C` with
  `|lerayKernel i j k τ x| ≤ C/(‖x‖ + √τ)⁴` for `τ > 0`.
* **definition** `Breakdown.FarField.LerayKernelJointContinuous`,
  `Breakdown.FarField.LerayKernelMeasurable`, `Breakdown.FarField.LerayKernelC1`: continuity
  in `(τ, x)` on `τ > 0`; measurability in `(τ, x)`; `C¹` in `x` for each `τ > 0`.
* **definition** `Breakdown.FarField.LerayKernelDivFree`, `Breakdown.FarField.LerayKernelOdd`:
  `Σᵢ ∂ᵢ lerayKernel i j k τ = 0` for `τ > 0`; `lerayKernel i j k τ (-x) = -lerayKernel i j k τ x`.
* **definition** `Breakdown.FarField.KernelScaling`: the scaling of both kernels under
  `(τ, x) ↦ (μτ, √μ x)`.
* **definition** `Breakdown.FarField.KernelL1Bound`, `Breakdown.FarField.KernelConvSup`: the
  kernel is integrable with `∫ |lerayKernel i j k τ| ≤ C τ^{-1/2}`; and
  `‖kernelConv τ F y‖ ≤ C τ^{-1/2} A` for a measurable `F` bounded by `A`.

The module has only definitions.

## Relations

The module imports `NavierStokes.Unforced.CertTorus.Defs`, where the kernels are defined.
Eight modules import it, among them `NavierStokes.Unforced.CertTorus.DecayStatements` and
`NavierStokes.Unforced.CertTorus.KernelStatementsIdentify`. The propositions are proved in
`NavierStokes.Unforced.CertTorus.HeatKernelBounds`,
`NavierStokes.Unforced.CertTorus.HeatKernelPartials`,
`NavierStokes.Unforced.CertTorus.LerayKernelBound`,
`NavierStokes.Unforced.CertTorus.LerayKernelContinuity`,
`NavierStokes.Unforced.CertTorus.LerayKernelC1`,
`NavierStokes.Unforced.CertTorus.LerayKernelDivFree`,
`NavierStokes.Unforced.CertTorus.LerayKernelOdd`, `NavierStokes.Unforced.CertTorus.KernelScaling`,
`NavierStokes.Unforced.CertTorus.KernelL1Bound` and
`NavierStokes.Unforced.CertTorus.KernelConvSup`.

## What stays open

The module only states propositions. All of them are proved in the folder.
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` records those on the Leray kernel
without hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

open Freq

def HeatKernelBounds : Prop :=
  ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ x : Space,
    heatKernel τ x ≤ C / (‖x‖ + Real.sqrt τ) ^ 3 ∧
    (∀ k : Fin 3, |x k / (2 * τ) * heatKernel τ x| ≤ C / (‖x‖ + Real.sqrt τ) ^ 4) ∧
    ∀ i j k : Fin 3, |heatKernelThird i j k τ x| ≤ C / (‖x‖ + Real.sqrt τ) ^ 6

def HeatKernelPartials : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ x : Space,
    HasFDerivAt (heatKernel τ)
      (∑ k : Fin 3, (-(x k / (2 * τ)) * heatKernel τ x) • (EuclideanSpace.proj k : Space →L[ℝ] ℝ)) x ∧
    ∀ i j k : Fin 3,
      fderiv ℝ (fun z : Space =>
        (z j * z k / (4 * τ ^ 2) - (if j = k then 1 / (2 * τ) else 0)) * heatKernel τ z) x (unitVector i) =
        heatKernelThird i j k τ x

/-- The proposition that the Leray kernel decays with the fourth power. That is, there is `C` with
`|lerayKernel i j k τ x| ≤ C / (‖x‖ + Real.sqrt τ) ^ 4` for all `i`, `j`, `k`, `x` and `τ > 0`. -/
def LerayKernelBound : Prop :=
  ∃ C : ℝ, ∀ i j k : Fin 3, ∀ τ : ℝ, ∀ x : Space, 0 < τ →
    |lerayKernel i j k τ x| ≤ C / (‖x‖ + Real.sqrt τ) ^ 4

def LerayKernelJointContinuous : Prop :=
  ∀ i j k : Fin 3, ContinuousOn (fun p : ℝ × Space => lerayKernel i j k p.1 p.2) (Ioi 0 ×ˢ univ)

def LerayKernelMeasurable : Prop :=
  ∀ i j k : Fin 3, Measurable (fun p : ℝ × Space => lerayKernel i j k p.1 p.2)

def LerayKernelC1 : Prop :=
  ∀ i j k : Fin 3, ∀ τ : ℝ, 0 < τ → ContDiff ℝ 1 (lerayKernel i j k τ)

def LerayKernelDivFree : Prop :=
  ∀ j k : Fin 3, ∀ τ : ℝ, 0 < τ → ∀ x : Space,
    ∑ i : Fin 3, fderiv ℝ (lerayKernel i j k τ) x (unitVector i) = 0

def LerayKernelOdd : Prop :=
  ∀ i j k : Fin 3, ∀ τ : ℝ, ∀ x : Space, lerayKernel i j k τ (-x) = -lerayKernel i j k τ x

/-- The proposition that the heat kernel and the Leray kernel scale under
`(τ, x) ↦ (μ * τ, Real.sqrt μ • x)`. For `μ > 0` and `τ > 0`, `heatKernel (μ * τ) (Real.sqrt μ • x)
= (μ * Real.sqrt μ)⁻¹ * heatKernel τ x` and `lerayKernel i j k (μ * τ) (Real.sqrt μ • x) = (μ ^ 2)⁻¹
* lerayKernel i j k τ x`. -/
def KernelScaling : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ τ : ℝ, 0 < τ → ∀ x : Space,
    heatKernel (μ * τ) (Real.sqrt μ • x) = (μ * Real.sqrt μ)⁻¹ * heatKernel τ x ∧
    ∀ i j k : Fin 3, lerayKernel i j k (μ * τ) (Real.sqrt μ • x) = (μ ^ 2)⁻¹ * lerayKernel i j k τ x

def KernelL1Bound : Prop :=
  ∃ C : ℝ, ∀ i j k : Fin 3, ∀ τ : ℝ, 0 < τ →
    Integrable (lerayKernel i j k τ) ∧ ∫ x, |lerayKernel i j k τ x| ≤ C * τ ^ (-(1 / 2 : ℝ))

def KernelConvSup : Prop :=
  ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ F : Space → Fin 3 → Fin 3 → ℝ, Measurable F → ∀ A : ℝ,
    (∀ z, ‖F z‖ ≤ A) → ∀ y, ‖kernelConv τ F y‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * A

end Breakdown.FarField
