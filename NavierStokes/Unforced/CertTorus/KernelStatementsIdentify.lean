/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatements
public import PDE.Analysis.Complex.Definitions

/-!
# Statements that identify the operators of the space `X` with convolutions

These propositions translate the heat flow `heatX` and the bilinear term `bilinX` of `X` into
convolutions with the heat kernel and the Leray kernel. The last one,
`Breakdown.FarField.BilinKernel`, says that `velocity (bilinX τ u u) = -kernelConv τ (v ⊗ v)` almost
everywhere for `τ > 0` and `u` in `X`, with `v` the velocity of `u`. The translation goes through
test fields (`HeatConvTest`, `BilinTestKernel`) and passes to all of `X` by density. Each
proposition is proved in the module of the same name, and
`NavierStokes.Unforced.CertTorus.KernelStatementsIntegral` builds on them.

## Motivation

The orbit of a weak profile lives in the space `X` on the Fourier side, with the heat flow
`heatX` and the bilinear term `bilinX`. The integral equation is written in physical space,
with the heat kernel and the Leray kernel. This module states the propositions that
translate one into the other. It serves the integral equation of an orbit in the proof that
a weak profile gives a profile, on the way from a cell system to the statement on the torus
(question `unforced`).

## The idea

The translation goes through test fields. For a test field the heat flow is the convolution
`heatConv τ` with the heat kernel (`HeatConvTest`), and the bilinear term is the embedding of
`-kernelConv τ (φ ⊗ φ)` (`BilinTestKernel`). The second fact needs that this convolution is a
decay field (`KernelConvTestDecay`) and the identity that contracts the Leray kernel with a
divergence free field (`KernelContraction`). Both identities pass to all elements of `X` by
density, on the level of velocities and almost everywhere (`HeatVelocity`, `BilinKernel`);
for the bilinear term this uses a bound of the convolution by the `L³` norm of the tensor at
each point (`KernelConvL3Pointwise`).

## Main results

* **definition** `Breakdown.FarField.heatConv`: `heatConv τ f (y) = ∫ G_τ(y - z) f(z) dz`.
* **definition** `Breakdown.FarField.HeatConvTest`: for a test field `ψ` and `τ > 0`,
  `heatConv τ ψ` is a decay field and `heatX τ (embedX ψ) = embedX (heatConv τ ψ)`.
* **definition** `Breakdown.FarField.HeatVelocity`: for `τ > 0` and `x` in `X`,
  `velocity (heatX τ x) = heatConv τ (velocity x)` almost everywhere.
* **definition** `Breakdown.FarField.KernelContraction`: for `τ > 0` and a test field `χ`,
  `∫ Σᵢ lerayKernel i j k τ (x - z) χᵢ(z) dz = ∂ₖ (heatConv τ χ)ⱼ (x)`.
* **definition** `Breakdown.FarField.KernelConvTestDecay`,
  `Breakdown.FarField.BilinTestKernel`: for a test field `φ`, `-kernelConv τ (φ ⊗ φ)` is a
  decay field, and `bilinX τ (embedX φ) (embedX φ)` is its embedding.
* **definition** `Breakdown.FarField.KernelConvL3Pointwise`: there is `C` with
  `‖kernelConv τ F y‖ ≤ C τ⁻¹ ‖F‖_{L³}` at every `y`, for `F` in `L³`, the integrals being
  defined.
* **definition** `Breakdown.FarField.BilinKernel`: for `τ > 0` and `u` in `X`,
  `velocity (bilinX τ u u) = -kernelConv τ (v ⊗ v)` almost everywhere, `v` the velocity of
  `u`.

The module has only definitions.

## Relations

The module imports `NavierStokes.Unforced.CertTorus.KernelStatements` and is imported by
`NavierStokes.Unforced.CertTorus.KernelStatementsIntegral`. The operators
`Breakdown.Freq.heatX`, `Breakdown.Freq.bilinX`, `Breakdown.Freq.embedX` and
`Breakdown.Freq.velocity` are defined in `NavierStokes.Unforced.FreqTr.Basic`. The
propositions are proved in the modules of the same names, for example
`NavierStokes.Unforced.CertTorus.HeatConvTest` and `NavierStokes.Unforced.CertTorus.BilinKernel`.

## What stays open

The module only states propositions. All of them are proved in the folder.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

open Freq

/-- The convolution of a vector field `f` with the heat kernel:
`heatConv τ f y = ∫ z, heatKernel τ (y - z) • f z`. -/
def heatConv (τ : ℝ) (f : Space → Space) (y : Space) : Space := ∫ z, heatKernel τ (y - z) • f z

/-- The proposition that for every test field `ψ` and every `τ > 0`, `heatConv τ ψ` is a decay field
and `heatX τ (embedX ψ) = embedX (heatConv τ ψ)`. -/
def HeatConvTest : Prop :=
  ∀ ψ : Space → Space, IsTestField ψ → ∀ τ : ℝ, 0 < τ →
    IsDecayField (heatConv τ ψ) ∧ heatX τ (embedX ψ) = embedX (heatConv τ ψ)

/-- The proposition that for `τ > 0` and `x` in `X`,
`velocity (heatX τ x) = heatConv τ (velocity x)` almost everywhere. -/
def HeatVelocity : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ x : X,
    (velocity (heatX τ x) : Space → Space) =ᵐ[volume] heatConv τ (velocity x : Space → Space)

/-- The proposition that for `τ > 0` and a test field `χ`, `∫ Σᵢ lerayKernel i j k τ (x - z) χᵢ(z)
dz = ∂ₖ (heatConv τ χ)ⱼ (x)` for all `j`, `k` and `x`. -/
def KernelContraction : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ χ : Space → Space, IsTestField χ → ∀ j k : Fin 3, ∀ x : Space,
    ∫ z, ∑ i : Fin 3, lerayKernel i j k τ (x - z) * χ z i = fderiv ℝ (heatConv τ χ) x (unitVector k) j

def KernelConvTestDecay : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ φ : Space → Space, IsTestField φ →
    IsDecayField (fun y => -kernelConv τ (tensorField φ φ) y)

def BilinTestKernel : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ φ : Space → Space, IsTestField φ →
    bilinX τ (embedX φ) (embedX φ) = embedX (fun y => -kernelConv τ (tensorField φ φ) y)

/-- The proposition that there is `C` with `‖kernelConv τ F y‖ ≤ C τ⁻¹ ‖F‖_{L³}` for every `τ > 0`,
every tensor field `F` in `L³` and every `y`. It also says that each integrand
`z ↦ ∑ j, ∑ k, lerayKernel i j k τ (y - z) * F z j k` of `kernelConv τ F y` is integrable. -/
def KernelConvL3Pointwise : Prop :=
  ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ F : Space → Fin 3 → Fin 3 → ℝ, MemLp F 3 volume → ∀ y : Space,
    (∀ i : Fin 3, Integrable (fun z => ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y - z) * F z j k)) ∧
      ‖kernelConv τ F y‖ ≤ C * τ ^ (-(1 : ℝ)) * (eLpNorm F 3 volume).toReal

/-- The proposition that for `τ > 0` and `u` in `X`,
`velocity (bilinX τ u u) = -kernelConv τ (tensorField v v)` almost everywhere, where
`v = velocity u`. -/
def BilinKernel : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ u : X,
    (velocity (bilinX τ u u) : Space → Space) =ᵐ[volume]
      fun y => -kernelConv τ (tensorField (velocity u : Space → Space) (velocity u : Space → Space)) y

end Breakdown.FarField
