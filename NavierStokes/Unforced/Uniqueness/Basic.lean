/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Base.Realization

/-!
# Solutions on a time interval, energy bounds, and the reading of fields from the space `X`

These are the definitions that connect a mild solution in the abstract space `X` with smooth fields
on `ℝ³`: a solution on `[0, T]`, bounded energy, a bounded gradient, and a reading map `vel` from
`X` into `L⁶`. The main one is `Breakdown.MildRegular`: every mild solution that starts from the
embedding of a test field is read by `vel` as a smooth solution on `[0, T]` with both bounds.
`NavierStokes.Unforced.Uniqueness.Blowup` and `NavierStokes.Unforced.Uniqueness.Main` take it as a
hypothesis, and the cutoff `Breakdown.radialCutoff` is used in 42 other modules.

## Motivation

The transfer theorem gives a mild solution in an abstract Hilbert space. The breakdown
statement on `ℝ³` is about smooth fields with bounded energy. Which notions connect the two?
(question `unforced`) This module defines them, for the last step of the chain `space`.

## The idea

A solution on `[0, T]` is a smooth pair of velocity and pressure that solves the
Navier–Stokes equations with viscosity one for `0 < t < T` and is divergence free. Two
bounds are named: the energy `∫ |u(t, x)|² dx` is bounded on `[0, T]`, and the velocity and
its gradient are bounded on `[0, T] × ℝ³`. The abstract space is connected to fields by a
bounded linear map `vel` into `L⁶`. `FieldReading` asks that `vel` is injective and commutes
with rotations and dilations. `MildRegular` asks that every mild solution from the embedding
of a test field is read by `vel` as a smooth solution with both bounds. The radial cutoff
`radialCutoff r` equals one for `|x| ≤ r` and zero for `|x| ≥ 2r`.

## Main results

The module has only definitions and one instance.

* **definition** `Breakdown.IsSolutionOn`: `u` and `p` are smooth on `[0, T] × ℝ³`,
  `∂ₜu + (u·∇)u = Δu - ∇p` for `0 < t < T`, and `div u = 0` on `[0, T]`.
* **definition** `Breakdown.EnergyBoundedOn`, `Breakdown.GradientBoundedOn`: the two bounds
  on `[0, T]` described above.
* **definition** `Breakdown.HasBoundedEnergy`, `Breakdown.NoBoundedSmoothSolution`: the energy
  is bounded for all `t ≥ 0`; and no smooth solution with viscosity `ν` from `u₀` has
  bounded energy.
* **definition** `Breakdown.FieldReading`: for a realization and a map `vel` into `L⁶`: an
  element with `vel x = 0` almost everywhere is zero, and `vel` sends the rotation and the
  dilation of the realization to the rotation and the dilation of fields.
* **definition** `Breakdown.MildRegular`: for every test field `φ`, every `T > 0` and every
  mild solution `u` on `[0, T]` with `u 0 = embed φ` there is a solution `(U, P)` on `[0, T]`
  with `U 0 = φ`, bounded energy, bounded gradient, and `vel (u t) = U t` almost everywhere.
* **definition** `Breakdown.radialCutoff`: `x ↦ smoothTransition (2 - |x|/r)`.

## Relations

The module uses `Breakdown.Realization` of `NavierStokes.Unforced.Base.Realization`.
`Breakdown.fieldReading_realization` and `Breakdown.mildRegular_realization` of
`NavierStokes.Unforced.Uniqueness.Space` prove the two properties for the realization on the
Fourier side. `Breakdown.noBoundedSmoothSolution_of_exports` uses the definitions, and the
cutoff is used in fifty modules of the library.

## What stays open

Nothing is proved here. `MildRegular` is a strong property of a realization; the modules
`Reg*` of this folder prove it for the realization on the Fourier side.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set

noncomputable section

namespace Breakdown

instance factOneLeSixExponent : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

/-- `u` and `p` are smooth on `[0, T] × ℝ³`, `∂ₜu + (u·∇)u = Δu - ∇p` for `0 < t < T`, and
`div u = 0` on `[0, T]`. -/
structure IsSolutionOn (T : ℝ) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Icc 0 T ×ˢ univ)
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Icc 0 T ×ˢ univ)
  momentum : ∀ t ∈ Ioo 0 T, ∀ x,
    deriv (fun τ => u τ x) t + advectionAt (u t) x = sumSecondPartialsAt (u t) x - gradientAt (p t) x
  incompressible : ∀ t ∈ Icc 0 T, ∀ x, divergenceAt (u t) x = 0

def EnergyBoundedOn (T : ℝ) (u : ℝ → Space → Space) : Prop :=
  ∃ A : ℝ, ∀ t ∈ Icc 0 T, ∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal A

def GradientBoundedOn (T : ℝ) (u : ℝ → Space → Space) : Prop :=
  ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ B ∧ ‖fderiv ℝ (u t) x‖ ≤ B

def HasBoundedEnergy (u : ℝ → Space → Space) : Prop :=
  ∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal C

def NoBoundedSmoothSolution (ν : ℝ) (u₀ : Space → Space) : Prop :=
  ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsSmoothSolution ν u₀ u p ∧ HasBoundedEnergy u

/-- The map `vel` reads the elements of the space of the realization `Rlz` as fields in `L⁶`: it is
injective and commutes with rotations and dilations. That is, `vel x = 0` almost everywhere implies
`x = 0`, `vel (Rlz.rot R x) = pushForward R (vel x)` and, for `μ > 0`,
`vel (Rlz.F.D μ x) = dilateField μ (vel x)`, both almost everywhere. -/
structure FieldReading {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Rlz : Realization X) (vel : X →L[ℝ] Lp (α := Space) Space 6) : Prop where
  injective : ∀ x, (vel x : Space → Space) =ᵐ[volume] 0 → x = 0
  rot : ∀ R x, (vel (Rlz.rot R x) : Space → Space) =ᵐ[volume] pushForward R (vel x)
  dil : ∀ μ, 0 < μ → ∀ x, (vel (Rlz.F.D μ x) : Space → Space) =ᵐ[volume] dilateField μ (vel x)

/-- Every mild solution from a test field is read by `vel` as a smooth solution with bounded energy.
In full: for every test field `φ`, every `T > 0` and every mild solution `u` on `[0, T]` with
`u 0 = Rlz.embed φ` there are `U` and `P` with `IsSolutionOn T U P`, `U 0 = φ`,
`EnergyBoundedOn T U`, `GradientBoundedOn T U` and `vel (u t) = U t` almost everywhere for every `t`
in `[0, T]`. `Breakdown.mildRegular_realization` proves it for the realization on the Fourier side,
and `Breakdown.agree_of_mildRegular` uses it as a hypothesis. -/
def MildRegular {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Rlz : Realization X) (vel : X →L[ℝ] Lp (α := Space) Space 6) : Prop :=
  ∀ φ, IsTestField φ → ∀ (u : ℝ → X) (T : ℝ), 0 < T → Rlz.F.IsMildOnIcc u 0 T → u 0 = Rlz.embed φ →
    ∃ (U : ℝ → Space → Space) (P : ℝ → Space → ℝ), IsSolutionOn T U P ∧ U 0 = φ ∧
      EnergyBoundedOn T U ∧ GradientBoundedOn T U ∧
      ∀ t ∈ Icc 0 T, (vel (u t) : Space → Space) =ᵐ[volume] U t

/-- `x ↦ smoothTransition (2 - |x|/r)`. -/
def radialCutoff (r : ℝ) (x : Space) : ℝ := Real.smoothTransition (2 - ‖x‖ / r)

end Breakdown
