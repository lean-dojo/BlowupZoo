/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs

/-!
# The fractional equations: the dissipation `(-Δ)^α`, the two conclusions and the hypothesis

## Motivation

The library proves an analogue of its theorems for the equations with the fractional
dissipation `ν(-Δ)^α` in place of `-νΔ`. This module holds the definitions of that analogue:
the operator, what a smooth solution is, the two conclusions and the hypothesis, a profile
that is steady in a rotating frame. It is the statement layer of the analogue with fractional
dissipation (question `unforced`). The cell layer of the unforced equations also reaches it.

## The idea

For a field `f`, `secondOrderRemainder f x z = f(x + z) - f(x) - Df(x)z - ½D²f(x)(z, z)`. The
operator is `fractionalPowerAt α f x = c_α⁻¹ ∫ |z|^{-(3+2α)} secondOrderRemainder f x z dz`,
with the constant `c_α = ∫ |z|^{-(3+2α)} (cos z₁ - 1 + z₁²/2) dz`. The integral is the integral
of Mathlib, which is zero when the integrand is not integrable. For `1 < α < 3/2` and a
Schwartz field the Fourier symbol of the operator is `(2π|ξ|)^{2α}` (`Breakdown.symbol`), so it
is `(-Δ)^α` there. The equations are `∂ₜu + (u·∇)u + ν(-Δ)^α u = -∇p`, `div u = 0`. The
hypothesis asks for `U`, `P`, a rate `a` and `ν > 0` with
`(1 - 1/(2α))U + (1/(2α)) y·∇U + a(∇U·Jy - JU) + ν(-Δ)^α U + (U·∇)U + ∇P = 0`, where
`Jy = (-y₂, y₁, 0)` is the velocity of the rotation about the third axis. This is the equation
of a self-similar solution whose profile turns about the axis at the rate `a` in self-similar
time. It is not periodic in time.

## Main results

The module has only definitions.

* **definition** `Breakdown.secondOrderRemainder`: the remainder of the Taylor polynomial of
  order two of `f` at `x`, at the increment `z`.
* **definition** `Breakdown.fractionalNormalizer`: the constant `c_α` above.
* **definition** `Breakdown.fractionalPowerAt`: the operator above, at the point `x`.
* **definition** `Breakdown.IsFractionalSolution`: `u` and `p` are smooth on `[0, ∞) × ℝ³`,
  `u(0) = u₀`, and the two equations hold for `t > 0`, with the exponent `α` and the
  viscosity `ν`.
* **definition** `Breakdown.FractionalBreakdownOnSpace`: for every `ν > 0` there is a smooth
  divergence-free `u₀` with compact support such that no solution from `u₀` has `∫ |u(t)|²`
  bounded uniformly in `t ≥ 0`.
* **definition** `Breakdown.FractionalBreakdownOnTorus`: for every `ν > 0` there is a smooth
  divergence-free `u₀` of period one in each coordinate such that no solution from `u₀` has a
  velocity of period one in each coordinate at every time.
* **definition** `Breakdown.axialTurn`, `Breakdown.rotatingProfileResidual`: the vector `Jy`
  and the left side of the profile equation.
* **definition** `Breakdown.RotatingFractionalProfileExists`: there are `U`, `P`, `a`, `ν > 0`
  with `U`, `P` and `(-Δ)^α U` smooth, the residual zero, `U` divergence free and not
  identically zero, and for every `j` a constant `C` with
  `|∇ʲU| ≤ C(1 + |y|)^{-(2α-1+j)}`, `|∇^{j+1}P| ≤ C(1 + |y|)^{-(4α-1+j)}` and
  `|∇ʲ(-Δ)^α U| ≤ C(1 + |y|)^{-(4α-1+j)}`.

## Relations

The module uses `Breakdown.advectionAt`, `Breakdown.gradientAt` and `Breakdown.divergenceAt` of
`NavierStokes.Unforced.Defs`. It is imported by `NavierStokes.Unforced.Frac.StOperator`,
`NavierStokes.Unforced.Frac.StRealize`, `NavierStokes.Unforced.Frac.StTorusBasic`,
`NavierStokes.Unforced.FracCert.Defs` and `NavierStokes.Unforced.FracCell.CellSystemDefs`. The
two conclusions are derived from the hypothesis in `NavierStokes.Unforced.Frac.Main`.

## What stays open

The module only defines. `Breakdown.RotatingFractionalProfileExists` is the hypothesis of the
fractional theorems, and this module does not prove it.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

def secondOrderRemainder (f : Space → Space) (x z : Space) : Space :=
  f (x + z) - f x - fderiv ℝ f x z - (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f x ![z, z]

def fractionalNormalizer (α : ℝ) : ℝ :=
  ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (z 0) - 1 + (z 0) ^ 2 / 2)

def fractionalPowerAt (α : ℝ) (f : Space → Space) (x : Space) : Space :=
  (fractionalNormalizer α)⁻¹ • ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder f x z

structure IsFractionalSolution (α ν : ℝ) (u₀ : Space → Space)
    (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  initial : ∀ x, u 0 x = u₀ x
  momentum : ∀ t > 0, ∀ x,
    deriv (fun τ => u τ x) t + advectionAt (u t) x + ν • fractionalPowerAt α (u t) x =
      -gradientAt (p t) x
  incompressible : ∀ t > 0, ∀ x, divergenceAt (u t) x = 0

def FractionalBreakdownOnSpace (α : ℝ) : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
    (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsFractionalSolution α ν u₀ u p ∧
      ∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal C

def FractionalBreakdownOnTorus (α : ℝ) : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧
    (∀ i x, u₀ (x + unitVector i) = u₀ x) ∧ (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsFractionalSolution α ν u₀ u p ∧
      ∀ t ≥ 0, ∀ i x, u t (x + unitVector i) = u t x

def axialTurn (y : Space) : Space :=
  EuclideanSpace.single 0 (-(y 1)) + EuclideanSpace.single 1 (y 0)

def rotatingProfileResidual (α a ν : ℝ) (U : Space → Space) (P : Space → ℝ) (y : Space) :
    Space :=
  (1 - 1 / (2 * α)) • U y + (1 / (2 * α)) • fderiv ℝ U y y
    + a • (fderiv ℝ U y (axialTurn y) - axialTurn (U y))
    + ν • fractionalPowerAt α U y + advectionAt U y + gradientAt P y

def RotatingFractionalProfileExists (α : ℝ) : Prop :=
  ∃ (U : Space → Space) (P : Space → ℝ) (a ν : ℝ), 0 < ν ∧
    ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ (fractionalPowerAt α U) ∧
    (∀ y, rotatingProfileResidual α a ν U P y = 0) ∧
    (∀ y, divergenceAt U y = 0) ∧
    (∃ y, U y ≠ 0) ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ y : Space,
      ‖iteratedFDeriv ℝ j U y‖ ≤ C * (1 + ‖y‖) ^ (-(2 * α - 1 + j)) ∧
      ‖iteratedFDeriv ℝ (j + 1) P y‖ ≤ C * (1 + ‖y‖) ^ (-(4 * α - 1 + j)) ∧
      ‖iteratedFDeriv ℝ j (fractionalPowerAt α U) y‖ ≤ C * (1 + ‖y‖) ^ (-(4 * α - 1 + j))

end Breakdown
