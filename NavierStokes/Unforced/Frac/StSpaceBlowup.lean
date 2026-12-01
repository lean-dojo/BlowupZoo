/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Frac.StProfile
public import PDE.Analysis.Complex.Definitions

/-!
# Three statements that end the fractional chain on the whole space

## Motivation

After the transfer theorem there is a mild solution in `Freq.X` that converges to the orbit
in self-similar variables. Which statements turn this into the nonexistence of a global
smooth solution of bounded energy? This module states the three that are left. It serves the
analogue with fractional dissipation of the last steps of the chain on `ℝ³`
(question `unforced`).

## The idea

The three propositions mirror the end of the chain for the Navier-Stokes equations. First, a
mild solution in `Freq.X` that starts at a test field is, through its velocity, a smooth
solution of the fractional equation with bounded energy and bounded velocity and gradient.
Second, a curve `u` that converges to an orbit at a rate `(1-t)^κ` in self-similar variables
cannot have a velocity that is continuous on `[0, 1] × ℝ³`. In the Navier-Stokes chain the
reason is that such a velocity is bounded near the origin, so its rescaling tends to zero
there, while the orbit does not. Third, the conclusion for viscosity one: if a rotating
profile exists, some smooth, compactly supported, divergence-free datum has no global smooth
solution of bounded energy.

## Main results

The module has only definitions: three propositions with a parameter `α`.

* **definition** `Breakdown.FracMildRegularStatement`: for every scaled framework on
  `Freq.X` whose heat flow and bilinear term are the fractional ones, every test field `φ`
  and every mild solution `u` on `[0, T]`, `T > 0`, with `u(0) = embedX φ`, there are `U`,
  `P` with `FracSolutionOn α T U P`, `U(0) = φ`, bounded energy, bounded velocity and
  gradient, and `velocity (u t) = U(t)` almost everywhere for `t ∈ [0, T]`.
* **definition** `Breakdown.FracOrbitRateFalseStatement`: for a framework whose dilation is
  the fractional one, an orbit `w` for a rotation, a curve `u` with
  `‖D(1-t) u(t) - w(-log(1-t))‖ ≤ C (1-t)^κ` on `[0, 1)`, `κ > 0`, and a field `v` that is
  continuous on `[0, 1] × ℝ³` with `velocity (u t) = v(t)` almost everywhere for `t < 1`: a
  contradiction.
* **definition** `Breakdown.FracSpaceUnitBreakdownStatement`: if
  `RotatingFractionalProfileExists α`, there is a smooth, compactly supported,
  divergence-free `u₀` with `FracNoBoundedSolution α u₀`.

## Relations

The module imports `NavierStokes.Unforced.Frac.StSpace` (`Breakdown.FracSolutionOn`,
`Breakdown.FracNoBoundedSolution`) and `NavierStokes.Unforced.Frac.StProfile`. The modules
`NavierStokes.Unforced.Frac.RegPowerGlue`, `NavierStokes.Unforced.Frac.SpaceOrbitRate` and
`NavierStokes.Unforced.Frac.SpaceUnitBreakdown` use one proposition each as their goal, and
`NavierStokes.Unforced.Frac.SpaceExports` closes them on the way to the headline theorem
`Breakdown.fractional_breakdown_on_space`.

## What stays open

Nothing is proved here. The third proposition is an implication from the existence of a
rotating profile, which Lean does not prove.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

def FracMildRegularStatement (α : ℝ) : Prop :=
  ∀ F : ScaledMildFramework Freq.X (dilExponent α), F.G = Freq.fracHeatX α → F.K = Freq.fracBilinX α →
    ∀ φ, IsTestField φ → ∀ (u : ℝ → Freq.X) (T : ℝ), 0 < T → F.IsMildOnIcc u 0 T →
    u 0 = Freq.embedX φ →
    ∃ (U : ℝ → Space → Space) (P : ℝ → Space → ℝ), FracSolutionOn α T U P ∧ U 0 = φ ∧
      EnergyBoundedOn T U ∧ GradientBoundedOn T U ∧
      ∀ t ∈ Icc 0 T, (Freq.velocity (u t) : Space → Space) =ᵐ[volume] U t

def FracOrbitRateFalseStatement (α : ℝ) : Prop :=
  ∀ F : ScaledMildFramework Freq.X (dilExponent α), F.D = Freq.fracDilX α →
    ∀ (R : Space ≃ₗᵢ[ℝ] Space) (w : ℝ → Freq.X) (P : ℝ), F.IsOrbit (Freq.rotX R) w P →
    ∀ (u : ℝ → Freq.X) (C κ : ℝ), 0 < κ →
    (∀ t ∈ Ico (0 : ℝ) 1, ‖F.D (1 - t) (u t) - w (-Real.log (1 - t))‖ ≤ C * (1 - t) ^ κ) →
    ∀ v : ℝ → Space → Space, ContinuousOn (fun z : ℝ × Space => v z.1 z.2) (Icc 0 1 ×ˢ univ) →
    (∀ t ∈ Ico (0 : ℝ) 1, (Freq.velocity (u t) : Space → Space) =ᵐ[volume] v t) → False

def FracSpaceUnitBreakdownStatement (α : ℝ) : Prop :=
  RotatingFractionalProfileExists α → ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
    (∀ x, divergenceAt u₀ x = 0) ∧ FracNoBoundedSolution α u₀

end Breakdown
