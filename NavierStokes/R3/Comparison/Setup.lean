/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.ProblemStatement
import NavierStokes.Analysis.Periodic.Uniqueness
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Common definitions for whole-space comparison

The comparison argument of Lemma 10.5 works with volume integrals over `ℝ³`: the plain
`L²` energy, the gradient density, and energies and dissipations weighted by a cutoff.
`dissipationRoot` and `cutoffL6` are the two quantities linked by the Sobolev inequality
for the cut difference `φ⁴ w`.

## Main definitions

* `comparisonLpNorm`: the `Lᵖ` norm on `ℝ³`.
* `weightedEnergy`, `weightedDissipation`: the energy and dissipation weighted by a cutoff.
* `dissipationRoot`, `cutoffL6`: the two sides of the cutoff Sobolev inequality.
* `tensorDiff`: the difference of the advection tensors.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the tensor `gᵢⱼ` and the quantities `E_R`, `A_R` and `B_R`.
-/


noncomputable section

open Set MeasureTheory
open scoped ContDiff BigOperators ENNReal InnerProductSpace

namespace NavierStokesR3.Comparison

open ProblemStatement

export NavierStokes.PeriodicUniqueness (slab)

/-- The `Lᵖ` norm on `ℝ³` with Lebesgue measure. -/
abbrev comparisonLpNorm {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (f : ℝ^3 → E) : ℝ :=
  lpNorm f p (volume : Measure ℝ^3)

/-- The squared `L²` norm `∫ ‖f‖²`. -/
def l2Sq {E : Type*} [NormedAddCommGroup E] (f : ℝ^3 → E) : ℝ :=
  ∫ x : ℝ^3, ‖f x‖ ^ 2

/-- The squared gradient density `∑ᵢ ‖∂ᵢf‖²`. -/
def gradientSq (f : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ :=
  ∑ i : Fin 3, ‖∂[i] f x‖ ^ 2

/-- The weighted energy `∫ χ ‖w(t)‖²`. -/
def weightedEnergy (χ : ℝ^3 → ℝ) (w : VelocityField) (t : ℝ) : ℝ :=
  ∫ x : ℝ^3, χ x * ‖w (t, x)‖ ^ 2

/-- The formal time derivative of the weighted energy, `∫ χ · 2⟪w, ∂ₜw⟫`. -/
def weightedEnergyRate (χ : ℝ^3 → ℝ) (w : VelocityField) (t : ℝ) : ℝ :=
  ∫ x : ℝ^3, χ x * (2 * ⟪w (t, x),
    NavierStokes.ProblemStatement.temporalDerivative w t x⟫_ℝ)

/-- The weighted dissipation `∫ χ |∇w(t)|²`. -/
def weightedDissipation (χ : ℝ^3 → ℝ) (w : VelocityField) (t : ℝ) : ℝ :=
  ∫ x : ℝ^3, χ x * gradientSq (fun y ↦ w (t, y)) x

/-- The square root of the dissipation weighted by `φ⁸`. -/
def dissipationRoot (φ : ℝ^3 → ℝ) (w : VelocityField) (t : ℝ) : ℝ :=
  Real.sqrt (weightedDissipation (fun x ↦ φ x ^ 8) w t)

/-- The `L⁶` norm of `φ⁴ w(t)`. -/
def cutoffL6 (φ : ℝ^3 → ℝ) (w : VelocityField) (t : ℝ) : ℝ :=
  comparisonLpNorm 6 (fun x ↦ (φ x ^ 4) • w (t, x))

/-- The difference of the advection tensors `uᵢuⱼ - vᵢvⱼ`. -/
def tensorDiff (u v : VelocityField) (t : ℝ) (i j : Fin 3) (x : ℝ^3) : ℝ :=
  u (t, x) i * u (t, x) j - v (t, x) i * v (t, x) j

end NavierStokesR3.Comparison
