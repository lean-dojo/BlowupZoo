/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Graph.Potential.PressurePotential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Radial reconstruction of a scalar potential

The radial integral of a smooth gradient field is the potential normalized to vanish at the origin.
It is smooth and has the given field as gradient.

## Main definitions

* `radialPotential`: the scalar radial integral of a spatial vector field, based at the origin

## Main results

* `radialPotential_eq_sub`: the radial integral of a gradient is the potential minus its value at
  the origin
* `radialPotential_smooth`: the radial reconstruction of a smooth gradient is smooth
* `radialPotential_gradient`: the radial reconstruction has the given gradient

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CanonicalGraphPotential

open MeasureTheory Set InnerProductSpace
open scoped ContDiff Gradient

/-- The scalar radial integral of a spatial vector field, based at the origin. -/
@[expose] def radialPotential (V : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ :=
  ∫ s in (0 : ℝ)..1, ⟪V (s • x), x⟫_ℝ

/-- The radial integral is normalized to vanish at the origin. -/
theorem radialPotential_zero (V : ℝ^3 → ℝ^3) : radialPotential V 0 = 0 := by cas

/-- The radial integral of a gradient is the potential minus its value at the origin. -/
private theorem radialPotential_eq_sub (V : ℝ^3 → ℝ^3) (hV : Continuous V)
    (q : ℝ^3 → ℝ) (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, ∇ q x = V x)
    (x : ℝ^3) : radialPotential V x = q x - q 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ q (r • x)) ⟪V (s • x), x⟫_ℝ s := by
    have h := ((hq.differentiable (by simp)) (s • x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const x)
    simpa only [Function.comp_def, id_eq, one_smul, ← inner_gradient_left, hgrad] using h
  have hi : IntervalIntegrable (fun s : ℝ ↦ ⟪V (s • x), x⟫_ℝ) volume 0 1 :=
    ((hV.comp (continuous_id.smul continuous_const)).inner continuous_const).intervalIntegrable 0 1
  simpa only [radialPotential, one_smul, zero_smul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hi

/-- The radial reconstruction of a smooth gradient is smooth. -/
theorem radialPotential_smooth (V : ℝ^3 → ℝ^3) (hV : Continuous V)
    (q : ℝ^3 → ℝ) (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, ∇ q x = V x) :
    ContDiff ℝ ∞ (radialPotential V) := by
  have he : radialPotential V = fun x ↦ q x - q 0 :=
    funext (radialPotential_eq_sub V hV q hq hgrad)
  rw [he]
  exact hq.sub contDiff_const

/-- The radial reconstruction has the given gradient. -/
theorem radialPotential_gradient (V : ℝ^3 → ℝ^3) (hV : Continuous V)
    (q : ℝ^3 → ℝ) (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, ∇ q x = V x)
    (x : ℝ^3) : ∇ (radialPotential V) x = V x := by
  have he : radialPotential V = fun x ↦ q x - q 0 :=
    funext (radialPotential_eq_sub V hV q hq hgrad)
  rw [he, gradient, fderiv_sub_const]
  exact hgrad x

end Euler.CanonicalGraphPotential
