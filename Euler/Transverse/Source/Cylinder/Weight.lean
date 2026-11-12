/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Source.Cylinder.Equation
public import Euler.Transverse.Source.Cylinder.Forward.Sobolev
import Euler.Analysis.Cylinder.Lp.Coefficients.TimeWeight

/-!
# The profile estimate belongs to the unnormalized PDE solution

The weighted construction is the solution with physical forcing `g f`, divided
by `g`. This is an algebraic identity of continuous paths.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceCylinderEquation

open Set ContinuousLinearMap Euler.LpCylinderPaths Euler.LpCylinderRectangular
  Euler.SourceForwardCoefficient Euler.SourceCylinderForward Euler.SourceCylinderForwardSobolev
  Euler.ContinuousTimeWeight Euler.LinearDuhamel
open scoped BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
  (f : C(Icc (0 : ℝ) T, Supported period E S hS)) (a₀ : Supported period U S hS)

/-- The raw Duhamel solution with forcing `g f` is `g` times the normalized coordinates. -/
theorem coordinates_weight_eq :
    coordinates period S hS T hT Q Q₁ c hc hQ (weight g f) a₀ =
      weight g (normalizedCoordinates period T hT S hS Q Q₁ c hc hQ g hg f a₀) := by
  change (evolution period T hT Q Q₁ c hc hQ S hS).solution
      (supportedMultiplierMap period S hS (sourceForcing Q c hc hQ) (weight g f)) a₀ =
    weight g (normalize g hg ((evolution period T hT Q Q₁ c hc hQ S hS).solution
      (weight g (supportedMultiplierMap period S hS (sourceForcing Q c hc hQ) f)) a₀))
  exact (congrArg ((evolution period T hT Q Q₁ c hc hQ S hS).solution · a₀)
    (supportedMultiplier_weight period S hS g (sourceForcing Q c hc hQ) f)).trans
      (weight_normalize (E := Supported period U S hS) g hg _).symm

/-- The physical reconstruction satisfies the same profile identity. -/
private theorem velocity_weight_eq :
    velocity period S hS T hT Q Q₁ c hc hQ (weight g f) a₀ =
      weight g (normalizedVelocity period T hT S hS Q Q₁ c hc hQ g hg f a₀) := by
  change supportedMultiplierMap period S hS Q.field
      (coordinates period S hS T hT Q Q₁ c hc hQ (weight g f) a₀) =
    weight g (supportedMultiplierMap period S hS Q.field
      (normalizedCoordinates period T hT S hS Q Q₁ c hc hQ g hg f a₀))
  exact (congrArg (supportedMultiplierMap period S hS Q.field)
    (coordinates_weight_eq period S hS T hT Q Q₁ c hc hQ g hg f a₀)).trans
      (supportedMultiplier_weight period S hS g Q.field _)

/-- Dividing the full-cylinder physical velocity by `g` gives the normalized velocity. -/
theorem normalized_full_velocity_eq :
    normalize g hg
      (includePath period S hS (velocity period S hS T hT Q Q₁ c hc hQ (weight g f) a₀)) =
      includePath period S hS (normalizedVelocity period T hT S hS Q Q₁ c hc hQ g hg f a₀) := by
  rw [velocity_weight_eq,include_weight,normalize_weight]

end Euler.SourceCylinderEquation
