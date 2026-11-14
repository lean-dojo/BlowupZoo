/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Rectangular.Basic
public import Euler.Analysis.Continuous.Time.Weight

/-!
# Scalar time weights on cylinder paths

Multiplying a continuous cylinder path by a scalar time weight `g` commutes with supported
multipliers, with inclusion into cylinder L², and with mixed translations. Normalizing by a positive
weight commutes with translations as well.

## Main results

* `supportedMultiplier_weight`: supported multipliers commute with scalar time weights
* `include_weight`: inclusion commutes with scalar time weights
* `translate_weight`: mixed translation commutes with scalar time weights
* `translate_normalize`: mixed translation commutes with normalization by a positive weight

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderRectangular

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.ContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (S : Set ℝ^3) (hS : MeasurableSet S) (g : C(K, ℝ))

/-- Supported multipliers commute with scalar time weights. -/
theorem supportedMultiplier_weight (A : C(K, ℝ^3 →ᵇ E →L[ℝ] F))
    (u : C(K, Supported period E S hS)) :
    supportedMultiplierMap period S hS A (weight g u) =
      weight g (supportedMultiplierMap period S hS A u) := by
  apply ContinuousMap.ext
  intro t
  exact (supportedOperatorMap period S hS (A t)).map_smul (g t) (u t)

/-- Inclusion commutes with scalar time weights. -/
theorem include_weight (u : C(K, Supported period E S hS)) :
    includePath period S hS (weight g u) = weight g (includePath period S hS u) := by rfl

/-- Mixed translation commutes with scalar time weights. -/
theorem translate_weight (a : LiftTangent) (u : C(K, CylinderL2 period E)) :
    pathTranslate period a (weight g u) = weight g (pathTranslate period a u) := by
  apply ContinuousMap.ext
  intro t
  exact (translate period a).map_smul (g t) (u t)

/-- Mixed translation commutes with normalization by a positive weight. -/
theorem translate_normalize (hg : ∀ t, 0 < g t) (a : LiftTangent) (u : C(K, CylinderL2 period E)) :
    pathTranslate period a (normalize g hg u) = normalize g hg (pathTranslate period a u) :=
  translate_weight period (reciprocal g hg) a u

end Euler.LpCylinderRectangular
