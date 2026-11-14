/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Cylinder.Dirichlet.Regularity
import Euler.Analysis.Cylinder.Lp.PathBounds

/-!
# Coefficient orbit bounds for the cylinder history inverse

The translated frame, frame derivative and Hessian lift to operator paths on cylinder L² with
constant one, so each derivative of their translation orbits is bounded by the corresponding
derivative bound of the translated coefficient path.

## Main results

* `frameOrbit_bound`: derivative bounds for the translated frame operator paths
* `frameDerivativeOrbit_bound`: derivative bounds for the translated first frame derivative paths
* `hessianOrbit_bound`: derivative bounds for the translated Hessian operator paths

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.MeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

attribute [local instance] inputL2NormedAddCommGroup inputL2NormedSpace
attribute [local instance] outputL2NormedAddCommGroup outputL2NormedSpace
attribute [local instance] frameOperatorNormedAddCommGroup frameOperatorNormedSpace
attribute [local instance] hessianOperatorNormedAddCommGroup hessianOperatorNormedSpace
attribute [local instance] framePathNormedAddCommGroup framePathNormedSpace
attribute [local instance] hessianPathNormedAddCommGroup hessianPathNormedSpace

omit [CompleteSpace U] [CompleteSpace E] in
/-- Derivative bounds for the translated frame operator paths. -/
theorem frameOrbit_bound (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent ↦ (D.shifted b.1).frame P) a‖ ≤ C :=
  mixedOperatorPath_bound P D.Q hQ n C hb a

omit [CompleteSpace U] [CompleteSpace E] in
/-- Derivative bounds for the translated first frame derivative paths. -/
theorem frameDerivativeOrbit_bound (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁)) (n : ℕ)
    (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q₁) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent ↦ (D.shifted b.1).frameDerivative P) a‖ ≤ C :=
  mixedOperatorPath_bound P D.Q₁ hQ₁ n C hb a

omit [CompleteSpace U] [CompleteSpace E] in
/-- Derivative bounds for the translated Hessian operator paths. -/
theorem hessianOrbit_bound (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.H) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent ↦ (D.shifted b.1).hessian P) a‖ ≤ C :=
  mixedOperatorPath_bound P D.H hH n C hb a

end Euler.CylinderDirichlet.Coefficients
