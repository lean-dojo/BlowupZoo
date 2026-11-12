/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Potential.Path
import Euler.Analysis.Cylinder.Lp.FullTime

/-!
# Time derivative of the vector potential

If `p` has time derivative `f` and the coefficient `B` has time derivative `B₁`, the potential has
time derivative `B₁ · ∂θ⁻¹ p + B · ∂θ⁻¹ f`, by the product rule. The derivative has a smooth orbit.

## Main definitions

* `potentialDerivative`: the time derivative `B₁ · ∂θ⁻¹ p + B · ∂θ⁻¹ f` of the potential

## Main results

* `potentialDerivative_orbit`: the potential derivative has a smooth orbit
* `potentialPath_hasDerivWithinAt`: the potential has `potentialDerivative` as its time derivative

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPotential

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderRectangular Euler.CylinderAnglePrimitive Euler.MeanCoefficients
  Euler.VolterraConvolution
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (T : ℝ) (hT : 0 ≤ T)
  (B B₁ : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
  (hB₁ : ContDiff ℝ ∞ (translateCoefficientPath B₁))
  (p f : C(Icc (0 : ℝ) T, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a f))

/-- The time derivative `B₁ · ∂θ⁻¹ p + B · ∂θ⁻¹ f` of the potential. -/
@[expose] def potentialDerivative : C(Icc (0 : ℝ) T,LiftL2 P) :=
  potentialPath P B₁ p + potentialPath P B f

include hB hB₁ hp hf in
/-- The potential derivative has a smooth orbit. -/
theorem potentialDerivative_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (potentialDerivative P T B B₁ p f)) := by
  simp only [potentialDerivative, map_add]
  exact (potentialPath_orbit P B₁ hB₁ p hp).add (potentialPath_orbit P B hB f hf)

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable
  (hBt : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
    HasDerivWithinAt (fun s ↦ extendPath (Y := ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) T hT B s x)
      (extendPath (Y := ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) T hT B₁ t x) (Icc (0 : ℝ) T) t)
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hBt hd

/-- The potential has `potentialDerivative` as its time derivative. -/
theorem potentialPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (potentialPath P B p))
      (potentialDerivative P T B B₁ p f t) (Icc (0 : ℝ) T) t :=
  fullProduct_hasDerivWithinAt P T hT B B₁ hBt (pathPrimitive P p) (pathPrimitive P f)
    (pathPrimitive_time_derivative P T hT p f hd) t

end Euler.CylinderPotential
