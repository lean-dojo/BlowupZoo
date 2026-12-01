/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Endpoint.Fields.Data
public import Euler.Transverse.Frame.Source.CoefficientPath

/-!
# The history coefficients at a spatial label

Evaluating the cylinder coefficients at a label `x ∈ ℝ³` gives finite-dimensional frame, derivative
and Hessian paths with the same lower, Jacobi and Hessian bounds. The stationary history at that
label, applied to an ordinary terminal coordinate, is `labelCoordinate`.

## Main definitions

* `labelFrame`: the frame at the label `x`
* `labelFrameDerivative`: the first frame derivative at the label `x`
* `labelFrameSecond`: the second frame derivative at the label `x`
* `labelHessian`: the Hessian at the label `x`
* `labelCoordinate`: the already constructed finite-dimensional stationary history, at this label,
  applied to an ordinary terminal coordinate
* `labelVelocity`: the physical velocity `Q ξ_t` of the stationary history at the label

## Main results

* `labelFrame_lower`: lower frame bound at the label
* `labelFrame_derivative`: the label frame has the label frame derivative within `[0, T]`
* `labelFrame_second_derivative`: the label frame derivative has the second derivative within
  `[0, T]`
* `labelFrame_equation`: the Jacobi equation at the label
* `labelHessian_upper`: Hessian upper bound at the label

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set ContinuousLinearMap InnerProductSpace Euler.VolterraConvolution
  Euler.TransverseSourceCoefficientPath Euler.TransverseEndpointCoordinates
open scoped BoundedContinuousFunction

variable {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

/-- The frame at the label `x`. -/
@[expose] def labelFrame (x : ℝ^3) : C(Icc (0 : ℝ) T,U →L[ℝ] E) := pathEvaluation x D.Q
/-- The first frame derivative at the label `x`. -/
@[expose] def labelFrameDerivative (x : ℝ^3) : C(Icc (0 : ℝ) T,U →L[ℝ] E) := pathEvaluation x D.Q₁
/-- The second frame derivative at the label `x`. -/
def labelFrameSecond (x : ℝ^3) : C(Icc (0 : ℝ) T,U →L[ℝ] E) := pathEvaluation x D.Q₂
/-- The Hessian at the label `x`. -/
@[expose] def labelHessian (x : ℝ^3) : C(Icc (0 : ℝ) T,E →L[ℝ] E) := pathEvaluation x D.H

omit [CompleteSpace U] [CompleteSpace E] in
/-- Lower frame bound at the label. -/
theorem labelFrame_lower (x : ℝ^3) (t : Icc (0 : ℝ) T) (v : U) :
    D.lower*‖v‖^2 ≤ ‖D.labelFrame x t v‖^2 := D.lower_bound t x v

omit [CompleteSpace U] [CompleteSpace E] in
/-- The label frame has the label frame derivative within `[0, T]`. -/
theorem labelFrame_derivative (x : ℝ^3) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.labelFrame x))
      (D.labelFrameDerivative x t) (Icc (0 : ℝ) T) t := by
  change HasDerivWithinAt (fun s ↦ D.Q (projIcc 0 T D.time_pos.le s) x)
    (D.Q₁ t x) (Icc (0 : ℝ) T) t
  simpa only [extendPath,projIcc_of_mem D.time_pos.le t.property] using D.derivative t t.property x

omit [CompleteSpace U] [CompleteSpace E] in
/-- The label frame derivative has the second derivative within `[0, T]`. -/
theorem labelFrame_second_derivative (x : ℝ^3) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.labelFrameDerivative x))
      (D.labelFrameSecond x t) (Icc (0 : ℝ) T) t := by
  change HasDerivWithinAt (fun s ↦ D.Q₁ (projIcc 0 T D.time_pos.le s) x)
    (D.Q₂ t x) (Icc (0 : ℝ) T) t
  simpa only [extendPath,projIcc_of_mem D.time_pos.le t.property] using D.second_derivative t
      t.property x

omit [CompleteSpace U] [CompleteSpace E] in
/-- The Jacobi equation at the label. -/
theorem labelFrame_equation (x : ℝ^3) (t : Icc (0 : ℝ) T) :
    D.labelFrameSecond x t = -((D.labelHessian x t).comp (D.labelFrame x t)) := by
  apply ContinuousLinearMap.ext
  intro v
  exact D.jacobi t x v

omit [CompleteSpace U] [CompleteSpace E] in
/-- Hessian upper bound at the label. -/
theorem labelHessian_upper (x : ℝ^3) (t : Icc (0 : ℝ) T) (v : E) :
    ⟪D.labelHessian x t v,v⟫_ℝ ≤ D.potential*‖v‖^2 := D.potential_bound t x v

/-- The already constructed finite-dimensional stationary history, at this
label, applied to an ordinary terminal coordinate. -/
@[expose] def labelCoordinate (x : ℝ^3) : U →L[ℝ] C(Icc (0 : ℝ) T,U) :=
  continuousCoordinateVelocity T D.time_pos.le (D.labelFrame x) (D.labelFrameDerivative x)
    (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
    D.potential D.potential_nonneg (D.labelHessian_upper x) D.small

/-- The physical velocity `Q ξ_t` of the stationary history at the label. -/
@[expose] def labelVelocity (x : ℝ^3) : U →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  historyVelocity T D.time_pos.le (D.labelFrame x) (D.labelFrameDerivative x)
    (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
    D.potential D.potential_nonneg (D.labelHessian_upper x) D.small

/-- Pointwise formula for the label velocity. -/
theorem labelVelocity_apply (x : ℝ^3) (Y : U) (t : Icc (0 : ℝ) T) :
    D.labelVelocity x Y t = D.Q t x (D.labelCoordinate x Y t) := by rfl

end Euler.CylinderDirichlet.Coefficients
