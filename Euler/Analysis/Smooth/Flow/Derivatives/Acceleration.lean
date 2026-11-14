/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import Euler.Analysis.Smooth.Flow.Derivatives.Jets
public import Euler.Analysis.Smooth.TimeField.Paths.Joint
import Euler.Analysis.Calculus.SeparatingTimeDerivative

/-!
# Acceleration of the constructed flow

The acceleration of the constructed nonlinear flow is the material derivative of its velocity,
including the one-sided endpoint identities. The time derivatives of the coefficient enter as
hypotheses.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff Topology

namespace Euler.SmoothBanachFlow

open Set Filter Euler.VolterraConvolution Euler.ContinuousTimeIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)

/-- The material acceleration `∂ₜA(t, Φ) + DA(t, Φ) A(t, Φ)` along the trajectory of `x`. -/
@[expose] def accelerationFamily (x : E) : C(Icc (0 : ℝ) T, E) :=
  A₁.superposition (pathFamily T hT A x) +
    multiplier (A.derivative.superposition (pathFamily T hT A x)) (velocityFamily T hT A x)

/-- The acceleration family unfolds to `A₁(t, Φ) + DA(t, Φ) A(t, Φ)`. -/
theorem accelerationFamily_apply (x : E) (t : Icc (0 : ℝ) T) :
    accelerationFamily T hT A A₁ x t =
      A₁.field t ((flowData T hT A).forward t x) +
        fderiv ℝ (A.field t : E → E) ((flowData T hT A).forward t x)
          (A.field t ((flowData T hT A).forward t x)) := by
  change A₁.field t ((flowData T hT A).forward t x) +
    A.derivativeField t ((flowData T hT A).forward t x)
      (A.field t ((flowData T hT A).forward t x)) = _
  rw [A.derivativeField_eq]

/-- The trajectory has time derivative the velocity along it. -/
private theorem pathFamily_time_derivative (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (pathFamily T hT A x))
      (velocityFamily T hT A x t) (Icc (0 : ℝ) T) t := by
  apply (pathFamily_hasDerivWithinAt T hT A x t).congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, projIcc_of_mem hT hs, pathFamily_apply]

/-- At interior times the velocity along a trajectory has derivative the material acceleration. -/
private theorem velocityFamily_time_derivative_interior
    (htime : SmoothTimeField.TimeDerivative T hT A A₁)
    (x : E) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT (velocityFamily T hT A x))
      (accelerationFamily T hT A A₁ x ⟨t, ht.1.le, ht.2.le⟩) t := by
  have hf := (pathFamily_time_derivative T hT A x ⟨t, ht.1.le, ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have hd := SmoothTimeField.realField_hasFDerivAt T hT A A₁ htime t ht
    (extendPath T hT (pathFamily T hT A x) t)
  have h := hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hf)
  convert h using 1
  · rfl
  · simp only [SmoothTimeField.jointDerivative, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    simp only [SmoothTimeField.realField, extendPath,
      projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩]
    rfl

/-- On the closed interval the velocity along a trajectory has one-sided derivative the material
acceleration. -/
theorem velocityFamily_time_derivative
    (htime : SmoothTimeField.TimeDerivative T hT A A₁)
    (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (velocityFamily T hT A x))
      (accelerationFamily T hT A A₁ x t) (Icc (0 : ℝ) T) t := by
  apply Euler.SeparatingTimeDerivative.hasDerivWithinAt T hT
    (velocityFamily T hT A x) (accelerationFamily T hT A A₁ x)
    (fun _ : Unit ↦ ContinuousLinearMap.id ℝ E)
  · intro u v h
    exact congrFun h ()
  · intro _ s hs
    exact velocityFamily_time_derivative_interior T hT A A₁ htime x s hs

end Euler.SmoothBanachFlow
