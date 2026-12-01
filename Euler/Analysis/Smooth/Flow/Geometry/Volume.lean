/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.Flow.Deformation.Volume
public import Euler.Analysis.Smooth.Flow.Derivatives.Jacobian
public import Euler.Analysis.Linear.EvolutionDeterminant

/-!
# Volume preservation for trace-free velocities

The flow of a trace-free smooth bounded velocity preserves its Jacobian determinant and Haar volume,
in every finite dimension.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SmoothBanachFlow

open Set MeasureTheory Euler.LinearDuhamel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)
  (hdiv : ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (A.field t : E → E) x).toLinearMap = 0)

include hdiv in
/-- For a trace-free velocity the Jacobian has determinant one. -/
private theorem jacobianEvolution_det_one (t : Icc (0 : ℝ) T) (x : E) :
    ((jacobianEvolution T hT A x).forward t).det = 1 := by
  apply constructedEvolution_det_one
  intro s
  change LinearMap.trace ℝ E (A.derivativeField s (pathFamily T hT A x s)).toLinearMap = 0
  rw [A.derivativeField_eq]
  exact hdiv s _

include hdiv in
/-- The label derivative of the flow has determinant one. -/
theorem forward_det_one (t : Icc (0 : ℝ) T) (x : E) :
    (fderiv ℝ (fun y ↦ (flowData T hT A).forward t y) x).det = 1 := by
  rw [forward_fderiv]
  exact jacobianEvolution_det_one T hT A hdiv t x

variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

include hdiv in
/-- The forward flow preserves Haar measure. -/
theorem forward_measurePreserving (t : Icc (0 : ℝ) T) :
    MeasurePreserving ((flowData T hT A).forward t) μ μ := by
  apply Euler.DeformationVolume.measurePreserving_of_det_one μ
    ((flowData T hT A).forward t) (fun x ↦ (jacobianEvolution T hT A x).forward t)
    (forward_hasFDerivAt_label T hT A t)
  · exact ((flowData T hT A).flowHomeomorph 0 t).bijective
  · exact jacobianEvolution_det_one T hT A hdiv t

end Euler.SmoothBanachFlow
