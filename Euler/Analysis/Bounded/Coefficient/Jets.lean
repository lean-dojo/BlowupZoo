/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Bounded.Coefficient.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Derivatives of translated multiplication operators

For a bounded smooth matrix field `A`, the multiplication operator by the translate `A(· + a)` is a
smooth function of the translation `a`. The mean inverse of §3.3 uses this for the initial velocity
gradient `M(0)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanCoefficients

open MeasureTheory InnerProductSpace
open scoped ContDiff BoundedContinuousFunction

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance
private local instance : NormedAddCommGroup (EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) :=
    inferInstance
private local instance : NormedSpace ℝ (EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) :=
    inferInstance

/-- The multiplication operator by `A(· + a)` is smooth in the translation `a`. -/
theorem multiplierTranslation_contDiff (A : BoundedSmoothField (ℝ^3 →L[ℝ] ℝ^3)) :
    ContDiff ℝ ∞ (fun a ↦ multiplier (translated A.field a)) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Field)
    (F := EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) multiplierMap).comp
        A.translation_contDiff

end Euler.MeanCoefficients
