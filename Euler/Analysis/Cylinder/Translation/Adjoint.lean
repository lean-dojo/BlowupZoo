/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Translation.Basic
public import Euler.Analysis.Time.Lp.BoundedMap

/-! # Adjoints of cylinder translations

The adjoint of a mixed cylinder translation is the opposite translation. Composition with a bounded
linear map commutes with the embedding of continuous paths into time L².

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderTranslation

open ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The adjoint of translation by `a` is translation by `-a`. -/
theorem translate_adjoint (a : LiftTangent) :
    ((translate (V := V) P a).toContinuousLinearMap).adjoint =
      (translate P (-a)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left]
  change ⟪u,translate P a v⟫_ℝ = ⟪translate P (-a) u,v⟫_ℝ
  simpa only [translate_add,add_neg_cancel,translate_zero] using
    (translate (V := V) P a).inner_map_map (translate P (-a) u) v

end Euler.LpCylinderTranslation

namespace Euler.TimeLpBoundedMap

open Set MeasureTheory ContinuousLinearMap Euler.TimeLp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The continuous-time embedding commutes with bounded spatial maps. -/
theorem pathLp_timeLift (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F)
    (f : C(Icc (0 : ℝ) T, E)) :
    pathLp T hT ((A.compLeftContinuous ℝ (Icc (0 : ℝ) T)) f) =
      timeLift T A (pathLp T hT f) := by rfl

end Euler.TimeLpBoundedMap
