/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Analysis.Time.H1.OperatorProduct

/-!
# Dependence of the Bochner multiplier on its coefficient

The coefficient-to-operator map is a bounded linear map. Thus parameter
derivatives of time-dependent coefficients give operator-norm derivatives.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.TimeLpCoefficientMap

open Set MeasureTheory ContinuousLinearMap Euler.TimeLp Euler.TimeH1OperatorProduct

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (T : ℝ) (hT : 0 ≤ T)

/-- The multiplier is additive in the coefficient. -/
theorem timeMultiplier_add (A B : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    timeMultiplier T hT (A + B) = timeMultiplier T hT A + timeMultiplier T hT B := by rfl

/-- The multiplier is homogeneous in the coefficient. -/
theorem timeMultiplier_smul (r : ℝ) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    timeMultiplier T hT (r • A) = r • timeMultiplier T hT A := by rfl

/-- The operator norm is bounded by the uniform coefficient norm. -/
theorem timeMultiplier_norm (A : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    ‖timeMultiplier T hT A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (timeApply_bound T hT A)

/-- The bounded linear coefficient-to-Bochner-multiplier map. -/
@[expose]
def coefficientLinear : C(Icc (0 : ℝ) T, E →L[ℝ] F) →ₗ[ℝ] (TimeLp T E →L[ℝ] TimeLp T F) where
  toFun := timeMultiplier T hT
  map_add' := timeMultiplier_add T hT
  map_smul' := timeMultiplier_smul T hT

/-- The coefficient map is bounded for the uniform and operator norms. -/
@[expose] def coefficientMap : C(Icc (0 : ℝ) T, E →L[ℝ] F) →L[ℝ] (TimeLp T E →L[ℝ] TimeLp T F) where
  toLinearMap := coefficientLinear T hT
  cont := AddMonoidHomClass.continuous_of_bound (coefficientLinear T hT) 1 (fun A ↦ by
    change ‖timeMultiplier T hT A‖ ≤ (1 : ℝ) * ‖A‖
    simpa only [one_mul] using timeMultiplier_norm (E := E) (F := F) T hT A)

/-- Every order of coefficient regularity passes to operator norm regularity. -/
theorem contDiff_timeMultiplier {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → C(Icc (0 : ℝ) T, E →L[ℝ] F)) {n : ℕ∞ω} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x ↦ timeMultiplier T hT (A x)) := by
  change ContDiff ℝ n ((coefficientMap T hT) ∘ A)
  exact ContDiff.comp
    (g := coefficientMap (E := E) (F := F) T hT) (f := A)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(Icc (0 : ℝ) T, E →L[ℝ] F)) (F := TimeLp T E →L[ℝ] TimeLp T F)
      (coefficientMap (E := E) (F := F) T hT)) hA

/-- Arbitrary-order parameter regularity of the H¹ frame transport. -/
theorem contDiff_productDerivative {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A B : P → C(Icc (0 : ℝ) T, E →L[ℝ] F)) {n : ℕ∞ω}
    (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x ↦ productDerivative T hT (A x) (B x)) := by
  exact ((contDiff_timeMultiplier T hT B hB).clm_comp contDiff_const).add
    (contDiff_timeMultiplier T hT A hA)

end Euler.TimeLpCoefficientMap
