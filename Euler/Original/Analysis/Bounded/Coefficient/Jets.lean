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
smooth function of the translation `a`. Its `n`-th derivative is the multiplication operator by the
translated `n`-th derivative of `A`, so it inherits the same uniform bound. These translated
coefficients enter the mean inverse of §3.3 through the parent gradient `M` and Hessian `H`.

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

section BoundedFields

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Evaluating a parameter derivative gives the ordinary spatial derivative at the translated point.
-/
theorem BoundedSmoothField.iteratedFDeriv_translation_apply (A : BoundedSmoothField V)
    (n : ℕ) (a x : ℝ^3) (v : Fin n → ℝ^3) :
    (iteratedFDeriv ℝ n (translated A.field) a v) x =
      iteratedFDeriv ℝ n (A.field : ℝ^3 → V) (x + a) v := by
  let ev : (ℝ^3 →ᵇ V) →L[ℝ] V := BoundedContinuousFunction.evalCLM ℝ x
  have he := ContinuousLinearMap.iteratedFDeriv_comp_left (𝕜 := ℝ)
    (E := ℝ^3) (F := ℝ^3 →ᵇ V) (G := V) ev
    (A.translation_contDiff.contDiffAt (x := a)) (i := n) (by simp)
  have hv := congrArg (fun L : ℝ^3 [×n]→L[ℝ] V ↦ L v) he
  change iteratedFDeriv ℝ n (fun b ↦ A.field (x + b)) a v =
    (iteratedFDeriv ℝ n (translated A.field) a v) x at hv
  rw [iteratedFDeriv_comp_add_left] at hv
  exact hv.symm

/-- Passing from pointwise spatial bounds to parameter derivatives in sup norm costs no constant. -/
theorem BoundedSmoothField.norm_iteratedFDeriv_translation_le (A : BoundedSmoothField V)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖iteratedFDeriv ℝ n (A.field : ℝ^3 → V) x‖ ≤ C) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translated A.field) a‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (by positivity))).2
  intro x
  rw [A.iteratedFDeriv_translation_apply]
  exact ((iteratedFDeriv ℝ n (A.field : ℝ^3 → V) (x + a)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hbound (x + a)) (by positivity))

end BoundedFields

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance
private local instance : NormedAddCommGroup (EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) :=
    inferInstance
private local instance : NormedSpace ℝ (EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) :=
    inferInstance

/-- The map sending a bounded matrix field to its multiplication operator has norm at most one. -/
private theorem multiplierMap_norm_le_one : ‖multiplierMap‖ ≤ 1 :=
  multiplierMap.opNorm_le_bound zero_le_one (fun A ↦ by
    simpa only [one_mul, multiplierMap_apply] using multiplier_norm_le A)

/-- The multiplication operator by `A(· + a)` is smooth in the translation `a`. -/
theorem multiplierTranslation_contDiff (A : BoundedSmoothField (ℝ^3 →L[ℝ] ℝ^3)) :
    ContDiff ℝ ∞ (fun a ↦ multiplier (translated A.field a)) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Field)
    (F := EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) multiplierMap).comp
        A.translation_contDiff

/-- A uniform bound on the `n`-th spatial derivative of `A` bounds the `n`-th derivative in `a`
of the translated multiplication operator. -/
theorem norm_iteratedFDeriv_multiplierTranslation_le
    (A : BoundedSmoothField (ℝ^3 →L[ℝ] ℝ^3)) (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖iteratedFDeriv ℝ n (A.field : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C)
    (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun b ↦ multiplier (translated A.field b)) a‖ ≤ C := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := ℝ^3)
    (F := Field) (G := EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2)
    multiplierMap (A.translation_contDiff.contDiffAt (x := a)) (n := n) (by simp)
  exact h.trans ((mul_le_mul_of_nonneg_right multiplierMap_norm_le_one (norm_nonneg _)).trans
    (by simpa only [one_mul] using A.norm_iteratedFDeriv_translation_le n C hC hbound a))

end Euler.MeanCoefficients
