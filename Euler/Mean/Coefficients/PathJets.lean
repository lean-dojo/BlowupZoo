/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Euler.Analysis.Smooth.Paths.Coefficient.Basic
public import Euler.Mean.Coefficients.Frame

/-!
# Spatial derivatives of operator paths

The spatial regularity argument for the mean inverse differentiates the multiplier path
`t ↦ multiplier (A(t)(· + a))` in the translation parameter `a` to all orders. This map is smooth,
and its iterated derivatives obey the pointwise bounds of the coefficient derivatives, uniformly in
time.

## Main definitions

* `operatorPathMap`: the bounded linear map from coefficient paths to operator paths.

## Main results

* `operatorPathTranslation_contDiff`: the translated operator path is smooth in the translation.
* `norm_iteratedFDeriv_operatorPathTranslation_le`: its derivatives obey the bounds of the
  coefficient derivatives.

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

open EulerMeanSolenoidal MeasureTheory InnerProductSpace Set
open scoped ContDiff BoundedContinuousFunction

section Paths

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ V) := inferInstance

/-- The iterated derivative of spatial translation of a smooth time field is the translated
  iterated derivative. -/
private theorem _root_.SmoothTimeField.iteratedFDeriv_translation_apply
    (A : SmoothTimeField K ℝ^3 V) (n : ℕ) (a : ℝ^3) (t : K) (x : ℝ^3) (v : Fin n → ℝ^3) :
    (iteratedFDeriv ℝ n (translateCoefficientPath A.field) a v) t x =
      iteratedFDeriv ℝ n (A.field t : ℝ^3 → V) (x+a) v := by
  let ev : C(K, ℝ^3 →ᵇ V) →L[ℝ] V :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (ContinuousMap.evalCLM ℝ t)
  have he := ContinuousLinearMap.iteratedFDeriv_comp_left (𝕜 := ℝ)
    (E := ℝ^3) (F := C(K, ℝ^3 →ᵇ V)) (G := V) ev
    (A.translation_contDiff.contDiffAt (x := a)) (i := n) (by simp)
  have hv := congrArg (fun L : ℝ^3 [×n]→L[ℝ] V ↦ L v) he
  change iteratedFDeriv ℝ n (fun b ↦ A.field t (x+b)) a v =
    (iteratedFDeriv ℝ n (translateCoefficientPath A.field) a v) t x at hv
  rw [iteratedFDeriv_comp_add_left] at hv
  exact hv.symm

/-- A pointwise coefficient-derivative bound is a bound in the uniform path norm. -/
theorem _root_.SmoothTimeField.norm_iteratedFDeriv_translation_le (A : SmoothTimeField K ℝ^3 V)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : ℝ^3 → V) x‖ ≤ C) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath A.field) a‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg hC (by positivity))).2
  intro t
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (by positivity))).2
  intro x
  rw [A.iteratedFDeriv_translation_apply]
  exact ((iteratedFDeriv ℝ n (A.field t : ℝ^3 → V) (x+a)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hbound t (x+a)) (by positivity))

end Paths

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance

/-- The map from coefficient paths to operator paths, as a bounded linear map. -/
def operatorPathMap (T : ℝ) : C(Icc (0 : ℝ) T, Field) →L[ℝ]
    C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) :=
  multiplierMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)

/-- Evaluation of the bundled operator path map. -/
@[simp] theorem operatorPathMap_apply (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) :
    operatorPathMap T A = operatorPath T A := by rfl

/-- The operator path map has norm at most one. -/
private theorem operatorPathMap_norm_le_one (T : ℝ) : ‖operatorPathMap T‖ ≤ 1 := by
  apply (operatorPathMap T).opNorm_le_bound zero_le_one
  intro A
  simpa only [one_mul, operatorPathMap_apply] using operatorPath_norm_le T A

/-- The translated operator path is smooth in the translation parameter. -/
theorem operatorPathTranslation_contDiff (T : ℝ)
    (A : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)) :
    ContDiff ℝ ∞ (fun a ↦ operatorPath T (translatedPath T A.field a)) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T, Field)) (F := C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (operatorPathMap T)).comp A.translation_contDiff

/-- A uniform bound `C` on the `n`-th spatial derivative of the coefficient field bounds the `n`-th
derivative of the translated operator path `a ↦ operatorPath T (A(· + a))`. -/
theorem norm_iteratedFDeriv_operatorPathTranslation_le (T : ℝ)
    (A : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C)
    (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun b ↦ operatorPath T (translatedPath T A.field b)) a‖ ≤ C := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := ℝ^3)
    (F := C(Icc (0 : ℝ) T, Field)) (G := C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (operatorPathMap T) (A.translation_contDiff.contDiffAt (x := a)) (n := n) (by simp)
  exact h.trans ((mul_le_mul_of_nonneg_right (operatorPathMap_norm_le_one T) (norm_nonneg _)).trans
    (by simpa only [one_mul] using A.norm_iteratedFDeriv_translation_le n C hC hbound a))

end Euler.MeanCoefficients
