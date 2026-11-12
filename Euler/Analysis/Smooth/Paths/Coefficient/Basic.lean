/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.TimeField.Basic
public import Euler.Mean.Coefficients.Path

/-!
# Translation regularity of coefficient paths

For a smooth time field `A : K → (ℝ^3 →ᵇ V)`, the translated path `a ↦ A(·, · + a)` is smooth into
the space of continuous paths of bounded fields, uniformly over the compact parameter set `K`. The
derivative is the translated path of the spatial derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace SmoothTimeField

open Euler.MeanCoefficients MeasureTheory InnerProductSpace
open scoped ContDiff BoundedContinuousFunction

universe u v

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] V)) := inferInstance

/-- The translated coefficient path is differentiable, with derivative the translated path of
the spatial derivative. -/
private theorem translation_hasFDerivAt (A : SmoothTimeField K ℝ^3 V) (a : ℝ^3) :
    HasFDerivAt (translateCoefficientPath A.field)
      (pathDerivativeMap (translateCoefficientPath A.derivative.field a)) a := by
  apply translateCoefficientPath_hasFDerivAt A.field A.derivative.field A.smooth
    A.derivativeField_eq ‖A.jet 2‖ (norm_nonneg _)
  intro t x
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, ← A.jet_eq]
  exact ((A.jet 2 t).norm_coe_le_norm x).trans ((A.jet 2).norm_coe_le_norm t)

/-- The Fréchet derivative of the translated coefficient path. -/
private theorem translation_fderiv (A : SmoothTimeField K ℝ^3 V) :
    fderiv ℝ (translateCoefficientPath A.field) =
      fun a ↦ pathDerivativeBundling (translateCoefficientPath A.derivative.field a) :=
  funext (fun a ↦ (A.translation_hasFDerivAt a).fderiv)

/-- Induction on the order for the smoothness of the translated coefficient path. -/
private theorem contDiff_translateCoefficientPath_nat (n : ℕ) :
    ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothTimeField K ℝ^3 V),
      ContDiff ℝ n (translateCoefficientPath A.field) := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun a ↦ (A.translation_hasFDerivAt a).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a ↦ (A.translation_hasFDerivAt a).differentiableAt, by simp, ?_⟩
    rw [A.translation_fderiv]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : ℕ∞ω))
      (E := C(K, ℝ^3 →ᵇ (ℝ^3 →L[ℝ] V))) (F := ℝ^3 →L[ℝ] C(K, ℝ^3 →ᵇ V))
      (pathDerivativeBundling (K := K) (V := V))).comp
      (ih (ℝ^3 →L[ℝ] V) A.derivative)

/-- Smoothness in the spatial translation parameter holds in the uniform time-path topology. -/
theorem translation_contDiff (A : SmoothTimeField K ℝ^3 V) :
    ContDiff ℝ ∞ (translateCoefficientPath A.field) :=
  contDiff_infty.mpr (fun n ↦ contDiff_translateCoefficientPath_nat n V A)

end SmoothTimeField
