/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Mollification.Mollifier.Uniform
public import Euler.Analysis.Cylinder.Jets.PhysicalTensor.Lp

/-! # Differences of physical derivative tensors

The physical tensor estimate applies to any L² class that represents the derivative, so it bounds
differences of representatives by differences of the word representatives. This gives time
continuity without a domination premise.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPhysicalTensor

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolev
  Euler.GraphPressurePotential Euler.MetricTransport
open scoped ContDiff

variable (P k : ℝ) (m : ℝ^3)

/-- The physical tensor bound for any L² class representing the derivative. -/
private theorem physicalTensor_norm_le_of_ae (f : LiftDomain P → ℝ^3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (n : ℕ)
    (u : (Fin n → Fin 4) → Lp (ℝ^3) 2 (volume : Measure (ℝ^3)))
    (hu : ∀ w, (u w : ℝ^3 → ℝ^3) =ᵐ[volume]
      fun x ↦ iteratedFieldDerivative P w f (cylinderGraph P k m x))
    (v : Lp (ℝ^3 [×n]→L[ℝ] ℝ^3) 2 (volume : Measure (ℝ^3)))
    (hv : (v : ℝ^3 → (ℝ^3 [×n]→L[ℝ] ℝ^3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (physicalField P k m f)) :
    ‖v‖ ≤ frequencyFactor k m^n * ∑ w, ‖u w‖ := by
  have he : v = physicalTensorLp P k m f hf n u hu :=
    Lp.ext (hv.trans (physicalTensorLp_ae P k m f hf n u hu).symm)
  rw [he]
  exact physicalTensorLp_norm_le P k m f hf n u hu

/-- Differences of physical tensors are bounded by `frequencyFactor k m ^ n` times the sum of the
word differences. -/
theorem physicalTensor_difference_norm_le (f g : LiftDomain P → ℝ^3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift P g x)) (n : ℕ)
    (u v : (Fin n → Fin 4) → Lp (ℝ^3) 2 (volume : Measure (ℝ^3)))
    (hu : ∀ w, (u w : ℝ^3 → ℝ^3) =ᵐ[volume]
      fun x ↦ iteratedFieldDerivative P w f (cylinderGraph P k m x))
    (hv : ∀ w, (v w : ℝ^3 → ℝ^3) =ᵐ[volume]
      fun x ↦ iteratedFieldDerivative P w g (cylinderGraph P k m x))
    (F G : Lp (ℝ^3 [×n]→L[ℝ] ℝ^3) 2 (volume : Measure (ℝ^3)))
    (hF : (F : ℝ^3 → (ℝ^3 [×n]→L[ℝ] ℝ^3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (physicalField P k m f))
    (hG : (G : ℝ^3 → (ℝ^3 [×n]→L[ℝ] ℝ^3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (physicalField P k m g)) :
    ‖F-G‖ ≤ frequencyFactor k m^n * ∑ w, ‖u w-v w‖ := by
  refine physicalTensor_norm_le_of_ae P k m (fun x ↦ f x-g x)
    (fun x ↦ (hf x).sub (hg x)) n (fun w ↦ u w-v w) ?_ (F-G) ?_
  · intro w
    filter_upwards [Lp.coeFn_sub (u w) (v w),hu w,hv w] with x hs hx hy
    exact hs.trans ((congrArg₂ (·-·) hx hy).trans
      (congrFun (Euler.MollifierUniform.word_sub P w f g hf hg) (cylinderGraph P k m x)).symm)
  · filter_upwards [Lp.coeFn_sub F G,hF,hG] with x hs hx hy
    have hd := iteratedFDeriv_sub_apply (x := x)
      ((physicalField_contDiff P k m f hf).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt
      ((physicalField_contDiff P k m g hg).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt
    exact hs.trans ((congrArg₂ (·-·) hx hy).trans hd.symm)

end Euler.CylinderPhysicalTensor
