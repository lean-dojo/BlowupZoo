/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.WholeSpace.Gaussian.Kernel.Basic
import CAS.ExactTactic

/-!
# Gaussian averages as dilations

The Gaussian at time `c²` is the dilation of the Gaussian at time one:
`kernel (c²) (c·y) = c⁻³·kernel 1 y`. The scaled average `∫ kernel 1 y·f(x + √t·y) dy`
agrees with the Gaussian average for `t > 0`, equals `f(x)` at `t = 0`, and is continuous in
`t` for bounded continuous `f`. This continues the heat average to `t = 0`, as needed for the
small-time part of the logarithmic estimate in §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace Euler.WholeSpaceGaussian

open MeasureTheory InnerProductSpace Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-- `normalization (c²) = c⁻³·normalization 1`. -/
private theorem normalization_sq {c : ℝ} (hc : 0 < c) :
    normalization (c ^ 2) = (c ^ 3)⁻¹ * normalization 1 := by
  unfold normalization
  cas using hc

/-- `kernel (c²) (c·y) = c⁻³·kernel 1 y`. -/
private theorem kernel_sq_smul {c : ℝ} (hc : 0 < c) (y : ℝ^3) :
    kernel (c ^ 2) (c • y) = (c ^ 3)⁻¹ * kernel 1 y := by
  unfold kernel
  rw [normalization_sq hc, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  cas using hc

section Averaging

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- This formula continues the heat average to t=0 by dilation. -/
def scaledAverage (t : ℝ) (f : ℝ^3 → V) (x : ℝ^3) : V :=
  ∫ y : ℝ^3, kernel 1 y • f (x + Real.sqrt t • y)

/-- The scaled average agrees with the Gaussian average for `t > 0`. -/
theorem scaledAverage_eq {t : ℝ} (ht : 0 < t) (f : ℝ^3 → V) (x : ℝ^3) :
    scaledAverage t f x = average t f x := by
  have hc : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have he (y : ℝ^3) : kernel t (Real.sqrt t • y) =
      (Real.sqrt t ^ 3)⁻¹ * kernel 1 y := by
    simpa only [Real.sq_sqrt ht.le] using kernel_sq_smul hc y
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ^3)
    (fun y : ℝ^3 ↦ kernel t y • f (x + y)) (Real.sqrt t) (hR := hc.le)
  have hdim : Module.finrank ℝ ℝ^3 = 3 := by simp
  simp only [he, mul_smul, integral_smul, hdim] at h
  change (Real.sqrt t ^ 3)⁻¹ • scaledAverage t f x =
    (Real.sqrt t ^ 3)⁻¹ • average t f x at h
  exact (smul_right_injective V (inv_ne_zero (pow_ne_zero 3 hc.ne'))).eq_iff.mp h

/-- The scaled average at `t = 0` is the function itself. -/
theorem scaledAverage_zero [CompleteSpace V] (f : ℝ^3 → V) (x : ℝ^3) :
    scaledAverage 0 f x = f x := by
  simp only [scaledAverage, Real.sqrt_zero, zero_smul, add_zero, integral_smul_const,
    integral_kernel (by norm_num : (0:ℝ) < 1), one_smul]

/-- The scaled average of a bounded continuous function is continuous in `t`. -/
theorem scaledAverage_continuous (f : ℝ^3 → V) (hf : Continuous f)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) (x : ℝ^3) :
    Continuous (fun t : ℝ ↦ scaledAverage t f x) := by
  apply continuous_of_dominated (bound := fun y : ℝ^3 ↦ kernel 1 y * C)
  · intro t
    exact ((kernel_smooth 1).continuous.smul
      (hf.comp
          (show Continuous
          (fun y : ℝ^3 ↦ x + Real.sqrt t • y) by fun_prop))).aestronglyMeasurable
  · intro t
    exact Eventually.of_forall (fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (kernel_nonneg (by norm_num) y)]
      exact mul_le_mul_of_nonneg_left (hb _) (kernel_nonneg (by norm_num) y))
  · exact (kernel_integrable (by norm_num : (0:ℝ) < 1)).mul_const C
  · exact Eventually.of_forall (fun y ↦
      continuous_const.smul (hf.comp
        (show Continuous (fun t : ℝ ↦ x + Real.sqrt t • y) by fun_prop)))

end Averaging
end Euler.WholeSpaceGaussian
