/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.WholeSpace.Gaussian.Kernel.Basic

/-!
# Time derivative of the Gaussian kernel

The Gaussian `kernel t y` is differentiable in `t` with derivative
`timeKernel t y = (t⁻²|y|² - (3/2)t⁻¹)·kernel t y`. This equals a quarter of the trace of the
second kernel, which is the heat equation with generator `Δ/4`. The time kernel is bounded by
`(15/2)t⁻¹·wideKernel t`. For `s` in `(t/2, 2t)` it is dominated by the integrable
envelope `timeEnvelope t`, which justifies differentiation under the integral. These are
the heat-flow facts used in the logarithmic estimate of §6.3.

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

/-- The time derivative `(t⁻²|y|² - (3/2)t⁻¹)·kernel t y` of the Gaussian. -/
def timeKernel (t : ℝ) (y : ℝ^3) : ℝ :=
  (t⁻¹ ^ 2 * ‖y‖ ^ 2 - (3 / 2:ℝ) * t⁻¹) * kernel t y

/-- The kernel has time derivative `timeKernel t y`. -/
theorem kernel_hasDerivAt {t : ℝ} (ht : 0 < t) (y : ℝ^3) :
    HasDerivAt (fun s : ℝ ↦ kernel s y) (timeKernel t y) t := by
  unfold timeKernel kernel normalization
  cas using ht

/-- The time kernel is continuous in space. -/
theorem timeKernel_continuous (t : ℝ) : Continuous (timeKernel t) := by
  unfold timeKernel
  exact ((continuous_const.mul (continuous_norm.pow 2)).sub continuous_const).mul
    (kernel_smooth t).continuous

/-- Heat equation `∂ₜkernel = (1/4)∑ᵢ ∂ᵢ²kernel`. -/
theorem timeKernel_second_sum (t : ℝ) (y : ℝ^3) :
    timeKernel t y = (1 / 4:ℝ) * ∑ i : Fin 3,
      secondKernel t (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) y := by
  simp [timeKernel, secondKernel, EuclideanSpace.inner_single_right,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

/-- `|timeKernel t y| ≤ (15/2)t⁻¹·wideKernel t y`. -/
private theorem timeKernel_bound {t : ℝ} (ht : 0 < t) (y : ℝ^3) :
    ‖timeKernel t y‖ ≤ ((15 / 2:ℝ) * t⁻¹) * wideKernel t y := by
  rw [timeKernel_second_sum, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 1 / 4)).trans
  have h (i : Fin 3) :
      ‖secondKernel t (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) y‖ ≤
        10 * t⁻¹ * wideKernel t y := by
    simpa only [PiLp.norm_single, norm_one, mul_one] using
      secondKernel_bound ht (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) y
  have hb := Finset.sum_le_sum (fun i (_hi : i ∈ (Finset.univ : Finset (Fin 3))) ↦ h i)
  have hc := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1 / 4)
  apply hc.trans_eq
  simp only [Fin.sum_univ_three]
  ring

/-- The envelope `15t⁻¹·normalization(t/2)·exp(-|y|²/(4t))`. -/
@[expose] def timeEnvelope (t : ℝ) (y : ℝ^3) : ℝ :=
  (15 * t⁻¹ * normalization (t / 2)) * Real.exp (-(4 * t)⁻¹ * ‖y‖ ^ 2)

/-- The envelope is integrable. -/
theorem timeEnvelope_integrable {t : ℝ} (ht : 0 < t) : Integrable (timeEnvelope t) :=
  (exp_integrable (inv_pos.mpr (by positivity : 0 < 4 * t))).const_mul _

/-- The normalization decreases in `t`. -/
private theorem normalization_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    normalization t ≤ normalization s := by
  apply Real.rpow_le_rpow_of_nonpos (mul_pos Real.pi_pos hs)
  · exact mul_le_mul_of_nonneg_left hst Real.pi_pos.le
  · norm_num

/-- For `s ∈ (t/2, 2t)` the time kernel at `s` is dominated by the envelope at `t`. -/
theorem timeKernel_local_bound {t : ℝ} (ht : 0 < t) (s : ℝ)
    (hs : s ∈ Ioo (t / 2) (2 * t)) (y : ℝ^3) :
    ‖timeKernel s y‖ ≤ timeEnvelope t y := by
  have hhalf : 0 < t / 2 := by positivity
  have hspos : 0 < s := hhalf.trans hs.1
  have hn : normalization s ≤ normalization (t / 2) := normalization_antitone hhalf hs.1.le
  have hi : s⁻¹ ≤ (t / 2)⁻¹ := inv_anti₀ hhalf hs.1.le
  have hei : (4 * t)⁻¹ ≤ (2 * s)⁻¹ := inv_anti₀ (by positivity) (by linarith [hs.2])
  have he : Real.exp (-(2 * s)⁻¹ * ‖y‖ ^ 2) ≤ Real.exp (-(4 * t)⁻¹ * ‖y‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ‖y‖]
  apply (timeKernel_bound hspos y).trans
  change ((15 / 2:ℝ) * s⁻¹) * (normalization s * Real.exp (-(2 * s)⁻¹ * ‖y‖ ^ 2)) ≤ _
  calc
    _ ≤ ((15 / 2:ℝ) * (t / 2)⁻¹) * (normalization (t / 2) * Real.exp (-(4 * t)⁻¹ * ‖y‖ ^ 2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hi (by norm_num)
      · exact mul_le_mul hn he (Real.exp_pos _).le (normalization_pos hhalf).le
      · exact mul_nonneg (normalization_pos hspos).le (Real.exp_pos _).le
      · positivity
    _ = _ := by unfold timeEnvelope; field_simp

end Euler.WholeSpaceGaussian
