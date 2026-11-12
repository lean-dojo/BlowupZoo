/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.WholeSpace.Gaussian.Kernel.TimeKernel
public import Euler.LocalTheory.WholeSpace.Gaussian.Kernel.Scale
public import Euler.LocalTheory.WholeSpace.Gaussian.Low
public import Euler.Mean.Sobolev.BoundedField
import Euler.LocalTheory.Sobolev.SmoothWords

/-!
# Heat-time evolution of Gaussian averages

The Gaussian average of a smooth field with bounded derivatives up to order two is
differentiable in `t`, with derivative `secondAverage/4`, the average of the Laplacian over
four. Averaging is linear on `L²` functions. For smooth `L²` fields the derivative bounds
come from the jets: the second average of a directional derivative is at most
`3t^{-3/4}·‖∇³A‖₂`. The average of first and second derivatives at time one is controlled by
`lowCost` and the sup bound. These are the heat-flow inputs to the logarithmic vorticity
bound of §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

section

noncomputable section

namespace Euler.WholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiating the explicit kernel under its ordinary Bochner integral. -/
private theorem average_hasDerivAt_kernel {t : ℝ} (ht : 0 < t)
    (f : ℝ^3 → V) (hf : Continuous f) (C₀ : ℝ)
    (h₀ : ∀ x, ‖f x‖ ≤ C₀) (x : ℝ^3) :
    HasDerivAt (fun s : ℝ ↦ average s f x)
      (∫ y : ℝ^3, timeKernel t y • f (x + y)) t := by
  let F : ℝ → ℝ^3 → V := fun s y ↦ kernel s y • f (x + y)
  let F' : ℝ → ℝ^3 → V := fun s y ↦ timeKernel s y • f (x + y)
  have hF (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    ((kernel_smooth s).continuous.smul
        (hf.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have hFd : AEStronglyMeasurable (F' t) volume :=
    ((timeKernel_continuous t).smul
        (hf.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have hb (y : ℝ^3) (s : ℝ) (hs : s ∈ Ioo (t / 2) (2 * t)) :
      ‖F' s y‖ ≤ timeEnvelope t y * C₀ := by
    change ‖timeKernel s y • f (x + y)‖ ≤ _
    rw [norm_smul]
    apply mul_le_mul (timeKernel_local_bound ht s hs y) (h₀ (x + y)) (norm_nonneg _)
    unfold timeEnvelope
    have hp := normalization_pos (by positivity : 0 < t / 2)
    positivity
  have hd (y : ℝ^3) (s : ℝ) (hs : s ∈ Ioo (t / 2) (2 * t)) :
      HasDerivAt (fun r ↦ F r y) (F' s y) s :=
    (kernel_hasDerivAt (by linarith [hs.1] : 0 < s) y).smul_const (f (x + y))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun y : ℝ^3 ↦ timeEnvelope t y * C₀)
    (Ioo_mem_nhds (by linarith : t / 2 < t) (by linarith : t < 2 * t))
    (Eventually.of_forall hF) (average_integrable_of_bound ht f hf C₀ h₀ x) hFd
    (Eventually.of_forall hb) ((timeEnvelope_integrable ht).mul_const C₀)
    (Eventually.of_forall hd)
  exact h.2

/-- The average of the second coordinate derivatives, `∑ᵢ average t (∂ᵢ²f)`. -/
def secondAverage (t : ℝ) (f : ℝ^3 → V) (x : ℝ^3) : V :=
  ∑ i : Fin 3, average t (∂[i] ∂[i] f) x

/-- The explicit time-kernel integral equals one quarter of the sum of
the second spatial derivatives averaged against the same Gaussian. -/
private theorem timeIntegral_eq_secondAverage {t : ℝ} (ht : 0 < t)
    (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f) (C₀ C₁ C₂ : ℝ)
    (h₀ : ∀ x, ‖f x‖ ≤ C₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂) (x : ℝ^3) :
    (∫ y : ℝ^3, timeKernel t y • f (x + y)) = (1 / 4:ℝ) • secondAverage t f x := by
  have hi (i : Fin 3) : Integrable (fun y : ℝ^3 ↦
      secondKernel t (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) y • f (x + y)) :=
    integrable_kernel_smul _ (secondKernel_integrable ht _ _) _
      (hf.continuous.comp (continuous_const.add continuous_id)) C₀ (fun y ↦ h₀ (x + y))
  simp_rw [timeKernel_second_sum, mul_smul, Finset.sum_smul]
  rw [integral_smul, integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (average_second_identity ht f hf C₀ C₁ C₂ h₀ h₁ h₂ _ _ x).symm

/-- The Gaussian average of a smooth field with bounded derivatives has time derivative
`secondAverage/4`. -/
private theorem average_hasDerivAt {t : ℝ} (ht : 0 < t)
    (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f) (C₀ C₁ C₂ : ℝ)
    (h₀ : ∀ x, ‖f x‖ ≤ C₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂) (x : ℝ^3) :
    HasDerivAt (fun s : ℝ ↦ average s f x) ((1 / 4:ℝ) • secondAverage t f x) t := by
  rw [← timeIntegral_eq_secondAverage ht f hf C₀ C₁ C₂ h₀ h₁ h₂ x]
  exact average_hasDerivAt_kernel ht f hf.continuous C₀ h₀ x

end Euler.WholeSpaceGaussian

end

end

section

/-! The heat estimates specialized to ordinary smooth L² fields. -/

noncomputable section

namespace Euler.WholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set ContinuousLinearMap
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSobolevBoundedField
  EulerOrdinarySobolev Laplacian
open scoped ContDiff ENNReal RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The averaging integrand of an `L²` function is integrable. -/
private theorem average_integrable_of_memLp {t : ℝ} (ht : 0 < t)
    (f : ℝ^3 → V) (hf : MemLp f 2 volume) (x : ℝ^3) :
    Integrable (fun y : ℝ^3 ↦ kernel t y • f (x + y)) := by
  have hs : MemLp (fun y : ℝ^3 ↦ f (x + y)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_left (volume : Measure ℝ^3) x)
  exact memLp_one_iff_integrable.mp ((kernel_memLp ht).smul hs)

/-- Averaging is subtractive on `L²` functions. -/
theorem average_sub {t : ℝ} (ht : 0 < t) (f g : ℝ^3 → V)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : ℝ^3) :
    average t (fun y ↦ f y - g y) x = average t f x - average t g x := by
  simp only [average, smul_sub]
  exact integral_sub (average_integrable_of_memLp ht f hf x) (average_integrable_of_memLp ht g hg x)

/-- Averaging commutes with finite sums of `L²` functions. -/
private theorem average_sum {t : ℝ} (ht : 0 < t) (f : Fin 3 → ℝ^3 → V)
    (hf : ∀ i, MemLp (f i) 2 volume) (x : ℝ^3) :
    average t (fun y ↦ ∑ i : Fin 3, f i y) x = ∑ i : Fin 3, average t (f i) x := by
  simp only [average, Finset.smul_sum]
  exact integral_finsetSum Finset.univ (fun i _ ↦ average_integrable_of_memLp ht (f i) (hf i) x)

/-- `|secondAverage t (∂ⱼA)(x)| ≤ 3t^{-3/4}·‖∇³A‖₂`. -/
theorem secondAverage_directional_bound {t : ℝ} (ht : 0 < t)
    (A : SmoothL2Field V) (j : Fin 3) (x : ℝ^3) :
    ‖secondAverage t (A.directionalField (basisVector j)).field x‖ ≤
      3 * t ^ (-(3:ℝ) / 4) * ‖A.jetLp 3‖ := by
  let w (i : Fin 3) : Fin 3 → Fin 3 := ![i, i, j]
  have he (i : Fin 3) :
      (wordField A (w i)).field = ∂[i] ∂[i] (A.directionalField (basisVector j)).field :=
    rfl
  have h (i : Fin 3) : ‖average t (wordField A (w i)).field x‖ ≤
      t ^ (-(3:ℝ) / 4) * ‖A.jetLp 3‖ :=
    (average_smoothField_norm ht (wordField A (w i)) x).trans
      (mul_le_mul_of_nonneg_left (wordField_toLp_norm_le A (w i)) (Real.rpow_nonneg ht.le _))
  unfold secondAverage
  calc
    _ ≤ ∑ i : Fin 3, ‖average t (wordField A (w i)).field x‖ := by
      simpa only [he] using norm_sum_le Finset.univ
          (fun i : Fin 3 ↦ average t (wordField A (w i)).field x)
    _ ≤ ∑ _i : Fin 3, t ^ (-(3:ℝ) / 4) * ‖A.jetLp 3‖ := Finset.sum_le_sum (fun i _ ↦ h i)
    _ = _ := by simp; ring

section Bounded

variable [FiniteDimensional ℝ V]

/-- A smooth `L²` field is bounded by the sup norm of its bounded representative. -/
theorem field_sup_bound (A : SmoothL2Field V) (x : ℝ^3) :
    ‖A.field x‖ ≤ ‖finiteField A‖ := by
  simpa only [finiteField_apply] using (finiteField A).norm_coe_le_norm x

/-- Time derivative of the average of a smooth `L²` field. -/
private theorem average_field_hasDerivAt {t : ℝ} (ht : 0 < t) (A : SmoothL2Field V) (x : ℝ^3) :
    HasDerivAt (fun s : ℝ ↦ average s A.field x) ((1 / 4:ℝ) • secondAverage t A.field x) t :=
  average_hasDerivAt ht A.field A.smooth ‖finiteField A‖ ‖finiteField A.derivative‖
    ‖finiteField A.derivative.derivative‖ (field_sup_bound A)
    (field_sup_bound A.derivative) (field_sup_bound A.derivative.derivative) x

/-- Time derivative of the scaled average of a smooth `L²` field. -/
theorem scaledAverage_field_hasDerivAt {t : ℝ} (ht : 0 < t) (A : SmoothL2Field V) (x : ℝ^3) :
    HasDerivAt (fun s : ℝ ↦ scaledAverage s A.field x)
      ((1 / 4:ℝ) • secondAverage t A.field x) t := by
  apply (average_field_hasDerivAt ht A x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact scaledAverage_eq hs A.field x

/-- `|average 1 (∂ₐA)(x)| ≤ lowCost·|a|·‖A‖₂`. -/
theorem average_field_first_bound (A : SmoothL2Field V) (a x : ℝ^3) :
    ‖average 1 (fun y ↦ fderiv ℝ A.field y a) x‖ ≤ lowCost * ‖a‖ * ‖A.toLp‖ := by
  simpa only [field_norm] using average_first_L2_bound A.field A.smooth A.memLp
    ‖finiteField A‖ ‖finiteField A.derivative‖ (field_sup_bound A)
        (field_sup_bound A.derivative) a x

/-- Bound on the average of a second derivative by the sup bound of the field. -/
theorem average_field_second_bound {t : ℝ} (ht : 0 < t)
    (A : SmoothL2Field V) (W : ℝ) (hW : ∀ x, ‖A.field x‖ ≤ W) (a b x : ℝ^3) :
    ‖average t (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ A.field y b) z a) x‖ ≤
      (10 * (2:ℝ) ^ ((3:ℝ) / 2)) * t⁻¹ * ‖a‖ * ‖b‖ * W :=
  average_second_bound ht A.field A.smooth W ‖finiteField A.derivative‖
    ‖finiteField A.derivative.derivative‖ hW (field_sup_bound A.derivative)
    (field_sup_bound A.derivative.derivative) a b x

end Bounded

/-- For scalar fields the second average is the average of the Laplacian. -/
theorem secondAverage_eq_laplacian {t : ℝ} (ht : 0 < t)
    (A : SmoothL2Field ℝ) (x : ℝ^3) :
    secondAverage t A.field x = average t (Δ A.field) x := by
  have he : (Δ A.field) = fun y ↦ ∑ i : Fin 3,
      ((A.directionalField (basisVector i)).directionalField (basisVector i)).field y := by
    funext y
    exact (A.smooth.contDiffAt.of_le (by simp)).coordinate_laplacian_eq_laplacian.symm
  rw [he,
      average_sum ht _
      (fun i ↦ ((A.directionalField (basisVector i)).directionalField (basisVector i)).memLp)]
  rfl

end Euler.WholeSpaceGaussian

end

end
