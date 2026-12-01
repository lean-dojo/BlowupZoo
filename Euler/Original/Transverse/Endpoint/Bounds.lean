/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Endpoint.Calculus.Parameter
public import Euler.Analysis.Time.Lp.Coefficient.Gevrey
public import Euler.Transverse.Endpoint.Energy
public import Euler.Original.Transverse.Fixed.SpaceInverse

/-!
# Coefficient bounds for the nonzero-terminal transverse construction

When `t0 > 0` the terminal displacement `ξ(t0) = ξ_T` is handled by the affine split
`ξ = ξ_0 + t ξ_T / t0` stated after Lemma 3.2. The operators of that construction are bounded by the
coefficients alone: the initial-zero primitive, the constant-field operator, the affine trial, the
fixed-coordinate frame derivative and the energy operator. Each bound comes with a difference
version used for neighboring labels.

## Main definitions

* `affineCost`: the constant `(1 + T) |T⁻¹|` in the bound on the affine trial.

## Main results

* `fixedFrameDerivative_norm_le`, `fixedFrameDerivative_sub_norm_le`
* `energyOperator_norm_le`, `energyOperator_sub_norm_le`
* `affineTrial_norm_le`, `affineTrial_sub_norm_le`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.2.
-/

public section

noncomputable section


namespace Euler.TransverseEndpointBounds

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.InitialTimePrimitive Euler.VolterraConvolution
  Euler.TimeH1OperatorProduct Euler.TimeH1FrameTransport Euler.TimeLpCoefficientMap
  Euler.TimeLpCoefficientGevrey Euler.TransverseVariationalInverse Euler.TransverseFixedSpaceInverse
  Euler.TransverseEndpointEnergy Euler.TransverseEndpointParameter

variable {U E V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T)

omit [CompleteSpace E] in
/-- The initial-zero time primitive has operator norm at most `T`. -/
theorem initialPrimitive_norm_le_time : ‖initialPrimitiveTimeLp (E := E) T hT‖ ≤ T := by
  apply opNorm_le_bound _ hT
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg _))).1
  rw [mul_pow]
  exact (initialPrimitiveTimeLp_norm_sq_le T hT u).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg T]) (sq_nonneg ‖u‖))

omit [CompleteSpace U] in
/-- The constant-field operator has norm at most `1 + T`. -/
private theorem constantFieldOperator_norm_le : ‖constantFieldOperator (E := U) T hT‖ ≤ 1 + T := by
  apply opNorm_le_bound _ (by linarith)
  intro u
  have he : ‖constantFieldOperator T hT u‖ ^ 2 = T * ‖u‖ ^ 2 := by
    change ‖pathLp T hT (ContinuousMap.const _ u)‖ ^ 2 = _
    rw [pathLp_norm_sq]
    simp only [extendPath, ContinuousMap.const_apply, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).1
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg T, hT]) (sq_nonneg ‖u‖)

omit [CompleteSpace U] [CompleteSpace E] in
/-- The difference of two time multipliers is bounded by the difference of the coefficient
paths. -/
theorem multiplier_sub_norm_le (A B : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖timeMultiplier T hT A - timeMultiplier T hT B‖ ≤ ‖A - B‖ := by
  change ‖coefficientMap T hT A - coefficientMap T hT B‖ ≤ _
  rw [← map_sub]
  exact timeMultiplier_norm T hT (A-B)

omit [CompleteSpace U] [CompleteSpace E] in
/-- The product-rule operator `A₁ J + A` has norm at most `T ‖A₁‖ + ‖A‖`. -/
theorem product_norm_le (J : TimeLp T U →L[ℝ] TimeLp T U) (hJ : ‖J‖ ≤ T)
    (A A₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖(timeMultiplier T hT A₁).comp J + timeMultiplier T hT A‖ ≤ T * ‖A₁‖ + ‖A‖ := by
  apply ((norm_add_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans
    (mul_le_mul (timeMultiplier_norm T hT A₁) hJ (by positivity) (by positivity)))
      (timeMultiplier_norm T hT A))).trans_eq
  ring

omit [CompleteSpace U] [CompleteSpace E] in
/-- Difference version of `product_norm_le`. -/
theorem product_sub_norm_le (J : TimeLp T U →L[ℝ] TimeLp T U) (hJ : ‖J‖ ≤ T)
    (A A₁ B B₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖((timeMultiplier T hT A₁).comp J + timeMultiplier T hT A) -
      ((timeMultiplier T hT B₁).comp J + timeMultiplier T hT B)‖ ≤
        T * ‖A₁ - B₁‖ + ‖A - B‖ := by
  have he : ((timeMultiplier T hT A₁).comp J + timeMultiplier T hT A) -
      ((timeMultiplier T hT B₁).comp J + timeMultiplier T hT B) =
      ((timeMultiplier T hT A₁ - timeMultiplier T hT B₁).comp J) +
        (timeMultiplier T hT A - timeMultiplier T hT B) := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [comp_apply, add_apply, sub_apply]
    abel
  rw [he]
  apply ((norm_add_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans
    (mul_le_mul (multiplier_sub_norm_le T hT A₁ B₁) hJ (by positivity) (by positivity)))
      (multiplier_sub_norm_le T hT A B))).trans_eq
  ring

omit [CompleteSpace U] [CompleteSpace E] in
/-- The fixed frame derivative has norm at most `T ‖A₁‖ + ‖A‖`. -/
theorem fixedFrameDerivative_norm_le (A A₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖fixedFrameDerivative T hT A A₁‖ ≤ T * ‖A₁‖ + ‖A‖ := by
  apply (opNorm_comp_le _ _).trans
  have h := mul_le_mul
    (product_norm_le T hT (primitiveTimeLp T hT) (primitive_norm_le_time T hT) A A₁)
    (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le
    (by positivity) (by positivity)
  simpa only [mul_one, productDerivative] using h

omit [CompleteSpace U] [CompleteSpace E] in
/-- Difference version of `fixedFrameDerivative_norm_le`. -/
theorem fixedFrameDerivative_sub_norm_le (A A₁ B B₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖fixedFrameDerivative T hT A A₁ - fixedFrameDerivative T hT B B₁‖ ≤
      T * ‖A₁ - B₁‖ + ‖A - B‖ := by
  change ‖(productDerivative T hT A A₁).comp _ - (productDerivative T hT B B₁).comp _‖ ≤ _
  rw [← sub_comp]
  apply (opNorm_comp_le _ _).trans
  have h := mul_le_mul
    (product_sub_norm_le T hT (primitiveTimeLp T hT) (primitive_norm_le_time T hT) A A₁ B B₁)
    (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le
    (by positivity) (by positivity)
  simpa only [mul_one, productDerivative] using h

/-- The potential operator `J* H J` has norm at most `T² ‖H‖`. -/
private theorem potential_norm_le (J : TimeLp T E →L[ℝ] TimeLp T E) (hJ : ‖J‖ ≤ T)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖J.adjoint.comp ((timeMultiplier T hT H).comp J)‖ ≤ T ^ 2 * ‖H‖ := by
  have hi := (opNorm_comp_le (timeMultiplier T hT H) J).trans
    (mul_le_mul (timeMultiplier_norm T hT H) hJ (by positivity) (by positivity))
  apply ((opNorm_comp_le _ _).trans (mul_le_mul
    (by simpa only [LinearIsometryEquiv.norm_map] using hJ) hi (norm_nonneg _) hT)).trans_eq
  ring

/-- The Dirichlet operator has norm at most `1 + T² ‖H‖`. -/
theorem dirichlet_norm_le (J : TimeLp T E →L[ℝ] TimeLp T E) (hJ : ‖J‖ ≤ T)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖dirichletOperator J (timeMultiplier T hT H)‖ ≤ 1 + T ^ 2 * ‖H‖ :=
  (norm_sub_le _ _).trans (add_le_add norm_id_le (potential_norm_le T hT J hJ H))

/-- Two Dirichlet operators differ by at most `T² ‖H - H'‖`. -/
theorem dirichlet_sub_norm_le (J : TimeLp T E →L[ℝ] TimeLp T E) (hJ : ‖J‖ ≤ T)
    (H H' : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖dirichletOperator J (timeMultiplier T hT H) -
      dirichletOperator J (timeMultiplier T hT H')‖ ≤ T ^ 2 * ‖H - H'‖ := by
  have he : dirichletOperator J (timeMultiplier T hT H) -
      dirichletOperator J (timeMultiplier T hT H') =
      -(J.adjoint.comp ((timeMultiplier T hT (H - H')).comp J)) := by
    change (ContinuousLinearMap.id ℝ _ - J.adjoint.comp ((coefficientMap T hT H).comp J)) -
      (ContinuousLinearMap.id ℝ _ - J.adjoint.comp ((coefficientMap T hT H').comp J)) = _
    change _ = -(J.adjoint.comp ((coefficientMap T hT (H - H')).comp J))
    rw [map_sub, sub_comp, comp_sub]
    abel
  rw [he, norm_neg]
  exact potential_norm_le T hT J hJ (H - H')

/-- The endpoint energy operator has norm at most `1 + T² ‖H‖`. -/
theorem energyOperator_norm_le (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖energyOperator T hT H‖ ≤ 1 + T ^ 2 * ‖H‖ :=
  dirichlet_norm_le T hT _ (initialPrimitive_norm_le_time T hT) H

/-- Two endpoint energy operators differ by at most `T² ‖H - H'‖`. -/
theorem energyOperator_sub_norm_le (H H' : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖energyOperator T hT H - energyOperator T hT H'‖ ≤ T ^ 2 * ‖H - H'‖ :=
  dirichlet_sub_norm_le T hT _ (initialPrimitive_norm_le_time T hT) H H'

/-- The constant `(1 + T) |T⁻¹|` in the bound on the affine coordinate trial. -/
@[expose] def affineCost (T : ℝ) : ℝ := (1 + T) * |T⁻¹|

omit [CompleteSpace U] [CompleteSpace E] in
/-- Norm bound for the affine trial in terms of the frame and its derivative. -/
theorem affineTrial_norm_le (A A₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖affineTrial T hT A A₁‖ ≤ affineCost T * (T * ‖A₁‖ + ‖A‖) := by
  have hconst : ‖(constantFieldOperator T hT).comp (T⁻¹ • ContinuousLinearMap.id ℝ U)‖ ≤
      affineCost T := by
    have hscale : ‖T⁻¹ • ContinuousLinearMap.id ℝ U‖ ≤ |T⁻¹| := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (norm_id_le (𝕜 := ℝ) (E := U)) (abs_nonneg T⁻¹)
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul (constantFieldOperator_norm_le T hT) hscale (norm_nonneg _) (by linarith))
  apply ((opNorm_comp_le _ _).trans (mul_le_mul
    (product_norm_le T hT _ (initialPrimitive_norm_le_time T hT) A A₁)
    hconst (norm_nonneg _) (by positivity))).trans_eq
  ring

omit [CompleteSpace U] [CompleteSpace E] in
/-- Difference version of `affineTrial_norm_le`. -/
theorem affineTrial_sub_norm_le (A A₁ B B₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖affineTrial T hT A A₁ - affineTrial T hT B B₁‖ ≤
      affineCost T * (T * ‖A₁ - B₁‖ + ‖A - B‖) := by
  have hconst : ‖(constantFieldOperator T hT).comp (T⁻¹ • ContinuousLinearMap.id ℝ U)‖ ≤
      affineCost T := by
    have hscale : ‖T⁻¹ • ContinuousLinearMap.id ℝ U‖ ≤ |T⁻¹| := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (norm_id_le (𝕜 := ℝ) (E := U)) (abs_nonneg T⁻¹)
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul (constantFieldOperator_norm_le T hT) hscale (norm_nonneg _) (by linarith))
  unfold affineTrial
  rw [← sub_comp]
  apply ((opNorm_comp_le _ _).trans (mul_le_mul
    (product_sub_norm_le T hT _ (initialPrimitive_norm_le_time T hT) A A₁ B B₁)
    hconst (norm_nonneg _) (by positivity))).trans_eq
  ring

end Euler.TransverseEndpointBounds
