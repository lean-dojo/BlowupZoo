/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Strong.Equation

/-!
# Bounds for the transverse coordinate inverse

The coefficient paths of the coordinate inverse are bounded polynomially by the lower frame
constant `c` and the norms of `Q` and `Q_t`. No exponential dependence on `‖Q‖` appears.

## Main results

* `gramInversePath_norm`, `gramDerivativePath_norm`, `gramInverseDerivativePath_norm`: bounds on
  `K⁻¹`, `K_t` and `(K⁻¹)_t`.
* `frameLeftInversePath_norm`, `frameLeftInverseDerivativePath_norm`: bounds on `K⁻¹Qᵀ` and its
  derivative.
* `coordinateDerivative_norm`: a polynomial bound on `ξ_t`.
* `acceleration_eq_inverse`: solving (3.28) for `ξ_tt` in time L².

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseStrongEstimates

open Set InnerProductSpace ContinuousLinearMap MeasureTheory Euler.TimeLp Euler.VolterraConvolution
  Euler.TimeH1OperatorProduct Euler.TransverseGramInverse Euler.TransverseGramPath
  Euler.TransverseCoordinateRegularity Euler.TransverseMomentumRegularity

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)

/-- `‖K⁻¹‖ ≤ c⁻¹` uniformly in time. -/
theorem gramInversePath_norm : ‖gramInversePath T Q c hc hQ‖ ≤ c⁻¹ := by
  apply (ContinuousMap.norm_le _ (inv_nonneg.mpr hc.le)).2
  intro t
  exact norm_gramInverse_le (Q t) c hc (hQ t)

/-- `‖K_t‖ ≤ 2 ‖Q‖ ‖Q_t‖`. -/
private theorem gramDerivativePath_norm :
    ‖gramDerivativePath T Q Q₁‖ ≤ 2 * ‖Q‖ * ‖Q₁‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖(Q₁ t).adjoint.comp (Q t) + (Q t).adjoint.comp (Q₁ t)‖ ≤ _
  calc
    _ ≤ ‖(Q₁ t).adjoint.comp (Q t)‖ + ‖(Q t).adjoint.comp (Q₁ t)‖ := norm_add_le _ _
    _ ≤ ‖(Q₁ t).adjoint‖ * ‖Q t‖ + ‖(Q t).adjoint‖ * ‖Q₁ t‖ :=
      add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ = ‖Q₁ t‖ * ‖Q t‖ + ‖Q t‖ * ‖Q₁ t‖ := by norm_num
    _ ≤ ‖Q₁‖ * ‖Q‖ + ‖Q‖ * ‖Q₁‖ := by
      gcongr
      · exact Q₁.norm_coe_le_norm t
      · exact Q.norm_coe_le_norm t
      · exact Q.norm_coe_le_norm t
      · exact Q₁.norm_coe_le_norm t
    _ = _ := by ring

/-- `‖(K⁻¹)_t‖ ≤ 2 c⁻² ‖Q‖ ‖Q_t‖`. -/
private theorem gramInverseDerivativePath_norm :
    ‖gramInverseDerivativePath T Q Q₁ c hc hQ‖ ≤ 2 * (c⁻¹) ^ 2 * ‖Q‖ * ‖Q₁‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖-(gramInversePath T Q c hc hQ t).comp
    ((gramDerivativePath T Q Q₁ t).comp (gramInversePath T Q c hc hQ t))‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ‖gramInversePath T Q c hc hQ t‖ *
        (‖gramDerivativePath T Q Q₁ t‖ * ‖gramInversePath T Q c hc hQ t‖) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ c⁻¹ * ((2 * ‖Q‖ * ‖Q₁‖) * c⁻¹) := by
      gcongr
      · exact norm_gramInverse_le (Q t) c hc (hQ t)
      · exact ((gramDerivativePath T Q Q₁).norm_coe_le_norm t).trans
          (gramDerivativePath_norm T Q Q₁)
      · exact norm_gramInverse_le (Q t) c hc (hQ t)
    _ = _ := by ring

/-- `‖K⁻¹Qᵀ‖ ≤ c⁻¹ ‖Q‖`. -/
theorem frameLeftInversePath_norm :
    ‖frameLeftInversePath T Q c hc hQ‖ ≤ c⁻¹ * ‖Q‖ := by
  apply (ContinuousMap.norm_le (frameLeftInversePath T Q c hc hQ)
    (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg Q))).2
  intro t
  change ‖(gramInversePath T Q c hc hQ t).comp (Q t).adjoint‖ ≤ _
  calc
    _ ≤ ‖gramInversePath T Q c hc hQ t‖ * ‖(Q t).adjoint‖ := opNorm_comp_le _ _
    _ = ‖gramInversePath T Q c hc hQ t‖ * ‖Q t‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ c⁻¹ * ‖Q‖ := mul_le_mul (norm_gramInverse_le (Q t) c hc (hQ t))
      (Q.norm_coe_le_norm t) (norm_nonneg _) (inv_nonneg.mpr hc.le)

/-- `‖(K⁻¹Qᵀ)_t‖ ≤ 2 c⁻² ‖Q‖² ‖Q_t‖ + c⁻¹ ‖Q_t‖`. -/
theorem frameLeftInverseDerivativePath_norm :
    ‖frameLeftInverseDerivativePath T Q Q₁ c hc hQ‖ ≤
      2 * (c⁻¹) ^ 2 * ‖Q‖ ^ 2 * ‖Q₁‖ + c⁻¹ * ‖Q₁‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖(gramInverseDerivativePath T Q Q₁ c hc hQ t).comp (Q t).adjoint +
    (gramInversePath T Q c hc hQ t).comp (Q₁ t).adjoint‖ ≤ _
  calc
    _ ≤ ‖(gramInverseDerivativePath T Q Q₁ c hc hQ t).comp (Q t).adjoint‖ +
        ‖(gramInversePath T Q c hc hQ t).comp (Q₁ t).adjoint‖ := norm_add_le _ _
    _ ≤ ‖gramInverseDerivativePath T Q Q₁ c hc hQ t‖ * ‖(Q t).adjoint‖ +
        ‖gramInversePath T Q c hc hQ t‖ * ‖(Q₁ t).adjoint‖ :=
      add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ = ‖gramInverseDerivativePath T Q Q₁ c hc hQ t‖ * ‖Q t‖ +
        ‖gramInversePath T Q c hc hQ t‖ * ‖Q₁ t‖ := by norm_num
    _ ≤ (2 * (c⁻¹)^2 * ‖Q‖ * ‖Q₁‖) * ‖Q‖ + c⁻¹ * ‖Q₁‖ := by
      gcongr
      · exact ((gramInverseDerivativePath T Q Q₁ c hc hQ).norm_coe_le_norm t).trans
          (gramInverseDerivativePath_norm T Q Q₁ c hc hQ)
      · exact Q.norm_coe_le_norm t
      · exact norm_gramInverse_le (Q t) c hc (hQ t)
      · exact Q₁.norm_coe_le_norm t
    _ = _ := by ring

/-- `‖ξ_t‖ ≤ ((2 c⁻² ‖Q‖² ‖Q_t‖ + c⁻¹ ‖Q_t‖) T + c⁻¹ ‖Q‖) ‖u‖`. -/
theorem coordinateDerivative_norm (hT : 0 ≤ T) (u : TimeLp T E) :
    ‖coordinateDerivative T hT Q Q₁ c hc hQ u‖ ≤
      ((2 * (c⁻¹) ^ 2 * ‖Q‖ ^ 2 * ‖Q₁‖ + c⁻¹ * ‖Q₁‖) * T + c⁻¹ * ‖Q‖) * ‖u‖ := by
  have hs : Real.sqrt (T^2/2) ≤ T := by
    calc
      _ ≤ Real.sqrt (T^2) := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg T])
      _ = T := Real.sqrt_sq hT
  apply (productDerivative_norm_le T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ) u).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
  apply add_le_add _ (frameLeftInversePath_norm T Q c hc hQ)
  exact mul_le_mul (frameLeftInverseDerivativePath_norm T Q Q₁ c hc hQ) hs
    (Real.sqrt_nonneg _) (by positivity)

/-- If `K a = Qᵀ(f - 2 Q_t v)` a.e., then `a = K⁻¹ Qᵀ(f - 2 Q_t v)` in time L². -/
theorem acceleration_eq_inverse (hT : 0 ≤ T) (v a : TimeLp T U) (f : TimeLp T E)
    (heq : ∀ᵐ t ∂timeMeasure T, gram (extendPath T hT Q t) (a t) =
      (extendPath T hT Q t).adjoint (f t - (2 : ℝ) • extendPath T hT Q₁ t (v t))) :
    a = timeMultiplier T hT (gramInversePath T Q c hc hQ)
      ((timeMultiplier T hT Q).adjoint (f - (2 : ℝ) • timeMultiplier T hT Q₁ v)) := by
  let r := f - (2 : ℝ) • timeMultiplier T hT Q₁ v
  apply Lp.ext
  filter_upwards [heq,
    timeMultiplier_ae T hT (gramInversePath T Q c hc hQ) (momentum T hT Q r),
    momentum_ae T hT Q r,
    Lp.coeFn_sub f ((2 : ℝ) • timeMultiplier T hT Q₁ v),
    Lp.coeFn_smul (2 : ℝ) (timeMultiplier T hT Q₁ v),
    timeMultiplier_ae T hT Q₁ v] with t ht hB hp hr hs hQ₁
  change a t = (timeMultiplier T hT (gramInversePath T Q c hc hQ) (momentum T hT Q r)) t
  change r t = f t - ((2 : ℝ) • timeMultiplier T hT Q₁ v) t at hr
  change ((2 : ℝ) • timeMultiplier T hT Q₁ v) t = (2 : ℝ) • (timeMultiplier T hT Q₁ v) t at hs
  rw [hB, hp, hr, hs, hQ₁]
  have hinv := congrArg (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t))) ht
  dsimp only [extendPath] at hinv
  rw [gramInverse_gram_apply] at hinv
  exact hinv

end Euler.TransverseStrongEstimates
