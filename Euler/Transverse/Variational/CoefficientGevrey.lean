/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.OperatorGevreyCalculus

public import Euler.Analysis.Gevrey.Basic
public import Euler.Transverse.Variational.ParameterRegularity
import Euler.Analysis.Time.Lp.Coefficient.Gevrey

/-!
# Factorial bounds for the transverse form coefficients

If the frame `Q` and its derivative `Q_t` depend smoothly on a parameter with factorial bounds
`C · majorant R 0 n`, then so do the fixed-space maps of (3.27). The constants are polynomial in
the frame bounds and the interval length. The potential `H` needs no bound: under the Jacobi
equation `Q_tt = -H Q` the operator of (3.27) is `momentumOperator`, which contains `Q` and `Q_t`
only.

## Main definitions

* `derivativeCost`: the constant `T C₁ + C₀`.
* `formCost`: the constant `3 (T C₁ + C₀)²`.

## Main results

* `fixedFrameDerivative_bound`, `fixedFramePrimitive_bound`: bounds for `ξ_t ↦ (Qξ)_t` and
  `ξ_t ↦ Qξ`.
* `momentumOperator_bound`: the bound for `momentumOperator`.
* `fixedFrameOperator_bound`: the bound for the fixed-space operator under the Jacobi equation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.TransverseCoefficientGevrey

open Set ContinuousLinearMap InnerProductSpace Euler.TimeLp Euler.TerminalTimePrimitive
  Euler.TimeH1OperatorProduct Euler.TimeH1FrameTransport Euler.TimeLpCoefficientMap
  Euler.TimeLpCoefficientGevrey Euler.OperatorGevreyCalculus Euler.Gevrey
  Euler.TransverseVariationalInverse Euler.TransverseFixedSpaceInverse
  Euler.TransverseParameterRegularity Euler.VolterraConvolution

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The constant `T C₁ + C₀` for the physical derivative map. -/
@[expose] def derivativeCost (T C₀ C₁ : ℝ) : ℝ := T*C₁+C₀

/-- The constant `3 (T C₁ + C₀)²` for the fixed-space operator. -/
@[expose] def formCost (T C₀ C₁ : ℝ) : ℝ := 3 * (derivativeCost T C₀ C₁)^2

omit [CompleteSpace U] [CompleteSpace E] in
/-- Factorial bounds on `Q` and `Q₁` give the bound `derivativeCost T C₀ C₁ · majorant R 0 n`
on the derivatives of `fixedFrameDerivative`. -/
private theorem fixedFrameDerivative_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (R C₀ C₁ : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fixedFrameDerivative T hT (Q y) (Q₁ y)) x‖ ≤
      derivativeCost T C₀ C₁ * majorant R 0 n := by
  have hb := clm_comp_const_right_bound
    (fun y ↦ productDerivative T hT (Q y) (Q₁ y))
    (zeroTraceDerivatives (U := U) T hT).subtypeL
    (contDiff_productDerivative T hT Q Q₁ hQ hQ₁)
    R (derivativeCost T C₀ C₁) hR (by unfold derivativeCost; positivity) 0
    (productDerivative_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR hC₀ hC₁ 0 hbQ hbQ₁) n x
  apply hb.trans
  have hN : ‖(zeroTraceDerivatives (U := U) T hT).subtypeL‖ * derivativeCost T C₀ C₁ ≤
      derivativeCost T C₀ C₁ := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le
      (show 0 ≤ derivativeCost T C₀ C₁ by unfold derivativeCost; positivity))
  exact mul_le_mul_of_nonneg_right
    hN (majorant_nonneg R hR 0 n)

omit [CompleteSpace U] [CompleteSpace E] in
/-- The derivatives of `fixedFramePrimitive` satisfy the bound of
`fixedFrameDerivative_bound` times `T`. -/
theorem fixedFramePrimitive_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (R C₀ C₁ : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fixedFramePrimitive T hT (Q y) (Q₁ y)) x‖ ≤
      (T * derivativeCost T C₀ C₁) * majorant R 0 n := by
  exact primitive_comp_bound T hT (fun y ↦ fixedFrameDerivative T hT (Q y) (Q₁ y))
    (contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁)
    R (derivativeCost T C₀ C₁) hR (by unfold derivativeCost; positivity) 0
    (fixedFrameDerivative_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR hC₀ hC₁ hbQ hbQ₁) n x

omit [CompleteSpace U] [CompleteSpace E] in
/-- A multiplier restricted to the zero-trace space keeps its factorial bound. -/
private theorem restrictedMultiplier_bound (T : ℝ) (hT : 0 ≤ T)
    (A : P → C(Icc (0 : ℝ) T, U →L[ℝ] E)) (hA : ContDiff ℝ ∞ A)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R 0 n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (timeMultiplier T hT (A y)).comp
      (zeroTraceDerivatives (U := U) T hT).subtypeL) x‖ ≤ C * majorant R 0 n := by
  apply (clm_comp_const_right_bound (fun y ↦ timeMultiplier T hT (A y))
    (zeroTraceDerivatives (U := U) T hT).subtypeL (contDiff_timeMultiplier T hT A hA)
    R C hR hC 0 (timeMultiplier_bound T hT A hA R C hR hC 0 hb) n x).trans
  have hN : ‖(zeroTraceDerivatives (U := U) T hT).subtypeL‖ * C ≤ C := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le hC
  exact mul_le_mul_of_nonneg_right hN (majorant_nonneg R hR 0 n)

/-- Factorial bounds on `Q` and `Q₁` give the bound `formCost T C₀ C₁ · majorant R 0 n` on the
derivatives of `momentumOperator`. -/
theorem momentumOperator_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (R C₀ C₁ : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ momentumOperator T hT (Q y) (Q₁ y)) x‖ ≤
      formCost T C₀ C₁ * majorant R 0 n := by
  let S := (zeroTraceDerivatives (U := U) T hT).subtypeL
  let D := fun y ↦ fixedFrameDerivative T hT (Q y) (Q₁ y)
  let Z := fun y ↦ fixedFramePrimitive T hT (Q y) (Q₁ y)
  have hD : ContDiff ℝ ∞ D := contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁
  have hZ : ContDiff ℝ ∞ Z := contDiff_fixedFramePrimitive T hT Q Q₁ hQ hQ₁
  have hM : ContDiff ℝ ∞ (fun y ↦ (timeMultiplier T hT (Q y)).comp S) :=
    (contDiff_timeMultiplier T hT Q hQ).clm_comp contDiff_const
  have hM₁ : ContDiff ℝ ∞ (fun y ↦ (timeMultiplier T hT (Q₁ y)).comp S) :=
    (contDiff_timeMultiplier T hT Q₁ hQ₁).clm_comp contDiff_const
  have hd0 : 0 ≤ derivativeCost T C₀ C₁ := by unfold derivativeCost; positivity
  have hbD := fixedFrameDerivative_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR hC₀ hC₁ hbQ hbQ₁
  have hbZ := fixedFramePrimitive_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR hC₀ hC₁ hbQ hbQ₁
  have h₀ := clm_comp_bound (fun y ↦ (D y).adjoint) (fun y ↦ (timeMultiplier T hT (Q y)).comp S)
    (contDiff_adjoint hD) hM R (derivativeCost T C₀ C₁) C₀ hR hd0 hC₀ 0 0
    (adjoint_bound D hD R _ hR hd0 0 hbD) (restrictedMultiplier_bound T hT Q hQ R C₀ hR hC₀ hbQ)
  have h₁ := clm_comp_bound (fun y ↦ (Z y).adjoint) (fun y ↦ (timeMultiplier T hT (Q₁ y)).comp S)
    (contDiff_adjoint hZ) hM₁ R (T * derivativeCost T C₀ C₁) C₁ hR (mul_nonneg hT hd0) hC₁ 0 0
    (adjoint_bound Z hZ R _ hR (mul_nonneg hT hd0) 0 hbZ)
    (restrictedMultiplier_bound T hT Q₁ hQ₁ R C₁ hR hC₁ hbQ₁)
  have h := sub_bound _ _ ((contDiff_adjoint hD).clm_comp hM) ((contDiff_adjoint hZ).clm_comp hM₁)
    R (3 * derivativeCost T C₀ C₁ * C₀) (3 * (T * derivativeCost T C₀ C₁) * C₁) 0 h₀ h₁ n x
  have he : 3 * derivativeCost T C₀ C₁ * C₀ + 3 * (T * derivativeCost T C₀ C₁) * C₁ =
      formCost T C₀ C₁ := by unfold formCost derivativeCost; ring
  rw [he] at h
  exact h

/-- If `Q' = Q₁` and `Q₁' = Q₂ = -H Q` at every parameter, factorial bounds on `Q` and `Q₁` give
the bound `formCost T C₀ C₁ · majorant R 0 n` on the derivatives of `fixedFrameOperator`. No
bound on `H` or on its derivatives in the parameter is used. -/
theorem fixedFrameOperator_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (H : P → C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (Q₂ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hd : ∀ x (t : Icc (0 : ℝ) T),
      HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
    (hd₁ : ∀ x (t : Icc (0 : ℝ) T),
      HasDerivWithinAt (extendPath T hT (Q₁ x)) (Q₂ x t) (Icc (0 : ℝ) T) t)
    (hframe : ∀ x t, Q₂ x t = -((H x t).comp (Q x t)))
    (R C₀ C₁ : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fixedFrameOperator T hT (Q y) (Q₁ y) (H y)) x‖ ≤
      formCost T C₀ C₁ * majorant R 0 n := by
  rw [funext fun y ↦ fixedFrameOperator_eq_momentum T hT (Q y) (Q₁ y) (H y) (hd y) (Q₂ y)
    (hd₁ y) (hframe y)]
  exact momentumOperator_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR hC₀ hC₁ hbQ hbQ₁ n x

end Euler.TransverseCoefficientGevrey
