/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.History.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
public import Euler.Packets.Primary.Construction.Uncut
public import Euler.Transverse.History.Bounds

/-!
# Label sensitivity of the history velocity

On the history interval `[0, t0]` the transverse velocity is the stationary
displacement of §3.2 of the Euler paper, solved label by label from the
coefficient paths of the parent. The neighbor estimates of §4.3 compare
nearby labels, so they need this velocity to be Lipschitz in the label.
A smooth coefficient path is Lipschitz in the label with constant the sup
of its spatial derivative. The history velocity and its label differences
are bounded by explicit costs computed from the frame, its derivative and
the Hessian path. No continuity or estimate of the solved history is
assumed.

## Main definitions

* `historyTransportCost`: the transport cost from the sup norms of the frame and its derivative.
* `historyLabelSizeCost`: the label-uniform bound on the history velocity.
* `historyLabelDifferenceCost`: the label-uniform Lipschitz constant of the history velocity.

## Main results

* `coefficient_label_difference`: a smooth coefficient path is Lipschitz in the label, uniformly in
  time.
* `labelVelocity_norm`: the history velocity is bounded by `historyLabelSizeCost`.
* `labelVelocity_difference`: the history velocity is Lipschitz in the label with constant
  `historyLabelDifferenceCost`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 4.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 2, 3.2 and 13.1.
-/

public section

section

/-! Uniform label difference estimates from the coefficient derivatives. -/

noncomputable section

namespace Euler.PacketActivationHistory
open Set InnerProductSpace ContinuousLinearMap Euler.TransverseSourceCoefficientPath
open scoped BoundedContinuousFunction

section Coefficients

variable {T : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


/-- Evaluating a coefficient path at one label does not increase its norm.
-/
private theorem coefficient_label_norm (A : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 V) (x : ℝ^3) :
    ‖pathEvaluation x A.field‖ ≤ ‖A.field‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  exact ((A.field t).norm_coe_le_norm x).trans (A.field.norm_coe_le_norm t)

/-- A smooth coefficient path is Lipschitz in the label at each time, with
constant the sup of its spatial derivative. -/
theorem coefficient_difference (A : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 V)
    (t : Icc (0 : ℝ) T) (x y : ℝ^3) :
    ‖A.field t x-A.field t y‖ ≤ ‖A.derivative.field‖*‖x-y‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (s := Set.univ) (fun z _ ↦ (A.smooth t).differentiable (by simp) z)
    (fun z _ ↦ ?_) (convex_univ : Convex ℝ (Set.univ : Set ℝ^3)) (mem_univ y) (mem_univ x)
  rw [← A.derivativeField_eq]
  exact ((A.derivative.field t).norm_coe_le_norm z).trans (A.derivative.field.norm_coe_le_norm t)

/-- Label evaluations of a smooth coefficient path are Lipschitz in the
label, uniformly in time. -/
private theorem coefficient_label_difference (A : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 V)
    (x y : ℝ^3) :
    ‖pathEvaluation x A.field-pathEvaluation y A.field‖ ≤ ‖A.derivative.field‖*‖x-y‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro t
  exact coefficient_difference A t x y

end Coefficients

end Euler.PacketActivationHistory

end

end

section

/-! Label sensitivity of the stationary history. All constants are computed from the supplied
smooth coefficient paths, and no continuity or estimate for the solved history is assumed. -/

noncomputable section

namespace Euler.PacketActivationHistory

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.TransverseSourceCoefficientPath Euler.TransverseHistoryBounds Euler.TimeH1FrameTransport
open scoped BoundedContinuousFunction

/-- The transport cost polynomial is monotone in the frame and
frame-derivative sizes. -/
private theorem transport_polynomial_mono {ci T q Q p P : ℝ}
    (hci : 0 ≤ ci) (hT : 0 ≤ T) (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hq : q ≤ Q) (hp : p ≤ P) :
    1+((2*ci^2*q^2*p+ci*p)*T+ci*q) ≤ 1+((2*ci^2*Q^2*P+ci*P)*T+ci*Q) := by
  gcongr

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D)


/-- The transport cost of the history, computed from the sup norms of the
frame and its derivative. -/
@[expose] def historyTransportCost : ℝ :=
  1+((2*(D.frameLower⁻¹)^2*‖D.frame.field‖^2*‖D.frameDerivative.field‖+
    D.frameLower⁻¹*‖D.frameDerivative.field‖)*D.T+D.frameLower⁻¹*‖D.frame.field‖)

/-- The label-uniform bound on the history velocity. -/
@[expose] def historyLabelSizeCost : ℝ :=
  historyCost D.T D.frameLower ‖D.frame.field‖ ‖D.frameDerivative.field‖
    (D.T*‖D.frameDerivative.field‖+‖D.frame.field‖) (1+D.T^2*‖B.H.field‖)
    (historyTransportCost (D := D))

/-- The label-uniform Lipschitz constant of the history velocity. -/
@[expose] def historyLabelDifferenceCost : ℝ :=
  historyDifferenceCost D.T D.frameLower ‖D.frame.field‖ ‖D.frameDerivative.field‖
    (D.T*‖D.frameDerivative.field‖+‖D.frame.field‖) (1+D.T^2*‖B.H.field‖)
    (historyTransportCost (D := D)) ‖D.frame.derivative.field‖
    ‖D.frameDerivative.derivative.field‖ ‖B.H.derivative.field‖

omit [CompleteSpace U] in
/-- The history transport cost is nonnegative. -/
theorem historyTransportCost_nonneg : 0 ≤ historyTransportCost (D := D) := by
  have := D.T_pos
  have := D.frameLower_pos
  unfold historyTransportCost
  positivity

omit [CompleteSpace U] in
/-- The transport cost at every label is at most the history transport cost.
-/
private theorem label_transportCost_le (x : ℝ^3) :
    transportCost D.T (B.coefficients.labelFrame x) (B.coefficients.labelFrameDerivative x)
      D.frameLower ≤ historyTransportCost (D := D) := by
  have hq := coefficient_label_norm D.frame x
  have hq₁ := coefficient_label_norm D.frameDerivative x
  unfold transportCost historyTransportCost
  change 1+((2*(D.frameLower⁻¹)^2*‖pathEvaluation x D.frame.field‖^2*
      ‖pathEvaluation x D.frameDerivative.field‖+
      D.frameLower⁻¹*‖pathEvaluation x D.frameDerivative.field‖)*D.T+
      D.frameLower⁻¹*‖pathEvaluation x D.frame.field‖) ≤ _
  exact transport_polynomial_mono (inv_nonneg.mpr D.frameLower_pos.le) D.T_pos.le
    (norm_nonneg _) (norm_nonneg _) hq hq₁

omit [CompleteSpace U] in
/-- The frame size at every label is at most its sup over labels. -/
private theorem label_derivative_size (x : ℝ^3) :
    D.T*‖B.coefficients.labelFrameDerivative x‖+‖B.coefficients.labelFrame x‖ ≤
      D.T*‖D.frameDerivative.field‖+‖D.frame.field‖ :=
  add_le_add (mul_le_mul_of_nonneg_left (coefficient_label_norm D.frameDerivative x) D.T_pos.le)
    (coefficient_label_norm D.frame x)

omit [CompleteSpace U] in
/-- The Hessian size at every label is at most its sup over labels. -/
private theorem label_energy_size (x : ℝ^3) :
    1+D.T^2*‖B.coefficients.labelHessian x‖ ≤ 1+D.T^2*‖B.H.field‖ :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (coefficient_label_norm B.H x) (sq_nonneg D.T))

omit [CompleteSpace U] in
/-- The history Lipschitz constant is nonnegative. -/
theorem historyLabelDifferenceCost_nonneg : 0 ≤ historyLabelDifferenceCost B := by
  apply historyDifferenceCost_nonneg
  · exact D.T_pos.le
  · exact D.frameLower_pos.le
  · positivity
  · positivity
  · positivity [D.T_pos]
  · positivity
  · exact historyTransportCost_nonneg (D := D)
  · positivity
  · positivity
  · positivity

/-- The history velocity at every label is bounded by the label size cost.
-/
theorem labelVelocity_norm (x : ℝ^3) :
    ‖B.coefficients.labelVelocity x‖ ≤ historyLabelSizeCost B := by
  exact historyVelocity_norm_le D.T D.T_pos.le
    (B.coefficients.labelFrame x) (B.coefficients.labelFrameDerivative x)
    (B.coefficients.labelHessian x) D.frameLower D.frameLower_pos
    (B.coefficients.labelFrame_lower x) (B.coefficients.labelFrame_derivative x)
    B.potential B.potential_nonneg (B.coefficients.labelHessian_upper x) B.small D.T_pos
    ‖D.frame.field‖ ‖D.frameDerivative.field‖
    (D.T*‖D.frameDerivative.field‖+‖D.frame.field‖) (1+D.T^2*‖B.H.field‖)
    (historyTransportCost (D := D)) (coefficient_label_norm D.frame x)
    (coefficient_label_norm D.frameDerivative x) (label_derivative_size B x)
    (label_energy_size B x) (label_transportCost_le B x)

/-- The history velocity is Lipschitz in the label with constant
`historyLabelDifferenceCost`. -/
private theorem labelVelocity_difference (x y : ℝ^3) :
    ‖B.coefficients.labelVelocity x-B.coefficients.labelVelocity y‖ ≤
      historyLabelDifferenceCost B*‖x-y‖ := by
  exact historyVelocity_sub_norm_le_of_coefficient_bounds D.T D.T_pos.le
    (B.coefficients.labelFrame x) (B.coefficients.labelFrameDerivative x)
    (B.coefficients.labelHessian x) D.frameLower D.frameLower_pos
    (B.coefficients.labelFrame_lower x) (B.coefficients.labelFrame_derivative x)
    B.potential B.potential_nonneg (B.coefficients.labelHessian_upper x) B.small
    (B.coefficients.labelFrame y) (B.coefficients.labelFrameDerivative y)
    (B.coefficients.labelHessian y) (B.coefficients.labelFrame_lower y)
    (B.coefficients.labelFrame_derivative y) (B.coefficients.labelHessian_upper y) D.T_pos
    ‖D.frame.field‖ ‖D.frameDerivative.field‖
    (D.T*‖D.frameDerivative.field‖+‖D.frame.field‖) (1+D.T^2*‖B.H.field‖)
    (historyTransportCost (D := D)) (coefficient_label_norm D.frame x)
    (coefficient_label_norm D.frame y) (coefficient_label_norm D.frameDerivative x)
    (coefficient_label_norm D.frameDerivative y) (label_derivative_size B x)
    (label_derivative_size B y)
    (label_energy_size B x) (label_energy_size B y) (label_transportCost_le B x)
    (label_transportCost_le B y) ‖D.frame.derivative.field‖ ‖D.frameDerivative.derivative.field‖
    ‖B.H.derivative.field‖ ‖x-y‖ (coefficient_label_difference D.frame x y)
    (coefficient_label_difference D.frameDerivative x y) (coefficient_label_difference B.H x y)

/-- Pointwise in time and datum, the history velocity is Lipschitz in the
label. -/
theorem labelVelocity_point_difference (x y : ℝ^3) (ξ : U) (t : Icc (0 : ℝ) D.T) :
    ‖B.coefficients.labelVelocity x ξ t-B.coefficients.labelVelocity y ξ t‖ ≤
      historyLabelDifferenceCost B*‖x-y‖*‖ξ‖ := by
  exact (((B.coefficients.labelVelocity x-B.coefficients.labelVelocity y) ξ).norm_coe_le_norm
      t).trans
    ((B.coefficients.labelVelocity x-B.coefficients.labelVelocity y).le_of_opNorm_le
      (labelVelocity_difference B x y) ξ)

end Euler.PacketActivationHistory

end

end
