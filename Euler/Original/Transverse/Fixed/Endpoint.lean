/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Compatibility.InitialH1OperatorProduct
public import Euler.Transverse.Endpoint.Equation.Uniqueness
public import Euler.Original.Transverse.Fixed.SpaceInverse

/-!
# The nonzero-terminal inverse on the fixed coordinate space

The nonzero-terminal variational inverse is posed on the same fixed coordinate Hilbert space as
the packet inverse. The zero-trace correction is a coercive solve. Frame transport has full
range, so the result equals the physical endpoint solution `endpointDerivative`.

## Main definitions

* `fixedEndpointCorrection`: the zero-trace correction for a trial `L`.
* `fixedEndpointDerivative`: the trial minus the frame derivative of its correction.

## Main results

* `fixedFrame_energy`: the fixed coordinate form is the restriction of the physical form.
* `fixedEndpointDerivative_physical_orthogonal`: the result is energy-orthogonal to all
  transverse derivatives.
* `fixedEndpointDerivative_eq_endpoint`: the result is `endpointDerivative`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section


namespace Euler.TransverseFixedEndpoint

open MeasureTheory Set InnerProductSpace ContinuousLinearMap Euler.CoerciveProjection
  Euler.TimeLp Euler.TerminalTimePrimitive Euler.InitialTimePrimitive
  Euler.VolterraConvolution Euler.TimeH1OperatorProduct Euler.TimeH1FrameTransport
  Euler.TransverseVariationalInverse Euler.TransverseFixedSpaceInverse
  Euler.TransverseEndpointEnergy

variable {U E V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

include hd in
/-- The fixed frame derivative of a zero-trace coordinate field has zero initial trace. -/
theorem fixedFrameDerivative_trace_zero (v : zeroTraceDerivatives (U := U) T hT) :
    initialTrace T hT (fixedFrameDerivative T hT Q Q₁ v) = 0 := by
  have hv : initialTrace T hT (v : TimeLp T U) = 0 := v.property
  change initialTrace T hT (productDerivative T hT Q Q₁ (v : TimeLp T U)) = 0
  rw [initialTrace_productDerivative T hT Q Q₁ hd, hv, map_zero]

include hd in
/-- The fixed coordinate form is the restriction of the physical initial-zero form. -/
theorem fixedFrame_energy (u v : zeroTraceDerivatives (U := U) T hT) :
    ⟪energyOperator T hT H (fixedFrameDerivative T hT Q Q₁ u),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ =
        ⟪fixedFrameOperator T hT Q Q₁ H u, v⟫_ℝ := by
  rw [energyOperator_inner, fixedFrameOperator_inner,
    initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT _
      (fixedFrameDerivative_trace_zero T hT Q Q₁ hd u),
    initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT _
      (fixedFrameDerivative_trace_zero T hT Q Q₁ hd v)]
  rfl

/-- The zero-trace correction solving the fixed-space variational equation with trial `L`. -/
@[expose] def fixedEndpointCorrection (L : V →L[ℝ] TimeLp T E) :
    V →L[ℝ] zeroTraceDerivatives (U := U) T hT :=
  (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
    (fixedCoercivity_pos T hT Q Q₁ c hc)
    (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)).comp
      ((fixedFrameDerivative T hT Q Q₁).adjoint.comp ((energyOperator T hT H).comp L))

/-- The trial `L` minus the frame derivative of its correction. -/
@[expose] def fixedEndpointDerivative (L : V →L[ℝ] TimeLp T E) : V →L[ℝ] TimeLp T E :=
  L - (fixedFrameDerivative T hT Q Q₁).comp
    (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L)

/-- The correction satisfies the fixed-space variational equation. -/
theorem fixedEndpointCorrection_equation (L : V →L[ℝ] TimeLp T E) (Y : V)
    (v : zeroTraceDerivatives (U := U) T hT) :
    ⟪energyOperator T hT H (fixedFrameDerivative T hT Q Q₁
        (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y)),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ =
        ⟪energyOperator T hT H (L Y), fixedFrameDerivative T hT Q Q₁ v⟫_ℝ := by
  rw [fixedFrame_energy T hT Q Q₁ H hd]
  change ⟪fixedFrameOperator T hT Q Q₁ H
    (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
      (fixedCoercivity_pos T hT Q Q₁ c hc)
      (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)
      ((fixedFrameDerivative T hT Q Q₁).adjoint (energyOperator T hT H (L Y)))), v⟫_ℝ = _
  rw [operator_inverse_apply, adjoint_inner_left]

/-- The fixed endpoint derivative is energy-orthogonal to zero-trace coordinate fields. -/
theorem fixedEndpointDerivative_orthogonal (L : V →L[ℝ] TimeLp T E) (Y : V)
    (v : zeroTraceDerivatives (U := U) T hT) :
    ⟪energyOperator T hT H (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ = 0 := by
  change ⟪energyOperator T hT H (L Y - fixedFrameDerivative T hT Q Q₁
    (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y)), _⟫_ℝ = 0
  rw [map_sub, inner_sub_left, fixedEndpointCorrection_equation, sub_self]

variable (m : Icc (0 : ℝ) T → E) (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
  (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)

include hm in
/-- The fixed endpoint derivative differs from the trial by a transverse derivative. -/
private theorem fixedEndpointDerivative_sub_mem (L : V →L[ℝ] TimeLp T E) (Y : V) :
    fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y - L Y ∈
      transverseDerivatives T hT m := by
  let r := fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y
  have hr : fixedFrameDerivative T hT Q Q₁ r ∈ transverseDerivatives T hT m :=
    (transverseForward T hT Q Q₁ hd m hm r).property
  have he : fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y - L Y =
      -(fixedFrameDerivative T hT Q Q₁ r) := by
    change (L Y - fixedFrameDerivative T hT Q Q₁ r) - L Y = _
    abel
  rw [he]
  exact (transverseDerivatives T hT m).neg_mem hr

include hm hRange in
/-- The fixed endpoint derivative is energy-orthogonal to all transverse derivatives. -/
private theorem fixedEndpointDerivative_physical_orthogonal (L : V →L[ℝ] TimeLp T E) (Y : V)
    (v : transverseDerivatives T hT m) :
    ⟪energyOperator T hT H (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y),
      (v : TimeLp T E)⟫_ℝ = 0 := by
  have hv := congrArg (fun z : transverseDerivatives T hT m ↦ (z : TimeLp T E))
    (transverseForward_backward T hT Q Q₁ c hc hQ hd m hm hRange v)
  change fixedFrameDerivative T hT Q Q₁ (transverseBackward T hT Q Q₁ c hc hQ hd m v) =
    (v : TimeLp T E) at hv
  rw [← hv]
  exact fixedEndpointDerivative_orthogonal T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y _

include hm hRange in
/-- The fixed-space solve is the nonzero-terminal inverse `endpointDerivative` used in
activation. -/
theorem fixedEndpointDerivative_eq_endpoint (L : V →L[ℝ] TimeLp T E) :
    fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L =
      endpointDerivative T hT m H K hK hH hsmall L := by
  apply ContinuousLinearMap.ext
  intro Y
  let u := fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y
  let w := endpointDerivative T hT m H K hK hH hsmall L Y
  have hdiff : u - w ∈ transverseDerivatives T hT m := by
    have h₁ := fixedEndpointDerivative_sub_mem T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm L Y
    have h₂ := endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y
    have hh := (transverseDerivatives T hT m).sub_mem h₁ h₂
    have he : (u - L Y) - (w - L Y) = u - w := by abel
    exact he ▸ hh
  let d : transverseDerivatives T hT m := ⟨u - w, hdiff⟩
  have hu : ⟪energyOperator T hT H u, (d : TimeLp T E)⟫_ℝ = 0 :=
    fixedEndpointDerivative_physical_orthogonal T hT Q Q₁ H c hc hQ hd K hK hH
        hsmall m hm hRange L Y d
  have hw : ⟪energyOperator T hT H w, (d : TimeLp T E)⟫_ℝ = 0 := by
    rw [energyOperator_inner, initialPrimitiveTimeLp_transverse T hT m d]
    exact endpointDerivative_weak T hT m H K hK hH hsmall L Y d
  have hz : ⟪energyOperator T hT H (u - w), u - w⟫_ℝ = 0 := by
    change ⟪energyOperator T hT H (u - w), (d : TimeLp T E)⟫_ℝ = 0
    rw [map_sub, inner_sub_left, hu, hw, sub_zero]
  have hc' := energyOperator_coercive T hT H K hK hH hsmall (u - w)
  rw [hz] at hc'
  have hn : ‖u - w‖ = 0 := by nlinarith only [hc', norm_nonneg (u - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end Euler.TransverseFixedEndpoint
