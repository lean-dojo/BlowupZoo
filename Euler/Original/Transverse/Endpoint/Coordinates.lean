/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Transverse.Frame.Initial.Inverse
public import Euler.Original.Transverse.Endpoint.Calculus.Difference
public import Euler.Transverse.Endpoint.Equation.Basic
public import Euler.Analysis.Time.H1.Reconstruction.Basic
public import Euler.Analysis.Continuous.Time.Integral

/-!
# Coordinates of the nonzero-terminal endpoint solution

The coordinate derivative of the endpoint solution is the affine slope `ξ_T / T` minus the
fixed-space variational correction. The strong equation (3.28), proved for that solution, gives
its time derivative, and the bounded H¹ reconstruction recovers the continuous history path.

## Main definitions

* `coordinateSlope`: the coordinate velocity `ξ_t` of the fixed terminal-coordinate solution.
* `coordinateAcceleration`: the right side of (3.28) with zero force.
* `continuousCoordinateVelocity`, `historyVelocity`: the continuous coordinate velocity and the
  history velocity `Q ξ_t`.

## Main results

* `coordinateSlope_physical_derivative`: the coordinates of the physical solution have velocity
  `coordinateSlope`.
* `coordinateSlope_h1_of_path`, `coordinateSlope_h1`: the coordinate velocity is absolutely
  continuous with derivative `coordinateAcceleration`.
* `continuousCoordinateVelocity_eq`, `historyVelocity_eq`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.2.
-/

public section

noncomputable section


namespace Euler.TransverseEndpointCoordinates

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.InitialTimePrimitive Euler.VolterraConvolution
  Euler.TimeH1FrameTransport Euler.TransverseInitialCoordinates Euler.TransverseInitialInverse
  Euler.TransverseEndpointEnergy Euler.TransverseFixedEndpoint Euler.TransverseEndpointParameter
  Euler.TransverseEndpointMomentum Euler.TransverseEndpointVelocity Euler.TransverseEndpointEquation
  Euler.TransverseForwardInverse Euler.TimeH1Reconstruction Euler.ContinuousTimeIntegral

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖Q t v‖ ^ 2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

/-- The coordinate velocity of the fixed terminal-coordinate solution: the affine slope `ξ_T / T`
minus the zero-trace correction. -/
@[expose] def coordinateSlope : U →L[ℝ] TimeLp T U :=
  (constantFieldOperator T hT).comp (T⁻¹ • ContinuousLinearMap.id ℝ U) -
    (zeroTraceDerivatives (U := U) T hT).subtypeL.comp
      (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall (affineTrial T hT Q Q₁))

/-- The frame product of the coordinate slope is the fixed endpoint derivative of the affine
trial. -/
theorem coordinateSlope_product (ξ : U) :
    initialProductDerivative T hT Q Q₁
      (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ) =
        fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall
          (affineTrial T hT Q Q₁) ξ := by
  let r := fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall (affineTrial T hT Q Q₁) ξ
  have hr : initialTrace T hT (r : TimeLp T U) = 0 := r.property
  change initialProductDerivative T hT Q Q₁
    (constantFieldOperator T hT (T⁻¹ • ξ) - (r : TimeLp T U)) = _
  rw [map_sub, initialProductDerivative_eq_product_of_trace_zero T hT Q Q₁ _ hr]
  rfl

/-- The coordinate derivative of the fixed endpoint derivative is the coordinate slope. -/
theorem coordinateSlope_derivative (ξ : U) :
    initialCoordinateDerivative T hT Q Q₁ c hc hQ
      (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall
        (affineTrial T hT Q Q₁) ξ) =
      coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ := by
  rw [← coordinateSlope_product T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ]
  exact initialCoordinateOperator_product T hT Q Q₁ c hc hQ hd _

variable (m : Icc (0 : ℝ) T → E) (hm : ∀ t v, ⟪m t, Q t v⟫_ℝ = 0)
  (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ v : U, Q t v = η)

include hm hRange in
/-- The coordinate derivative of the physical endpoint derivative is the coordinate slope. -/
private theorem coordinateSlope_physical_derivative (ξ : U) :
    initialCoordinateDerivative T hT Q Q₁ c hc hQ
      (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ) =
      coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ := by
  rw [← fixedEndpointDerivative_eq_endpoint T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm hRange]
  exact coordinateSlope_derivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ

include hm hRange in
/-- The coordinate slope agrees almost everywhere with the continuous coordinate velocity. -/
theorem coordinateSlope_ae (hTpos : 0 < T) (ξ : U) :
    (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ : ℝ → U) =ᵐ[timeMeasure T]
      coordinateVelocityPath T hT Q Q₁ c hc hQ H
        (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ) := by
  rw [← coordinateSlope_physical_derivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm hRange ξ]
  apply coordinateVelocityPath_ae T hT Q Q₁ c hc hQ H hd hTpos
  · exact initialMomentum_weak T hT Q Q₁ H hd m hm _
      (endpointDerivative_weak T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ)
  · intro t
    exact hRange t _ (endpointDisplacement_tangent T hT m H K hK hH hsmall _
      (affineTrial_tangent T hT Q Q₁ hd m hm) ξ t)

/-- The right side of (3.28) with zero force, the generator applied to `coordinateSlope`, in
Bochner L². -/
@[expose] def coordinateAcceleration : U →L[ℝ] TimeLp T U :=
  (timeMultiplier T hT (generator T Q Q₁ c hc hQ)).comp
    (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

/-- A continuous path that solves `v' = generator v` on `[0, T]` and represents the coordinate
slope almost everywhere is absolutely continuous, with the coordinate acceleration as derivative
almost everywhere. -/
theorem coordinateSlope_h1_of_path (ξ : U) (v : ℝ → U) (hv : Continuous v)
    (hgen : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt v (generator T Q Q₁ c hc hQ t (v t)) (Icc (0 : ℝ) T) t)
    (hae : (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ : ℝ → U) =ᵐ[timeMeasure T] v) :
    AbsolutelyContinuousOnInterval v 0 T ∧
      (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ : ℝ → U) =ᵐ[timeMeasure T] v ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (coordinateAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t) t := by
  let g : C(Icc (0 : ℝ) T, U) := ⟨fun t ↦ generator T Q Q₁ c hc hQ t (v t),
    (generator T Q Q₁ c hc hQ).continuous.clm_apply (hv.comp continuous_subtype_val)⟩
  have hdv (t : Icc (0 : ℝ) T) : HasDerivWithinAt v (g t) (Icc (0 : ℝ) T) t := hgen t
  have hcont : AbsolutelyContinuousOnInterval v 0 T := by
    have hl : LipschitzOnWith ‖g‖₊ v (Icc (0 : ℝ) T) := by
      apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := extendPath T hT g)
      · intro t ht
        simpa only [extendPath, projIcc_of_mem hT ht] using hdv ⟨t, ht⟩
      · intro t _
        exact g.norm_coe_le_norm (projIcc 0 T hT t)
    exact (show LipschitzOnWith ‖g‖₊ v (uIcc (0 : ℝ) T) by
      simpa only [uIcc_of_le hT] using hl).absolutelyContinuousOnInterval
  refine ⟨hcont, hae, ?_⟩
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem, hae, timeMultiplier_ae T hT (generator T Q Q₁ c hc hQ)
    (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ)] with t ht hs ha
  have hti : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  change HasDerivAt v (timeMultiplier T hT (generator T Q Q₁ c hc hQ)
    (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ) t) t
  rw [ha, hs]
  have hdt := (hdv ⟨t, hti⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  change HasDerivAt v (generator T Q Q₁ c hc hQ ⟨t, hti⟩ (v t)) t at hdt
  simpa only [extendPath, projIcc_of_mem hT hti] using hdt

/-- The continuous coordinate velocity, rebuilt from `coordinateSlope` and
`coordinateAcceleration` by the bounded H¹ reconstruction. -/
@[expose] def continuousCoordinateVelocity : U →L[ℝ] C(Icc (0 : ℝ) T, U) :=
  (valuePart T hT).comp (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall) +
    (derivativePart T hT).comp (coordinateAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

/-- The history velocity `Q ξ_t` of the fixed terminal-coordinate solution. -/
@[expose] def historyVelocity : U →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (multiplier Q).comp (continuousCoordinateVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

section Regularity

variable (Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (hTpos : 0 < T)
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))

include hm hRange hd₁ hframe hTpos in
/-- The continuous coordinate velocity is absolutely continuous, represents the coordinate
slope, and has the coordinate acceleration as derivative. -/
theorem coordinateSlope_h1 (ξ : U) :
    let v := coordinateVelocityPath T hT Q Q₁ c hc hQ H
      (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ)
    AbsolutelyContinuousOnInterval v 0 T ∧
      (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ : ℝ → U) =ᵐ[timeMeasure T] v ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (coordinateAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t) t := by
  exact coordinateSlope_h1_of_path T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ _
    (coordinateVelocityPath_continuous T hT Q Q₁ c hc hQ H _)
    (fun t ↦ (endpoint_coordinate_equation T hT Q Q₁ Q₂ c hc hQ H hTpos hd hd₁ hframe
      m hm hRange K hK hH hsmall _ (affineTrial_tangent T hT Q Q₁ hd m hm) ξ t).2)
    (coordinateSlope_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm hRange hTpos ξ)

include hm hRange hd₁ hframe hTpos in
/-- The bounded reconstruction is the classical coordinate velocity at every time, so the history
estimates apply to the primary solution. -/
theorem continuousCoordinateVelocity_eq (ξ : U) (t : Icc (0 : ℝ) T) :
    continuousCoordinateVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t =
      coordinateVelocityPath T hT Q Q₁ c hc hQ H
        (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ) t := by
  have hreg := coordinateSlope_h1 T hT Q Q₁ H c hc hQ hd K hK hH hsmall
    m hm hRange Q₂ hTpos hd₁ hframe ξ
  exact reconstruction_eq_path T hTpos _ _ _ hreg.1 hreg.2.1 hreg.2.2 t

include hm hRange hd₁ hframe hTpos in
/-- The history velocity is the frame applied to the continuous coordinate velocity. -/
theorem historyVelocity_eq (ξ : U) (t : Icc (0 : ℝ) T) :
    historyVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t =
      Q t (coordinateVelocityPath T hT Q Q₁ c hc hQ H
        (endpointDerivative T hT m H K hK hH hsmall (affineTrial T hT Q Q₁) ξ) t) := by
  change Q t (continuousCoordinateVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t) = _
  rw [continuousCoordinateVelocity_eq T hT Q Q₁ H c hc hQ hd K hK hH hsmall
    m hm hRange Q₂ hTpos hd₁ hframe]

end Regularity

end Euler.TransverseEndpointCoordinates
