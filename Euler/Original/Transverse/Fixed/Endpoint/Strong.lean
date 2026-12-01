/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Endpoint.Coordinates

/-!
# The affine-terminal inverse solves the transverse equation

The transverse inverse of §3.4 is first built as a variational solution of (3.27). This
file shows that the affine-terminal solution, with prescribed terminal displacement, solves
the homogeneous form of (3.28) in the strong sense. Its velocity lies in the range of the
frame at every time, including both endpoints, which follows from the explicit coordinate
primitive. The velocity is absolutely continuous with derivative given by the coordinate
generator.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.FixedEndpointStrong

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.InitialTimePrimitive Euler.VolterraConvolution
  Euler.TimeH1OperatorProduct Euler.TransverseInitialCoordinates Euler.TransverseEndpointEnergy
  Euler.TransverseFixedEndpoint Euler.TransverseEndpointParameter Euler.TransverseEndpointMomentum
  Euler.TransverseMomentumRegularity Euler.TransverseEndpointVelocity
  Euler.TransverseEndpointDifferentiation Euler.TransverseEndpointEquation
  Euler.TransverseEndpointCoordinates Euler.TransverseForwardInverse Euler.TimeH1Reconstruction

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

/-- The constructed fixed-coordinate endpoint inverse obeys the
weak momentum identity, for every trial lift. -/
private theorem fixedEndpointDerivative_weak
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : V →L[ℝ] TimeLp T E) (Y : V)
    (v : TimeLp T U) (hv : initialTrace T hT v = 0) :
    let u := fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y
    ⟪momentum T hT Q u, v⟫_ℝ =
      -⟪initialMomentumForcing T hT Q Q₁ H u, primitiveTimeLp T hT v⟫_ℝ := by
  dsimp only
  have ht := fixedEndpointDerivative_orthogonal T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y ⟨v, hv⟩
  rw [energyOperator_inner,
    initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT _
      (fixedFrameDerivative_trace_zero T hT Q Q₁ hd ⟨v, hv⟩)] at ht
  change ⟪fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y,
      productDerivative T hT Q Q₁ v⟫_ℝ -
    ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT
      (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y)),
      primitiveTimeLp T hT (productDerivative T hT Q Q₁ v)⟫_ℝ = 0 at ht
  rw [primitiveTimeLp_productDerivative T hT Q Q₁ hd] at ht
  simp only [productDerivative, add_apply, comp_apply, inner_add_right] at ht
  simp only [momentum, initialMomentumForcing, sub_apply, comp_apply,
    inner_sub_left, adjoint_inner_left]
  linarith only [ht]

/-- The affine fixed-coordinate solution lies in the frame range
at every time, including the two endpoints. -/
private theorem coordinateSlope_range (ξ : U) (t : Icc (0 : ℝ) T) :
    ∃ x : U, Q t x = initialRealPrimitive T
      (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall
        (affineTrial T hT Q Q₁) ξ) t := by
  rw [← coordinateSlope_product T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ]
  exact ⟨initialPrimitive T hT (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ) t,
    (initialPrimitive_initialProductDerivative T hT Q Q₁ hd _ t).symm⟩

/-- The continuous momentum reconstruction represents the explicit
coordinate derivative of the fixed affine-terminal solution. -/
theorem coordinateSlope_ae (hTpos : 0 < T) (ξ : U) :
    (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ : ℝ → U) =ᵐ[timeMeasure T]
      coordinateVelocityPath T hT Q Q₁ c hc hQ H
        (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall
          (affineTrial T hT Q Q₁) ξ) := by
  rw [← coordinateSlope_derivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ]
  exact coordinateVelocityPath_ae T hT Q Q₁ c hc hQ H hd hTpos _
    (fixedEndpointDerivative_weak T hT Q Q₁ H c hc hQ hd K hK hH hsmall _ ξ)
    (coordinateSlope_range T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ)

section Regularity

variable (Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (hTpos : 0 < T)
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))

include hd₁ hframe in
/-- The homogeneous transverse equation of §3.4 for the constructed affine-terminal
inverse, written as a first-order system: the coordinates have derivative the velocity, and
the velocity has derivative given by the coordinate generator. -/
private theorem coordinate_equation (ξ : U) (t : Icc (0 : ℝ) T) :
    let u := fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall
      (affineTrial T hT Q Q₁) ξ
    HasDerivWithinAt (initialCoordinates T hT Q c hc hQ u)
        (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t) (Icc (0 : ℝ) T) t ∧
      HasDerivWithinAt (coordinateVelocityPath T hT Q Q₁ c hc hQ H u)
        (generator T Q Q₁ c hc hQ t (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t))
        (Icc (0 : ℝ) T) t := by
  dsimp only
  rcases hT.lt_or_eq with hTpos | hT0
  swap
  · have hs : (Icc (0 : ℝ) T).Subsingleton := by
      rw [← hT0, Icc_self]; exact subsingleton_singleton
    exact ⟨HasFDerivWithinAt.of_subsingleton hs, HasFDerivWithinAt.of_subsingleton hs⟩
  have hw := fixedEndpointDerivative_weak T hT Q Q₁ H c hc hQ hd K hK hH hsmall
    (affineTrial T hT Q Q₁) ξ
  have hr := coordinateSlope_range T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ
  exact ⟨initialCoordinates_hasDerivWithinAt T hT Q Q₁ c hc hQ H hTpos hd _ hw hr t,
    coordinateVelocityPath_hasDerivWithinAt_generator T hT Q Q₁ Q₂ c hc hQ H
      hTpos hd hd₁ hframe _ hw hr t⟩

include hd₁ hframe in
/-- The velocity of the affine-terminal solution is absolutely continuous, represents the
coordinate slope almost everywhere, and has derivative given by the generator almost
everywhere. -/
private theorem coordinateSlope_h1 (ξ : U) :
    let v := coordinateVelocityPath T hT Q Q₁ c hc hQ H
      (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall
        (affineTrial T hT Q Q₁) ξ)
    AbsolutelyContinuousOnInterval v 0 T ∧
      (coordinateSlope T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ : ℝ → U) =ᵐ[timeMeasure T] v ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (coordinateAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t) t := by
  refine coordinateSlope_h1_of_path T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ _
    (coordinateVelocityPath_continuous T hT Q Q₁ c hc hQ H _)
    (fun t ↦ (coordinate_equation T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe ξ t).2) ?_
  rcases hT.lt_or_eq with hTpos | hT0
  · exact coordinateSlope_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall hTpos ξ
  -- For `T = 0` the time measure is zero.
  have hμ : timeMeasure T = 0 := by
    unfold timeMeasure
    rw [← hT0, Icc_self]
    exact MeasureTheory.Measure.restrict_eq_zero.2 Real.volume_singleton
  exact Filter.Eventually.filter_mono (MeasureTheory.ae_eq_bot.mpr hμ).le
    Filter.eventually_bot

include hd₁ hframe hTpos in
/-- The existing bounded reconstruction is this stationary coordinate
velocity at every time. -/
theorem continuousCoordinateVelocity_eq (ξ : U) (t : Icc (0 : ℝ) T) :
    continuousCoordinateVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t =
      coordinateVelocityPath T hT Q Q₁ c hc hQ H
        (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall
          (affineTrial T hT Q Q₁) ξ) t := by
  have hreg := coordinateSlope_h1 T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe ξ
  exact reconstruction_eq_path T hTpos _ _ _ hreg.1 hreg.2.1 hreg.2.2 t

include hd₁ hframe hTpos in
/-- The continuous velocity is differentiable on `[0, T]`, with derivative given by the
coordinate generator applied to itself. -/
theorem continuousCoordinateVelocity_hasDerivWithinAt_generator (ξ : U) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (extendPath T hT (continuousCoordinateVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ))
      (generator T Q Q₁ c hc hQ t
        (continuousCoordinateVelocity T hT Q Q₁ H c hc hQ hd K hK hH hsmall ξ t))
      (Icc (0 : ℝ) T) t := by
  have hv := (coordinate_equation T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe ξ t).2
  rw [← continuousCoordinateVelocity_eq T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hTpos hd₁ hframe ξ
      t] at hv
  apply hv.congr_of_mem _ t.property
  intro s hs
  simpa only [extendPath, projIcc_of_mem hT hs] using
    continuousCoordinateVelocity_eq T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hTpos hd₁ hframe ξ
        ⟨s, hs⟩

end Regularity

end Euler.FixedEndpointStrong
