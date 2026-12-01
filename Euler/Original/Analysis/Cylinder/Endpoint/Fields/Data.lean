/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Time.H1.ContinuousDerivative

public import Euler.Original.Analysis.Cylinder.Dirichlet.Data
public import Euler.Original.Transverse.Fixed.Endpoint.Strong

/-!
# The affine-terminal inverse on the cylinder

The terminal coordinate `Y` is an element of cylinder L². The displacement `ξ` with `ξ(0) = 0` and
`ξ(T) = Y` is the affine lift `t Y/T` minus a zero-trace correction, constructed by the same
coercive form as the forced history inverse. This solves the homogeneous history equation with
prescribed terminal displacement (§3.4 of the paper). No spatially constant nonzero vector is
treated as L² data.

## Main definitions

* `endpointCorrection`: the zero-trace correction to the affine terminal lift
* `endpointSlope`: the coordinate velocity `ξ_t` in time L²
* `endpointDisplacement`: the displacement `ξ` with terminal value `Y`
* `endpointCoordinate`: bounded H¹ reconstruction of the stationary coordinate velocity
* `endpointAcceleration`: the acceleration `ξ_tt`, the right-hand side of the homogeneous equation
* `endpointVelocity`: the physical velocity `Q ξ_t` of the history with terminal datum `Y`
* `endpointDerivative`: the physical time derivative `Q_t ξ_t + Q ξ_tt`

## Main results

* `endpointDisplacement_initial`: the displacement vanishes at time zero
* `endpointDisplacement_terminal`: the displacement equals `Y` at time `T`
* `endpointCoordinate_eq`: the endpoint coordinate is the coordinate velocity path of the transverse
  history inverse
* `endpointCoordinate_ae`: this reconstruction has the original L² coordinate derivative as its
  almost-everywhere representative
* `endpointDisplacement_hasDerivWithinAt`: the coordinate is the derivative of the displacement
  within `[0, T]`
* `endpointCoordinate_hasDerivWithinAt`: the acceleration is the derivative of the coordinate on the
  closed time interval
* `endpointVelocity_hasDerivWithinAt`: the physical derivative is the derivative of the physical
  velocity within `[0, T]`
* `endpoint_projected_equation`: the homogeneous projected equation `Qᵀ Q ξ_tt = -2 Qᵀ Q_t ξ_t`,
  (3.28) with `f = 0`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LpCylinderTranslation
  Euler.TimeLp Euler.VolterraConvolution Euler.TimeH1FrameTransport Euler.TerminalTimePrimitive
  Euler.InitialTimePrimitive Euler.TransverseFixedEndpoint Euler.TransverseEndpointParameter
  Euler.TransverseEndpointCoordinates Euler.TransverseGramInverse Euler.TransverseForwardInverse

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (P : ℝ) [Fact (0 < P)] {T : ℝ} (D : Coefficients T U E)

/-- The zero-trace correction to the affine terminal lift. -/
@[expose] def endpointCorrection : CylinderL2 P U →L[ℝ]
    zeroTraceDerivatives (U := CylinderL2 P U) T D.time_pos.le :=
  fixedEndpointCorrection T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (affineTrial T D.time_pos.le (D.frame P) (D.frameDerivative P))

/-- The coordinate velocity `ξ_t` in time L². -/
@[expose] def endpointSlope : CylinderL2 P U →L[ℝ] TimeLp T (CylinderL2 P U) :=
  coordinateSlope T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

/-- The displacement `ξ` with terminal value `Y`. -/
@[expose] def endpointDisplacement : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  (initialPrimitive T D.time_pos.le).comp (D.endpointSlope P)

/-- Bounded H¹ reconstruction of the stationary coordinate velocity. -/
@[expose] def endpointCoordinate : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  continuousCoordinateVelocity T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

/-- The acceleration `ξ_tt`, the right-hand side of the homogeneous equation. -/
@[expose] def endpointAcceleration : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  (Euler.ContinuousTimeIntegral.multiplier
    (generator T (D.frame P) (D.frameDerivative P) D.lower D.lower_pos (D.frame_lower P))).comp
      (D.endpointCoordinate P)

/-- The physical velocity `Q ξ_t` of the history with terminal datum `Y`. -/
@[expose] def endpointVelocity : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  (Euler.ContinuousTimeIntegral.multiplier (D.frame P)).comp (D.endpointCoordinate P)

/-- The physical time derivative `Q_t ξ_t + Q ξ_tt`. -/
@[expose] def endpointDerivative : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  (Euler.ContinuousTimeIntegral.multiplier (D.frameDerivative P)).comp (D.endpointCoordinate P)+
    (Euler.ContinuousTimeIntegral.multiplier (D.frame P)).comp (D.endpointAcceleration P)

/-- The displacement vanishes at time zero. -/
theorem endpointDisplacement_initial (Y : CylinderL2 P U) :
    D.endpointDisplacement P Y ⟨0,le_rfl,D.time_pos.le⟩ = 0 :=
  initialPrimitive_initial T D.time_pos.le _

/-- The displacement equals `Y` at time `T`. -/
theorem endpointDisplacement_terminal (Y : CylinderL2 P U) :
    D.endpointDisplacement P Y ⟨T,D.time_pos.le,le_rfl⟩ = Y := by
  have hr : initialTrace T D.time_pos.le
      (D.endpointCorrection P Y : TimeLp T (CylinderL2 P U)) = 0 :=
    (D.endpointCorrection P Y).property
  change initialPrimitive T D.time_pos.le
    (constantFieldOperator T D.time_pos.le (T⁻¹ • Y)-
      (D.endpointCorrection P Y : TimeLp T (CylinderL2 P U))) _ = Y
  rw [map_sub,ContinuousMap.sub_apply,initialPrimitive_constantFieldOperator,
    initialPrimitive_eq_terminal_sub,terminalPrimitive_terminal]
  change T • (T⁻¹ • Y)-(0-initialTrace T D.time_pos.le
    (D.endpointCorrection P Y : TimeLp T (CylinderL2 P U))) = Y
  rw [hr,sub_self,sub_zero,smul_smul,mul_inv_cancel₀ D.time_pos.ne',one_smul]

/-- The endpoint coordinate is the coordinate velocity path of the transverse history inverse. -/
private theorem endpointCoordinate_eq (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    D.endpointCoordinate P Y t =
      Euler.TransverseEndpointVelocity.coordinateVelocityPath T D.time_pos.le
        (D.frame P) (D.frameDerivative P) D.lower D.lower_pos (D.frame_lower P) (D.hessian P)
        (fixedEndpointDerivative T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
          D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
          D.potential D.potential_nonneg (D.hessian_upper P) D.small
          (affineTrial T D.time_pos.le (D.frame P) (D.frameDerivative P)) Y) t :=
  Euler.FixedEndpointStrong.continuousCoordinateVelocity_eq T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) D.time_pos (D.frame_second_derivative P) (D.frame_equation P) Y t

/-- This reconstruction has the original L² coordinate derivative as its
almost-everywhere representative. -/
private theorem endpointCoordinate_ae (Y : CylinderL2 P U) :
    (D.endpointSlope P Y : ℝ → CylinderL2 P U) =ᵐ[timeMeasure T]
      extendPath T D.time_pos.le (D.endpointCoordinate P Y) := by
  have ha := Euler.FixedEndpointStrong.coordinateSlope_ae T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small D.time_pos Y
  filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t ht hmem
  change D.endpointSlope P Y t = _ at ht
  rw [ht]
  change _ = D.endpointCoordinate P Y (projIcc 0 T D.time_pos.le t)
  rw [projIcc_of_mem D.time_pos.le hmem]
  exact (D.endpointCoordinate_eq P Y ⟨t,hmem⟩).symm

/-- The coordinate is the derivative of the displacement within `[0, T]`. -/
theorem endpointDisplacement_hasDerivWithinAt (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointDisplacement P Y))
      (D.endpointCoordinate P Y t) (Icc (0 : ℝ) T) t := by
  have hd := Euler.TimeH1ContinuousDerivative.hasDerivWithinAt_of_continuous_representative
    T D.time_pos.le (D.endpointSlope P Y) (D.endpointCoordinate P Y)
    (D.endpointCoordinate_ae P Y) (initialRealPrimitive T (D.endpointSlope P Y))
    (initialRealPrimitive_absolutelyContinuous T _)
    (initialRealPrimitive_hasDerivAt_ae T _) t
  apply hd.congr_of_mem _ t.property
  intro s hs
  change initialRealPrimitive T (D.endpointSlope P Y) (projIcc 0 T D.time_pos.le s) = _
  rw [projIcc_of_mem D.time_pos.le hs]

/-- The acceleration is the derivative of the coordinate on the closed time interval. -/
theorem endpointCoordinate_hasDerivWithinAt (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointCoordinate P Y))
      (D.endpointAcceleration P Y t) (Icc (0 : ℝ) T) t :=
  Euler.FixedEndpointStrong.continuousCoordinateVelocity_hasDerivWithinAt_generator
    T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) D.time_pos (D.frame_second_derivative P) (D.frame_equation P) Y t

/-- The physical derivative is the derivative of the physical velocity within `[0, T]`. -/
theorem endpointVelocity_hasDerivWithinAt (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointVelocity P Y))
      (D.endpointDerivative P Y t) (Icc (0 : ℝ) T) t := by
  have hd := (D.frame_derivative P t).clm_apply (D.endpointCoordinate_hasDerivWithinAt P Y t)
  change HasDerivWithinAt
    (fun s ↦ extendPath (Y := CylinderL2 P U →L[ℝ] CylinderL2 P E) T D.time_pos.le (D.frame P) s
      (extendPath T D.time_pos.le (D.endpointCoordinate P Y) s))
    (D.frameDerivative P t (D.endpointCoordinate P Y t)+
      D.frame P t (D.endpointAcceleration P Y t)) (Icc (0 : ℝ) T) t
  simpa only [extendPath,projIcc_of_mem D.time_pos.le t.property] using hd

/-- The homogeneous projected equation `Qᵀ Q ξ_tt = -2 Qᵀ Q_t ξ_t`, (3.28) with `f = 0`. -/
theorem endpoint_projected_equation (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    gram (D.frame P t) (D.endpointAcceleration P Y t) =
      (D.frame P t).adjoint (-(2 : ℝ) • D.frameDerivative P t (D.endpointCoordinate P Y t)) := by
  change gram (D.frame P t) ((-2 : ℝ) • gramInverse (D.frame P t) D.lower D.lower_pos
    (D.frame_lower P t) ((D.frame P t).adjoint
      (D.frameDerivative P t (D.endpointCoordinate P Y t)))) = _
  rw [map_smul,gram_gramInverse_apply,map_smul]

end Euler.CylinderDirichlet.Coefficients
