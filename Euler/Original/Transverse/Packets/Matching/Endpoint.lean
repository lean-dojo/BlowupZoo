/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.History.Basic
public import Euler.Original.Analysis.Cylinder.Endpoint.Fields.Equation
import Euler.Original.Analysis.Cylinder.Endpoint.Regularity
import Euler.Original.Analysis.Cylinder.Endpoint.Support

/-!
# History with prescribed terminal displacement

The history has prescribed compact terminal displacement `ξ(t0) = ξ_T`, handled by the
split `ξ = ξ_0 + tξ_T/t0` after Lemma 3.2. The terminal datum is an `L²` field of
reference-plane coordinates (`InitialData.value`), passed to the affine-endpoint inverse.

## Main definitions

* `Euler.TransversePacketEndpoint.coordinatePath`, `Euler.TransversePacketEndpoint.velocityPath`,
  `Euler.TransversePacketEndpoint.derivativePath`: the history paths with prescribed terminal
  displacement.
* `Euler.TransversePacketEndpoint.terminalInitial`: the terminal coordinate as forward initial
  data.

## Main results

* `Euler.TransversePacketEndpoint.velocityPath_time`: the velocity is differentiable in time.
* `Euler.TransversePacketEndpoint.balance_ae`: the homogeneous momentum balance holds almost
  everywhere.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransversePacketEndpoint

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.CylinderAngleAverage
  Euler.VolterraConvolution Euler.TransversePacketProvider
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) (Y : InitialData P D)

/-- The coordinate path `ξ_t` of the history with terminal displacement `Y`. -/
@[expose] def coordinatePath : C(Icc (0 : ℝ) D.T,CylinderL2 P U) :=
  B.coefficients.endpointCoordinate P (Y.value : CylinderL2 P U)

/-- The velocity path `A = FR⊥ξ_t` of the history with terminal displacement `Y`. -/
@[expose] def velocityPath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ^3) :=
  B.coefficients.endpointVelocity P (Y.value : CylinderL2 P U)

/-- The time derivative of the velocity path. -/
@[expose] def derivativePath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ^3) :=
  B.coefficients.endpointDerivative P (Y.value : CylinderL2 P U)

/-- The spatial translation orbit of the coordinate path is smooth. -/
theorem coordinatePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (coordinatePath B Y)) :=
  B.coefficients.endpointCoordinate_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff Y.value Y.orbit

/-- The spatial translation orbit of the velocity path is smooth. -/
theorem velocityPath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (velocityPath B Y)) :=
  B.coefficients.endpointVelocity_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff Y.value Y.orbit

/-- The spatial translation orbit of the time-derivative path is smooth. -/
theorem derivativePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (derivativePath B Y)) :=
  B.coefficients.endpointDerivative_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff Y.value Y.orbit

/-- The velocity path is differentiable in time on the closed interval, with the matching
derivative path. -/
theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (velocityPath B Y))
      (derivativePath B Y t) (Icc (0 : ℝ) D.T) t :=
  B.coefficients.endpointVelocity_hasDerivWithinAt P Y.value t

/-- At each time, the coordinate path is supported in the spatial support of the data. -/
private theorem coordinatePath_supported (t : Icc (0 : ℝ) D.T) :
    coordinatePath B Y t ∈ Supported P U D.support D.support_measurable :=
  B.coefficients.endpointCoordinate_supported P D.support D.support_measurable
    Y.value Y.value.property t

/-- At each time, the velocity path is supported in the spatial support of the data. -/
theorem velocityPath_supported (t : Icc (0 : ℝ) D.T) :
    velocityPath B Y t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  B.coefficients.endpointVelocity_supported P D.support D.support_measurable
    Y.value Y.value.property t

/-- The coordinate path has zero angle mean. -/
private theorem coordinatePath_mean_zero (t : Icc (0 : ℝ) D.T) :
    average P (coordinatePath B Y t) = 0 :=
  B.coefficients.endpointCoordinate_mean_zero P Y.value Y.mean_zero t

/-- The velocity path has zero angle mean. -/
theorem velocityPath_mean_zero (t : Icc (0 : ℝ) D.T) :
    average P (velocityPath B Y t) = 0 :=
  B.coefficients.endpointVelocity_mean_zero P Y.value Y.mean_zero t

/-- The terminal data as initial data of the forward problem. -/
@[expose] def terminalInitial : InitialData P D where
  value := ⟨coordinatePath B Y ⟨D.T,D.T_pos.le,le_rfl⟩,
    by exact coordinatePath_supported B Y _⟩
  orbit := (ContinuousMap.evalCLM ℝ ⟨D.T,D.T_pos.le,le_rfl⟩ :
    C(Icc (0 : ℝ) D.T,CylinderL2 P U) →L[ℝ] CylinderL2 P U).contDiff.comp
      (coordinatePath_orbit B Y)
  mean_zero := by exact coordinatePath_mean_zero B Y _

/-- The velocity path agrees almost everywhere with the frame applied to the coordinate path. -/
theorem velocityPath_ae (t : Icc (0 : ℝ) D.T) :
    velocityPath B Y t =ᵐ[liftMeasure P] fun x ↦ D.frame.field t x.1 (coordinatePath B Y t x) :=
  B.coefficients.endpointVelocity_ae P Y.value t

/-- The history with terminal displacement satisfies the homogeneous momentum balance almost
everywhere. -/
theorem balance_ae (t : Icc (0 : ℝ) D.T) :
    ∀ᵐ x ∂liftMeasure P,
      derivativePath B Y t x+D.M.field t x.1 (velocityPath B Y t x)+
        (-(2*⟪D.normal.field t x.1,D.M.field t x.1 (velocityPath B Y t x)⟫_ℝ)/
          ‖D.normal.field t x.1‖^2) • D.normal.field t x.1 = 0 :=
  B.coefficients.endpoint_physical_balance_ae P Y.value
    (fun t x ↦ D.M.field t x) (fun t x ↦ D.normal.field t x)
    (HistoryData.normal_ne_zero (D := D)) D.frame_tangent D.frame_range D.frame_strain t

end Euler.TransversePacketEndpoint
