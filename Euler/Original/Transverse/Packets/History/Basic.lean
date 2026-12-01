/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
import Euler.Analysis.Cylinder.Support.Raw

public import Euler.Original.Transverse.Packets.History.Data
public import Euler.Transverse.Packets.Forcing
import Euler.Original.Analysis.Cylinder.Dirichlet.Equation
import Euler.Original.Analysis.Cylinder.Dirichlet.Regularity
import Euler.Original.Analysis.Cylinder.Dirichlet.Support
public import Euler.Transverse.Source.Normal.ResidualBounds

/-!
# The forced transverse history on packet fields

On `[0, t0]` the forcing is an admissible cylinder path. The deformation and Hessian data give
the zero-endpoint solution `ξ` of (3.27), the velocity `A = FR⊥ξ_t` of (3.28), its time
derivative and the scalar pressure. The input carries no regularity or equation for the output.

## Main definitions

* `HistoryData.coordinatePath`, `HistoryData.velocityPath`, `HistoryData.derivativePath`,
  `HistoryData.pressurePath`: the history paths in the cylinder `L²` space.
* `HistoryData.field`, `HistoryData.derivativeField`: their pointwise representatives.

## Main results

* `HistoryData.balance_ae`: the momentum balance of (3.29) holds almost everywhere.
* `HistoryData.field_tangent`: the history velocity is orthogonal to the moving normal.
* `HistoryData.field_zero_outside`: the history velocity vanishes outside the support.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.HistoryData

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.TimeLp Euler.CylinderSmoothOrbit
  Euler.CylinderAngleAverage Euler.VolterraConvolution Euler.MetricTransport
  Euler.SourceNormalResidualBounds Euler.PacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) {raw : VectorField} (G : Forcing P D raw)

/-- The forcing as a cylinder `L²` path. -/
abbrev forcingPath := includePath P D.support D.support_measurable G.path

/-- The coordinate path `ξ_t` of the zero-endpoint solve of (3.27). -/
@[expose] def coordinatePath : C(Icc (0 : ℝ) D.T,CylinderL2 P U) :=
  B.coefficients.velocityPath P (pathLp D.T D.T_pos.le (forcingPath G))

/-- The velocity path `A = FR⊥ξ_t` of (3.28). -/
@[expose] def velocityPath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ^3) :=
  B.coefficients.physicalVelocity P (forcingPath G)

/-- The time derivative of the velocity path. -/
@[expose] def derivativePath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ^3) :=
  B.coefficients.physicalDerivative P (forcingPath G)

/-- The scalar pressure path of (3.29). -/
@[expose] def pressurePath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) :=
  sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    (forcingPath G) (B.velocityPath G)

/-- The spatial translation orbit of the coordinate path is smooth. -/
theorem coordinatePath_orbit : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (B.coordinatePath G)) :=
  B.coefficients.velocityPath_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff (forcingPath G) G.path_orbit

/-- The spatial translation orbit of the velocity path is smooth. -/
theorem velocityPath_orbit : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (B.velocityPath G)) :=
  B.coefficients.physicalVelocity_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff (forcingPath G) G.path_orbit

/-- The spatial translation orbit of the time-derivative path is smooth. -/
theorem derivativePath_orbit : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (B.derivativePath G)) :=
  B.coefficients.physicalDerivative_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff (forcingPath G) G.path_orbit

/-- The spatial translation orbit of the pressure path is smooth. -/
theorem pressurePath_orbit : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (B.pressurePath G)) :=
  sourcePressure_contDiff P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    (forcingPath G) (B.velocityPath G) G.path_orbit (B.velocityPath_orbit G)

/-- The velocity path is differentiable in time on the closed interval, with the matching
derivative path. -/
theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (B.velocityPath G))
      (B.derivativePath G t) (Icc (0 : ℝ) D.T) t :=
  B.coefficients.physicalVelocity_hasDerivWithinAt P (forcingPath G) t

/-- At each time, the coordinate path is supported in the spatial support of the data. -/
theorem coordinatePath_supported (t : Icc (0 : ℝ) D.T) :
    B.coordinatePath G t ∈ Supported P U D.support D.support_measurable :=
  B.coefficients.velocityPath_supported P D.support D.support_measurable
    (forcingPath G) (fun s ↦ (G.path s).property) t

/-- At each time, the velocity path is supported in the spatial support of the data. -/
theorem velocityPath_supported (t : Icc (0 : ℝ) D.T) :
    B.velocityPath G t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  B.coefficients.physicalVelocity_supported P D.support D.support_measurable
    (forcingPath G) (fun s ↦ (G.path s).property) t

/-- The coordinate path has zero angle mean. -/
theorem coordinatePath_mean_zero (t : Icc (0 : ℝ) D.T) : average P (B.coordinatePath G t) = 0 :=
  B.coefficients.velocityPath_mean_zero P (forcingPath G) G.mean_zero t

/-- The velocity path has zero angle mean. -/
theorem velocityPath_mean_zero (t : Icc (0 : ℝ) D.T) : average P (B.velocityPath G t) = 0 :=
  B.coefficients.physicalVelocity_mean_zero P (forcingPath G) G.mean_zero t

/-- The pointwise velocity field. -/
@[expose] def field (t : Icc (0 : ℝ) D.T) : LiftDomain P → ℝ^3 :=
  pointField P (B.velocityPath G) (B.velocityPath_orbit G) t

/-- The pointwise time-derivative field. -/
@[expose] def derivativeField (t : Icc (0 : ℝ) D.T) : LiftDomain P → ℝ^3 :=
  pointField P (B.derivativePath G) (B.derivativePath_orbit G) t

/-- The pointwise velocity field is smooth. -/
theorem field_smooth (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (B.field G t) x) :=
  pointField_smooth P (B.velocityPath G) (B.velocityPath_orbit G) t x

/-- The pointwise time-derivative field is smooth. -/
theorem derivativeField_smooth (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (B.derivativeField G t) x) :=
  pointField_smooth P (B.derivativePath G) (B.derivativePath_orbit G) t x

/-- The velocity path agrees almost everywhere with the pointwise field. -/
theorem field_ae (t : Icc (0 : ℝ) D.T) :
    B.velocityPath G t =ᵐ[liftMeasure P] B.field G t :=
  pointField_ae P (B.velocityPath G) (B.velocityPath_orbit G) t

/-- The time-derivative path agrees almost everywhere with its pointwise field. -/
theorem derivativeField_ae (t : Icc (0 : ℝ) D.T) :
    B.derivativePath G t =ᵐ[liftMeasure P] B.derivativeField G t :=
  pointField_ae P (B.derivativePath G) (B.derivativePath_orbit G) t

/-- The pointwise velocity field vanishes outside the spatial support of the data. -/
theorem field_zero_outside (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) (hx : x.1 ∉ D.support) :
    B.field G t x = 0 := by
  change pointField P (B.velocityPath G) (B.velocityPath_orbit G) t x = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (B.velocityPath_supported G t) x hx

omit [CompleteSpace U] in
/-- The normal field never vanishes. -/
theorem normal_ne_zero (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : D.normal.field t x ≠ 0 := by
  intro hzero
  have hb := D.normal_lower t x
  rw [hzero,norm_zero,zero_pow (by omega : 2 ≠ 0)] at hb
  exact (not_le_of_gt D.normalLower_pos) hb

/-- The history satisfies the momentum balance `A_t + MA + m∂θπ = f` of (3.29) almost
everywhere. -/
theorem balance_ae (t : Icc (0 : ℝ) D.T) :
    ∀ᵐ x ∂liftMeasure P,
      B.derivativePath G t x+D.M.field t x.1 (B.velocityPath G t x)+
        ((⟪D.normal.field t x.1,forcingPath G t x⟫_ℝ-
          2*⟪D.normal.field t x.1,D.M.field t x.1 (B.velocityPath G t x)⟫_ℝ)/
          ‖D.normal.field t x.1‖^2) • D.normal.field t x.1 = forcingPath G t x :=
  B.coefficients.physical_balance_ae P (forcingPath G)
    (fun t x ↦ D.M.field t x) (fun t x ↦ D.normal.field t x)
    (normal_ne_zero (D := D)) D.frame_tangent D.frame_range D.frame_strain t

/-- The pointwise velocity field is orthogonal to the moving normal `m`. -/
theorem field_tangent (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ⟪D.normal.field t x.1,B.field G t x⟫_ℝ = 0 := by
  have hae : (fun y : LiftDomain P ↦ ⟪D.normal.field t y.1,B.field G t y⟫_ℝ) =ᵐ[liftMeasure P]
      (fun _ ↦ 0) := by
    filter_upwards [B.coefficients.physicalVelocity_ae P (forcingPath G) t, B.field_ae G t] with y
        hq ha
    change B.velocityPath G t y = D.frame.field t y.1 (B.coordinatePath G t y) at hq
    rw [← ha,hq]
    exact D.frame_tangent t y.1 _
  exact congrFun (Measure.eq_of_ae_eq hae
    (((D.normal.field t).continuous.comp continuous_fst).inner
      (smoothField_continuous P _ (B.field_smooth G t))) continuous_const) x

end Euler.TransversePacketProvider.HistoryData
