/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Primary.Matching
public import Euler.Original.Transverse.Packets.Joined.Support

/-!
# The primary on the full interval

Only the history interval uses the coercive endpoint solve. The forward interval starts from the
coordinate trace at `t0`, and gluing preserves the time derivative and the smooth translation
orbit.

## Main definitions

* `Euler.TransversePacketPrimary.velocityPath`, `Euler.TransversePacketPrimary.derivativePath`,
  `Euler.TransversePacketPrimary.pressurePath`: the primary paths on the full interval.

## Main results

* `Euler.TransversePacketPrimary.velocityPath_time`: the velocity is differentiable in time.
* `Euler.TransversePacketPrimary.velocityPath_supported`,
  `Euler.TransversePacketPrimary.velocityPath_mean_zero`: support and zero mean.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketPrimary

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.ElapsedTimePathGluing Euler.VolterraConvolution
  Euler.TransversePacketProvider Euler.CylinderAngleAverage Euler.SourceNormalResidualBounds
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

/-- The primary velocity path. -/
@[expose] def velocityPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  join D.T τ hτ.le hτT.le (pastVelocity τ hτ hτT B Y) (futureVelocity τ hτ hτT B Y)
    (velocity_match τ hτ hτT B Y)

/-- The primary time-derivative path. -/
@[expose] def derivativePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  join D.T τ hτ.le hτT.le (pastDerivative τ hτ hτT B Y) (futureDerivative τ hτ hτT B Y)
    (derivative_match τ hτ hτT B Y)

/-- The primary pressure path. -/
@[expose] def pressurePath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) :=
  sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    0 (velocityPath τ hτ hτT B Y)

/-- The spatial translation orbit of the velocity path is smooth. -/
theorem velocityPath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (velocityPath τ hτ hτT B Y)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y)
    (pastVelocity_orbit τ hτ hτT B Y) (futureVelocity_orbit τ hτ hτT B Y)

/-- The spatial translation orbit of the time-derivative path is smooth. -/
theorem derivativePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (derivativePath τ hτ hτT B Y)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B Y)
    (pastDerivative_orbit τ hτ hτT B Y) (futureDerivative_orbit τ hτ hτT B Y)

/-- The spatial translation orbit of the pressure path is smooth. -/
theorem pressurePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (pressurePath τ hτ hτT B Y)) :=
  sourcePressure_contDiff P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    0 (velocityPath τ hτ hτT B Y) (by simpa only [map_zero] using (contDiff_const :
      ContDiff ℝ ∞ (fun _ : LiftTangent ↦ (0 : C(Icc (0 : ℝ) D.T,LiftL2 P)))))
    (velocityPath_orbit τ hτ hτT B Y)

/-- On the history interval `[0, τ]`, the velocity path agrees with its history-interval value. -/
theorem velocityPath_left (t : Icc (0 : ℝ) τ) :
    velocityPath τ hτ hτT B Y ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastVelocity τ hτ hτT B Y t :=
  join_left D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y) t

/-- On the history interval `[0, τ]`, the time-derivative path agrees with its history-interval
value. -/
theorem derivativePath_left (t : Icc (0 : ℝ) τ) :
    derivativePath τ hτ hτT B Y ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastDerivative τ hτ hτT B Y t :=
  join_left D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B Y) t

/-- On the forward interval `[τ, T]`, the velocity path agrees with its forward-interval value. -/
theorem velocityPath_right (t : Icc τ D.T) :
    velocityPath τ hτ hτT B Y ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futureVelocity τ hτ hτT B Y
        ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y) t

/-- On the forward interval `[τ, T]`, the time-derivative path agrees with its forward-interval
value. -/
theorem derivativePath_right (t : Icc τ D.T) :
    derivativePath τ hτ hτT B Y ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futureDerivative τ hτ hτT B Y
        ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B Y) t

/-- The velocity path is differentiable in time on the closed interval, with the matching
derivative path. -/
theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (velocityPath τ hτ hτT B Y))
      (derivativePath τ hτ hτT B Y t) (Icc (0 : ℝ) D.T) t :=
  join_hasDerivWithinAt D.T τ hτ.le hτT.le
    (pastVelocity τ hτ hτT B Y) (futureVelocity τ hτ hτT B Y) (velocity_match τ hτ hτT B Y)
    (pastDerivative τ hτ hτT B Y) (futureDerivative τ hτ hτT B Y) (derivative_match τ hτ hτT B Y)
    (pastVelocity_time τ hτ hτT B Y) (futureVelocity_time τ hτ hτT B Y) t

/-- At each time, the velocity path is supported in the spatial support of the data. -/
theorem velocityPath_supported (t : Icc (0 : ℝ) D.T) :
    velocityPath τ hτ hτT B Y t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y) _
    (Euler.TransversePacketEndpoint.velocityPath_supported B (endpointData τ hτ hτT Y))
    (fun s ↦
          ((zeroForcing (D.tail τ hτ.le hτT)).velocityPath
                (forwardInitial τ hτ hτT B Y) s).property) t

/-- The velocity path has zero angle mean. -/
theorem velocityPath_mean_zero (t : Icc (0 : ℝ) D.T) :
    average P (velocityPath τ hτ hτT B Y t) = 0 := by
  apply join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B Y)
    {u | average P u = 0} _ _ t
  · exact Euler.TransversePacketEndpoint.velocityPath_mean_zero B (endpointData τ hτ hτT Y)
  · intro s
    exact Euler.SourceCylinderEquation.velocity_average_zero P D.support D.support_measurable
      (D.T-τ) (sub_pos.mpr hτT).le (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
      (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos
          (D.tail τ hτ.le hτT).frame_lower
      (zeroForcing (D.tail τ hτ.le hτT)).path (forwardInitial τ hτ hτT B Y).value
      (zeroForcing (D.tail τ hτ.le hτT)).mean_zero (forwardInitial τ hτ hτT B Y).mean_zero s

end Euler.TransversePacketPrimary
