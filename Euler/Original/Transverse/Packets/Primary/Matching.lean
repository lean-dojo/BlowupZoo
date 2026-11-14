/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Matching.Endpoint
public import Euler.Original.Transverse.Packets.Matching.Trace
import Euler.Transverse.Packets.Matching.Initial
import Euler.Transverse.Packets.Data.CylinderFields

/-!
# Matching of the primary at the junction

The primary history has the prescribed terminal displacement. Its coordinate velocity at `t0` is
the initial value of the homogeneous forward solve, and the velocity and its time derivative
both match at `t0`.

## Main definitions

* `Euler.TransversePacketPrimary.zeroForcing`: the zero forcing.
* `Euler.TransversePacketPrimary.endpointData`, `Euler.TransversePacketPrimary.forwardInitial`:
  the terminal data of the history and the initial data of the forward solve.
* `Euler.TransversePacketPrimary.pastVelocity`, `Euler.TransversePacketPrimary.futureVelocity`:
  the velocity on the two intervals, with the time derivatives.

## Main results

* `Euler.TransversePacketPrimary.velocity_match`, `Euler.TransversePacketPrimary.derivative_match`:
  the velocity and its time derivative agree at the junction.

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

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.LpCylinderRectangular
  Euler.CylinderSmoothOrbit Euler.PacketProfileRecursion Euler.TransversePacketProvider
  Euler.VolterraConvolution
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The zero forcing. -/
@[expose] def zeroForcing (D : Data U) : Forcing P D (0 : VectorField) where
  path := 0
  path_orbit := by
    simpa only [map_zero] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : LiftTangent ↦ (0 : C(Icc (0 : ℝ) D.T,LiftL2 P))))
  raw_eq t x θ := by
    exact (pointField_zero_of_value_zero P _ _ t (by simp) (x,(θ : AddCircle P))).symm
  mean_zero _ := map_zero _

variable {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

/-- The terminal data `Y`, as endpoint data of the history problem. -/
@[expose] def endpointData : InitialData P (D.initial τ hτ hτT.le) where
  value := Y.value
  orbit := Y.orbit
  mean_zero := Y.mean_zero

/-- The forward initial data, the terminal coordinate of the endpoint history. -/
@[expose] def forwardInitial : InitialData P (D.tail τ hτ.le hτT) where
  value := (Euler.TransversePacketEndpoint.terminalInitial B (endpointData τ hτ hτT Y)).value
  orbit := (Euler.TransversePacketEndpoint.terminalInitial B (endpointData τ hτ hτT Y)).orbit
  mean_zero :=
      (Euler.TransversePacketEndpoint.terminalInitial B (endpointData τ hτ hτT Y)).mean_zero

/-- The history-interval velocity. -/
@[expose] def pastVelocity : C(Icc (0 : ℝ) τ,LiftL2 P) :=
  Euler.TransversePacketEndpoint.velocityPath B (endpointData τ hτ hτT Y)

/-- The history-interval time derivative. -/
@[expose] def pastDerivative : C(Icc (0 : ℝ) τ,LiftL2 P) :=
  Euler.TransversePacketEndpoint.derivativePath B (endpointData τ hτ hτT Y)

/-- The forward-interval velocity. -/
@[expose] def futureVelocity : C(Icc (0 : ℝ) (D.T-τ),LiftL2 P) :=
  includePath P D.support D.support_measurable
    ((zeroForcing (D.tail τ hτ.le hτT)).velocityPath (forwardInitial τ hτ hτT B Y))

/-- The forward-interval time derivative. -/
@[expose] def futureDerivative : C(Icc (0 : ℝ) (D.T-τ),LiftL2 P) :=
  includePath P D.support D.support_measurable
    ((zeroForcing (D.tail τ hτ.le hτT)).derivativePath (forwardInitial τ hτ hτT B Y))

/-- The spatial translation orbit of the history-interval velocity is smooth. -/
theorem pastVelocity_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (pastVelocity τ hτ hτT B Y)) :=
  Euler.TransversePacketEndpoint.velocityPath_orbit B (endpointData τ hτ hτT Y)

/-- The spatial translation orbit of the history-interval time derivative is smooth. -/
theorem pastDerivative_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (pastDerivative τ hτ hτT B Y)) :=
  Euler.TransversePacketEndpoint.derivativePath_orbit B (endpointData τ hτ hτT Y)

/-- The spatial translation orbit of the forward-interval velocity is smooth. -/
theorem futureVelocity_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (futureVelocity τ hτ hτT B Y)) :=
  (zeroForcing (D.tail τ hτ.le hτT)).velocityPath_orbit (forwardInitial τ hτ hτT B Y)

/-- The spatial translation orbit of the forward-interval time derivative is smooth. -/
theorem futureDerivative_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (futureDerivative τ hτ hτT B Y)) :=
  (zeroForcing (D.tail τ hτ.le hτT)).derivativePath_orbit (forwardInitial τ hτ hτT B Y)

/-- The history and forward velocities agree at the junction. -/
theorem velocity_match : pastVelocity τ hτ hτT B Y ⟨τ,hτ.le,le_rfl⟩ =
    futureVelocity τ hτ hτT B Y ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let th : Icc (0 : ℝ) τ := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩
  have hQ : (D.initial τ hτ hτT.le).frame.field th = (D.tail τ hτ.le hτT).frame.field tf := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    change D.F.field ⟨τ,hτ.le,hτT.le⟩ x (D.R v : ℝ^3) =
      D.F.field ⟨τ+0,by linarith,by linarith⟩ x (D.R v : ℝ^3)
    simp only [add_zero]
  change fullOperatorMap P ((D.initial τ hτ hτT.le).frame.field th)
    (Euler.TransversePacketEndpoint.coordinatePath B (endpointData τ hτ hτT Y) th) =
      fullOperatorMap P ((D.tail τ hτ.le hτT).frame.field tf)
        (((zeroForcing (D.tail τ hτ.le hτT)).coordinatePath (forwardInitial τ hτ hτT B Y) tf) :
          CylinderL2 P U)
  dsimp only [tf]
  erw [Forcing.coordinatePath_initial,hQ]
  rfl

/-- The history part satisfies the homogeneous momentum balance almost everywhere. -/
theorem past_balance_ae (t : Icc (0 : ℝ) τ) :
    ∀ᵐ x ∂liftMeasure P,
      pastDerivative τ hτ hτT B Y t x+
        (D.initial τ hτ hτT.le).M.field t x.1 (pastVelocity τ hτ hτT B Y t x)+
        (-(2*⟪(D.initial τ hτ hτT.le).normal.field t x.1,
          (D.initial τ hτ hτT.le).M.field t x.1 (pastVelocity τ hτ hτT B Y t x)⟫_ℝ)/
          ‖(D.initial τ hτ hτT.le).normal.field t x.1‖^2) •
            (D.initial τ hτ hτT.le).normal.field t x.1 = 0 := by
  have h := Euler.TransversePacketEndpoint.balance_ae B (endpointData τ hτ hτT Y) t
  -- Compare pointwise without expanding the endpoint path operators.
  filter_upwards [h] with x hx
  dsimp only [pastVelocity, pastDerivative]
  convert! hx using 2

/-- The forward part satisfies the homogeneous momentum balance almost everywhere. -/
theorem future_balance_ae (t : Icc (0 : ℝ) (D.T - τ)) :
    ∀ᵐ x ∂liftMeasure P,
      futureDerivative τ hτ hτT B Y t x+
        (D.tail τ hτ.le hτT).M.field t x.1 (futureVelocity τ hτ hτT B Y t x)+
        (-(2*⟪(D.tail τ hτ.le hτT).normal.field t x.1,
          (D.tail τ hτ.le hτT).M.field t x.1 (futureVelocity τ hτ hτT B Y t x)⟫_ℝ)/
          ‖(D.tail τ hτ.le hτT).normal.field t x.1‖^2) •
            (D.tail τ hτ.le hτT).normal.field t x.1 = 0 := by
  let Df := D.tail τ hτ.le hτT
  have hh := Euler.SourceCylinderEquation.velocity_balance_ae P D.support D.support_measurable
    Df.T Df.T_pos.le Df.frame Df.frameDerivative Df.frameLower Df.frameLower_pos Df.frame_lower
    (zeroForcing Df).path (forwardInitial τ hτ hτT B Y).value
    (fun t x ↦ Df.M.field t x) (fun t x ↦ Df.normal.field t x)
    (HistoryData.normal_ne_zero (D := Df)) Df.frame_tangent Df.frame_range Df.frame_strain t
  filter_upwards [hh,Lp.coeFn_zero ℝ^3 2 (liftMeasure P)] with x hx hz
  change futureDerivative τ hτ hτT B Y t x+Df.M.field t x.1 (futureVelocity τ hτ hτT B Y t x)+
    ((⟪Df.normal.field t x.1,(0 : LiftL2 P) x⟫_ℝ-
      2*⟪Df.normal.field t x.1,Df.M.field t x.1 (futureVelocity τ hτ hτT B Y t x)⟫_ℝ)/
      ‖Df.normal.field t x.1‖^2) • Df.normal.field t x.1 = (0 : LiftL2 P) x at hx
  simpa only [hz,Pi.zero_apply,inner_zero_right,zero_sub] using hx

/-- The history and forward time derivatives agree at the junction. -/
theorem derivative_match : pastDerivative τ hτ hτT B Y ⟨τ,hτ.le,le_rfl⟩ =
    futureDerivative τ hτ hτT B Y ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let th : Icc (0 : ℝ) τ := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩
  have hM : (D.initial τ hτ hτT.le).M.field th = (D.tail τ hτ.le hτT).M.field tf :=
    Euler.TransversePacketJoin.source_coefficient_match τ hτ hτT D.M
  have hm : (D.initial τ hτ hτT.le).normal.field th = (D.tail τ hτ.le hτT).normal.field tf :=
    Euler.TransversePacketJoin.normal_match τ hτ hτT
  have hh := past_balance_ae τ hτ hτT B Y th
  rw [hM,hm,velocity_match τ hτ hτT B Y] at hh
  apply Lp.ext
  filter_upwards [hh,future_balance_ae τ hτ hτT B Y tf] with x hx hy
  exact add_right_cancel (add_right_cancel (hx.trans hy.symm))

/-- The history-interval velocity is differentiable in time on the closed interval, with the
matching derivative path. -/
theorem pastVelocity_time (t : Icc (0 : ℝ) τ) :
    HasDerivWithinAt (extendPath τ hτ.le (pastVelocity τ hτ hτT B Y))
      (pastDerivative τ hτ hτT B Y t) (Icc (0 : ℝ) τ) t := by
  have h := Euler.TransversePacketEndpoint.velocityPath_time B (endpointData τ hτ hτT Y) t
  convert! h using 2

/-- The forward-interval velocity is differentiable in time on the closed interval, with the
matching derivative path. -/
theorem futureVelocity_time (t : Icc (0 : ℝ) (D.T - τ)) :
    HasDerivWithinAt (extendPath (D.T-τ) (sub_pos.mpr hτT).le (futureVelocity τ hτ hτT B Y))
      (futureDerivative τ hτ hτT B Y t) (Icc (0 : ℝ) (D.T-τ)) t :=
  (zeroForcing (D.tail τ hτ.le hτT)).vectorField_time (forwardInitial τ hτ hτT B Y) t

end Euler.TransversePacketPrimary
