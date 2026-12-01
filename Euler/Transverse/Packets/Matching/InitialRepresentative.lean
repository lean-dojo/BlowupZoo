/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
public import Euler.Transverse.Packets.Matching.Initial
import Euler.Transverse.Packets.Data.CylinderFields

/-!
# Continuous initial representatives

The raw forward field at time zero is the frame applied to the continuous representative of the
initial coordinates.

## Main results

* `Euler.TransversePacketProvider.Forcing.vector_initial_of_representative`: the initial velocity
  from a continuous representative of the initial data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.Forcing

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderRectangular Euler.CylinderSmoothOrbit Euler.MetricTransport
  Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- At time zero the velocity is the frame applied to a continuous representative of the initial
data. -/
theorem vector_initial_of_representative (f : LiftDomain P → U) (hf : Continuous f)
    (hrep : (I.value : CylinderL2 P U) =ᵐ[liftMeasure P] f) (y : ℝ^3) (θ : ℝ) :
    G.vector I (0,(y,θ)) = D.frame.field ⟨0,le_rfl,D.T_pos.le⟩ y (f (y,(θ : AddCircle P))) := by
  let t0 : Icc (0 : ℝ) D.T := ⟨0,le_rfl,D.T_pos.le⟩
  have he : G.fullVelocityPath I t0 =
      fullOperatorMap P (D.frame.field t0) (I.value : CylinderL2 P U) :=
    congrArg Subtype.val (G.velocityPath_initial I)
  have hp := pointField_ae P (G.fullVelocityPath I) (G.velocityPath_orbit I) t0
  rw [he] at hp
  have hae : pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I) t0 =ᵐ[liftMeasure P]
      fun x ↦ D.frame.field t0 x.1 (f x) := by
    filter_upwards [hp,Euler.LpOperatorField.full_ae (liftMeasure P)
      (fieldLift P (D.frame.field t0)) (I.value : CylinderL2 P U),hrep] with x hx hm hf
    exact hx.symm.trans (hm.trans (congrArg (D.frame.field t0 x.1) hf))
  have hpoint : pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I) t0 =
      fun x ↦ D.frame.field t0 x.1 (f x) :=
    Measure.eq_of_ae_eq hae
      (smoothField_continuous P _ (pointField_smooth P _ _ t0))
      (((D.frame.field t0).continuous.comp continuous_fst).clm_apply hf)
  calc
    _ = pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I) t0 (y,(θ : AddCircle P)) :=
      (G.vectorField I).raw_eq t0 y θ
    _ = _ := congrFun hpoint (y,(θ : AddCircle P))

end Euler.TransversePacketProvider.Forcing
