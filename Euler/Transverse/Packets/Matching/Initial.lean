/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
public import Euler.Transverse.Packets.Provider

/-!
# Initial values of the forward field

The raw forward field takes the prescribed initial data at time zero.

## Main results

* `Euler.CylinderSmoothOrbit.pointField_zero_of_value_zero`: a path vanishing at a time has
  vanishing pointwise field there.
* `Euler.TransversePacketProvider.Forcing.coordinatePath_initial`,
  `Euler.TransversePacketProvider.Forcing.velocityPath_initial`: the initial values of the
  coordinate and velocity paths.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open Set MeasureTheory Euler.LiftedGradientSpace Euler.LpCylinderTranslation Euler.MetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- A path that vanishes at a time has vanishing pointwise field there. -/
theorem pointField_zero_of_value_zero (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (t : K) (ht : p t = 0) (x : LiftDomain P) : pointField P p hp t x = 0 := by
  have hrep := pointField_ae P p hp t
  rw [ht] at hrep
  exact congrFun (Measure.eq_of_ae_eq
    (hrep.symm.trans (Lp.coeFn_zero ℝ^3 2 (liftMeasure P)))
    (smoothField_continuous P _ (pointField_smooth P p hp t)) continuous_const) x

end Euler.CylinderSmoothOrbit

namespace Euler.TransversePacketProvider

open Set MeasureTheory Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderRectangular Euler.SourceCylinderEquation Euler.CylinderSmoothOrbit
  Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace Forcing

variable {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The coordinate path starts at the initial data. -/
theorem coordinatePath_initial : G.coordinatePath I ⟨0,le_rfl,D.T_pos.le⟩ = I.value :=
  coordinates_initial P D.support D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value

/-- The velocity path at time zero is the frame applied to the initial data. -/
theorem velocityPath_initial :
    G.velocityPath I ⟨0,le_rfl,D.T_pos.le⟩ =
      supportedOperatorMap P D.support D.support_measurable
        (D.frame.field ⟨0,le_rfl,D.T_pos.le⟩) I.value := by
  change supportedOperatorMap P D.support D.support_measurable
    (D.frame.field ⟨0,le_rfl,D.T_pos.le⟩) (G.coordinatePath I ⟨0,le_rfl,D.T_pos.le⟩) = _
  rw [G.coordinatePath_initial I]

end Forcing

end Euler.TransversePacketProvider
