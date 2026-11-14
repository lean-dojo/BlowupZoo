/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Static.Euler.Solution
import Euler.Correction.Small.Parity

/-!
# Odd data give odd local velocities

If the datum `u` is odd, the scaled static field satisfies the parity hypotheses of the small-data
correction. Uniqueness of the correction then makes the exact lifted velocity odd under the cylinder
reflection, and the rescaled local velocity is odd in `x`. The origin is therefore a fixed point of
the base flow, as used in §5.6.

## Main results

* `symmetry`: parity data of the scaled static field of an odd datum
* `exactPacket_odd`: the exact lifted velocity is odd under the cylinder reflection
* `unit_velocity_odd`: the unit-time exact velocity is odd in `x`
* `localVelocity_odd`: the local velocity is odd in `x`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.Static

open Set ContinuousLinearMap EulerSmoothLimit EulerLpTranslation Euler.LiftedGradientSpace
  Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection Euler.CorrectionAssembly
  Euler.MetricTransport

variable (P : ℝ) [Fact (0 < P)] (u : SmoothL2Field ℝ^3) (C R : ℝ)
  (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : u.HasJetBound C R) (hdiv : ∀ x, divergence u.field x = 0)
  (hodd : ∀ x, u.field (-x) = -u.field x)

include hodd

/-- Parity data of the scaled static field of an odd datum. -/
private theorem symmetry : ParityData P (inputData P u C R hC hR) :=
  Euler.SmallCorrection.parityData (Euler.StaticCylinder.field P 1 u)
    (fun _ x _ ↦ hodd x) (amplitude P C R hC hR)

/-- The exact lifted velocity is odd under the cylinder reflection. -/
private theorem exactPacket_odd (t : Icc (0 : ℝ) 1) :
    -Euler.CylinderReflection.reflection P ((exactPacket P u C R hC hR hu hdiv).velocity.field t) =
      (exactPacket P u C R hC hR hu hdiv).velocity.field t :=
  exactPacketOfResidual_velocity_odd P (correctionBudget P u C R hC hR hu hdiv)
    _ (symmetry P u C R hC hR hodd) t

/-- The unit-time exact velocity is odd in `x`. -/
private theorem unit_velocity_odd (t : ℝ) (x : ℝ^3) :
    Euler.Constant.velocity (exactPacket P u C R hC hR hu hdiv) (t,-x) =
      -Euler.Constant.velocity (exactPacket P u C R hC hR hu hdiv) (t,x) := by
  let s := projIcc 0 1 zero_le_one t
  have h := continuous_representative_odd P
    ((exactPacket P u C R hC hR hu hdiv).velocity.field s)
    ((exactPacket P u C R hC hR hu hdiv).velocity.pointField s)
    (exactPacket_odd P u C R hC hR hu hdiv hodd s)
    (smoothField_continuous P _ ((exactPacket P u C R hC hR hu hdiv).velocity.pointField_smooth s))
    ((exactPacket P u C R hC hR hu hdiv).velocity.pointField_ae s) (x,(0 : AddCircle P))
  simpa only [Prod.neg_mk,neg_zero,Euler.Constant.velocity,ExactLiftedPacket.rawVelocity,
    FieldTower.rawField,coveringMap,AddCircle.coe_zero] using h

/-- The local velocity is odd in `x`. -/
theorem localVelocity_odd (t : ℝ) (x : ℝ^3) :
    localVelocity P u C R hC hR hu hdiv (t,-x)= -localVelocity P u C R hC hR hu hdiv (t,x) := by
  unfold localVelocity Euler.TimeRescaling.velocity
  rw [Euler.TimeRescaling.coordinates_apply,Euler.TimeRescaling.coordinates_apply,
    unit_velocity_odd P u C R hC hR hu hdiv hodd,smul_neg]

end Euler.Static
