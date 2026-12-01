/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Restriction

/-!
# Bounds on the restricted parent

The parent of a stage is restricted to `[0,S_n]` before the packet is built (§5.7). The restricted
state keeps the gradient and Hessian bounds (5.4), and its horizon has a bounded reciprocal.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace EulerPacketInduction.Stage

open Set Real Euler.ParentPacketFrames Euler.TimeIntervalRestriction Euler.PacketInductionScales
  Euler.PacketSourceScaleSequence Euler.PacketLowConstants Euler.PacketBaseGuardScales

variable {c B : ℝ} {S : Scales c B} {n : ℕ} (P : Stage S n)

/-- The restricted parent satisfies the gradient bound of (5.4). -/
theorem restricted_gradient_bound (t : Icc (0 : ℝ) P.restrictedParent.T) (x : ℝ^3) :
    ‖fderiv ℝ (fun y ↦ P.restrictedState.evolution.velocity (t, y)) x‖ ≤
      gradientConstant*previousShear S.J S.X n :=
  P.gradient_bound (initialInclusion P.parent.T P.nextHorizon P.nextHorizon_le t) x

/-- The restricted parent satisfies the Hessian bound of (5.4). -/
theorem restricted_hessian_bound (t : Icc (0 : ℝ) P.restrictedParent.T) (x : ℝ^3) :
    ‖fderiv ℝ (P.restrictedState.evolution.force t) x‖ ≤
      hessianConstant*previousShear S.J S.X n*olderShear S.J S.X n :=
  P.hessian_bound (initialInclusion P.parent.T P.nextHorizon P.nextHorizon_le t) x

/-- The inverse horizon of the restricted parent is bounded. -/
theorem restricted_horizon_reciprocal :
    P.restrictedParent.T⁻¹ ≤ 12/baseHorizon S.J S.X := by
  have hp := div_pos (baseHorizon_pos S.J S.one_le_J S.x_pos) (by norm_num : (0 : ℝ) < 12)
  have h := one_div_le_one_div_of_le hp P.nextHorizon_lower.le
  change P.nextHorizon⁻¹ ≤ 12/baseHorizon S.J S.X
  simpa only [one_div, inv_div] using h

end EulerPacketInduction.Stage
