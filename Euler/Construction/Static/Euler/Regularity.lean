/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Static.Euler.Time
public import Euler.Construction.Static.Euler.Solution

/-!
# The velocity coefficient is the local velocity

The rescaled coefficient path `velocityCoefficient` agrees pointwise with the local Euler velocity
`localVelocity`. Downstream, this identifies the time derivative of the local velocity, including
the one-sided derivatives at `t = 0` and `t = ε`, with `derivativeCoefficient`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.Static

open Set ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (u : SmoothL2Field ℝ^3) (C R : ℝ)
  (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : u.HasJetBound C R) (hdiv : ∀ x, divergence u.field x = 0)

/-- The velocity coefficient evaluates to the local velocity at `(t, x)`. -/
theorem velocityCoefficient_apply (t : Icc (0 : ℝ) (amplitude P C R hC hR)) (x : ℝ^3) :
    (velocityCoefficient P u C R hC hR hu hdiv).field t x =
      localVelocity P u C R hC hR hu hdiv (t,x) := by
  change (amplitude P C R hC hR)⁻¹ •
    (unitVelocityCoefficient P u C R hC hR hu hdiv).field
      (Euler.TimeRescaling.timeMap (amplitude P C R hC hR) (amplitude_pos P C R hC hR) t) x = _
  rw [unitVelocityCoefficient_apply]
  change (amplitude P C R hC hR)⁻¹ • Euler.Constant.velocity
      (exactPacket P u C R hC hR hu hdiv) ((t : ℝ)/amplitude P C R hC hR,x) =
    (amplitude P C R hC hR)⁻¹ • Euler.Constant.velocity
      (exactPacket P u C R hC hR hu hdiv) ((amplitude P C R hC hR)⁻¹*(t : ℝ),x)
  rw [div_eq_mul_inv,mul_comm (t : ℝ)]

end Euler.Static
