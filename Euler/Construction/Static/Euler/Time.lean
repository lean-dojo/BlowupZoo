/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Static.Euler.Correction
public import Euler.Construction.Physical.ConstantGraph
public import Euler.Packets.Lifted.Coefficient
public import Euler.Analysis.Smooth.TimeField.Calculus.Precomp
public import Euler.Analysis.Smooth.TimeField.Amplitude.Scaling

/-!
# Time coefficients of the local solution

The exact lifted solution restricted to the graph `θ = 0` gives smooth time fields
`unitVelocityCoefficient` and `unitDerivativeCoefficient` on `[0, 1]`, the second being the time
derivative of the first, one-sided at both endpoints. The time rescaling by the amplitude `ε` turns
them into `velocityCoefficient` and its derivative `derivativeCoefficient` on `[0, ε]`. These are
the coefficient paths that feed the base parent flow.

## Main definitions

* `unitVelocityCoefficient`: the unit-time exact velocity restricted to the graph `θ = 0`, as a
  smooth time field on `ℝ³`
* `unitDerivativeCoefficient`: the time derivative of the unit-time velocity restricted to `θ = 0`
* `velocityCoefficient`: the rescaled velocity coefficient `t ↦ ε⁻¹ v(t/ε, ·)` on `[0, ε]`
* `derivativeCoefficient`: the rescaled time derivative `t ↦ ε⁻² ∂ₜv(t/ε, ·)` on `[0, ε]`

## Main results

* `unitCoefficient_time`: `unitDerivativeCoefficient` is the time derivative of
  `unitVelocityCoefficient` on `[0, 1]`
* `coefficient_time`: `derivativeCoefficient` is the time derivative of `velocityCoefficient` on
  `[0, ε]`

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

open Set ContinuousLinearMap EulerSmoothLimit EulerLpTranslation Euler.LiftedGradientSpace
  Euler.PacketCylinderField Euler.AllOrderDriftCorrection Euler.AllOrderCorrectionData
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (u : SmoothL2Field ℝ^3) (C R : ℝ)
  (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : u.HasJetBound C R) (hdiv : ∀ x, divergence u.field x = 0)

/-- The unit-time exact velocity restricted to the graph `θ = 0`, as a smooth time field on `ℝ³`. -/
@[expose] def unitVelocityCoefficient : SmoothTimeField (Icc (0 : ℝ) 1) ℝ^3 ℝ^3 :=
  ((correctionBudget P u C R hC hR hu hdiv).packetCoefficient P
    ((Euler.StaticCylinder.field P 1 u).smul (amplitude P C R hC hR))).precompLinear
      (ContinuousLinearMap.inl ℝ ℝ^3 ℝ)

/-- The time derivative of the unit-time velocity restricted to `θ = 0`. -/
@[expose] def unitDerivativeCoefficient : SmoothTimeField (Icc (0 : ℝ) 1) ℝ^3 ℝ^3 :=
  ((correctionBudget P u C R hC hR hu hdiv).packetDerivativeCoefficient P
    ((Field.zero P 1).smul (amplitude P C R hC hR))).precompLinear
      (ContinuousLinearMap.inl ℝ ℝ^3 ℝ)

/-- `unitDerivativeCoefficient` is the time derivative of `unitVelocityCoefficient` on `[0, 1]`. -/
private theorem unitCoefficient_time :
    SmoothTimeField.TimeDerivative 1 zero_le_one
      (unitVelocityCoefficient P u C R hC hR hu hdiv)
      (unitDerivativeCoefficient P u C R hC hR hu hdiv) :=
  ((correctionBudget P u C R hC hR hu hdiv).packetCoefficient_timeDerivative P
    ((Euler.StaticCylinder.field P 1 u).smul (amplitude P C R hC hR))
    ((Field.zero P 1).smul (amplitude P C R hC hR))
    ((Euler.StaticCylinder.field_time P 1 u zero_le_one).smul
        (amplitude P C R hC hR))).precompLinear
      (ContinuousLinearMap.inl ℝ ℝ^3 ℝ)

/-- `unitVelocityCoefficient` evaluates to the exact velocity at `(t, x)`. -/
theorem unitVelocityCoefficient_apply (t : Icc (0 : ℝ) 1) (x : ℝ^3) :
    (unitVelocityCoefficient P u C R hC hR hu hdiv).field t x =
      Euler.Constant.velocity (exactPacket P u C R hC hR hu hdiv) (t,x) := by
  have h := (correctionBudget P u C R hC hR hu hdiv).packetCoefficient_eq_corrected P
    ((Euler.StaticCylinder.field P 1 u).smul (amplitude P C R hC hR)) rfl t (x,0)
  change ((correctionBudget P u C R hC hR hu hdiv).packetCoefficient P
      ((Euler.StaticCylinder.field P 1 u).smul (amplitude P C R hC hR))).field t (x,0) =
    ((correctionBudget P u C R hC hR hu hdiv).correctedFieldTower P).pointField
      (projIcc 0 1 zero_le_one t) (coveringMap P (x,0))
  rw [projIcc_of_mem zero_le_one t.property]
  exact h

/-- The rescaled velocity coefficient `t ↦ ε⁻¹ v(t/ε, ·)` on `[0, ε]`. -/
@[expose] def velocityCoefficient : SmoothTimeField (Icc (0 : ℝ) (amplitude P C R hC hR)) ℝ^3 ℝ^3 :=
  Euler.TimeRescaling.coefficient (amplitude P C R hC hR) (amplitude_pos P C R hC hR)
    (unitVelocityCoefficient P u C R hC hR hu hdiv)

/-- The rescaled time derivative `t ↦ ε⁻² ∂ₜv(t/ε, ·)` on `[0, ε]`. -/
@[expose]
def derivativeCoefficient : SmoothTimeField (Icc (0 : ℝ) (amplitude P C R hC hR)) ℝ^3 ℝ^3 :=
  Euler.TimeRescaling.derivativeCoefficient (amplitude P C R hC hR) (amplitude_pos P C R hC hR)
    (unitDerivativeCoefficient P u C R hC hR hu hdiv)

/-- `derivativeCoefficient` is the time derivative of `velocityCoefficient` on `[0, ε]`. -/
theorem coefficient_time :
    SmoothTimeField.TimeDerivative (amplitude P C R hC hR) (amplitude_pos P C R hC hR).le
      (velocityCoefficient P u C R hC hR hu hdiv) (derivativeCoefficient P u C R hC hR hu hdiv) :=
  Euler.TimeRescaling.coefficient_time (amplitude P C R hC hR) (amplitude_pos P C R hC hR)
    _ _ (unitCoefficient_time P u C R hC hR hu hdiv)

end Euler.Static
