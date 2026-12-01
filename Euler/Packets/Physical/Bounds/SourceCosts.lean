/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Pressure.Fast.Bounds
public import Euler.Packets.Finite.Bounds.CoarseBounds
public import Euler.Packets.Terminal.Datum

/-!
# Source cost constants for the physical packet estimates

The inverse-frequency errors in the source shear and the pressure Hessian of a finite packet
(Section 4, the amplification estimate of Proposition 4.1) are controlled by explicit
constants that depend only on the packet radius `R`, the time-profile bound `H0`, and the
frame constants of the parent flow. Both the forward packets (zero history) and the
initialized packets (history of length `τ`) use the same constants.
`initializedRemainderDerivativeCost` bounds the physical derivative of the finite
remainder, `initializedGlobalShearCost` bounds the shear error, and
`initializedPressureHessianCost` bounds the Hessian error of the pressure.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4: Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Euler.PacketCylinderField Euler.CylinderSobolevSpace Euler.CylinderCoordinates
  Euler.PacketGraphHessian Euler.PacketPhysicalGevrey

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The constant `8‖Φ⁻¹‖·C_S·R·(G₂(R,H0)+2)` bounding `k` times the physical derivative of
the finite remainder; it contains no packet frequency and no derivative of the inverse flow. -/
@[expose] def initializedRemainderDerivativeCost (R H0 : ℝ) : ℝ :=
  8*‖coordinateEquiv.symm.toContinuousLinearMap‖*sobolevEmbeddingConstant period 3*
    R*(fixedVelocityGradeCost R H0 2+2)

/-- The shear cost: the Sobolev embedding of the grade-one primary bound plus the
remainder derivative cost, each times the source constant `C`. -/
@[expose] def initializedGlobalShearCost (R H0 C : ℝ) : ℝ :=
  ‖coordinateEquiv.symm.toContinuousLinearMap‖*
      (sobolevEmbeddingConstant period 3*fixedVelocityGradeCost R H0 1*(4*R))*C +
    |initializedRemainderDerivativeCost R H0| *C

/-- The constant bounding `k` times the difference between the pressure Hessian of the finite
packet and its primary normal tensor: the fast Hessian error at radius `4R` plus the
physical-frame loss `9·C·P(Rc,C,4R)·C_S·(G₂(R,H0)+2)`. -/
@[expose]
def initializedPressureHessianCost {D : Euler.TransversePacketProvider.Data U} {q : ℕ} {R₀ : ℝ}
    (NB : Euler.TransversePacketJoin.NormalBudget D q R₀) (R H0 Rc C : ℝ) : ℝ :=
  fastHessianCost (P := period) NB (4*R) (fixedVelocityGradeCost R H0 1)+
    9*C*physicalFixedCost D Rc C (4*R) 1*sobolevEmbeddingConstant period 3*
      (fixedVelocityGradeCost R H0 2+2)

end Euler.PacketTerminalDatum
