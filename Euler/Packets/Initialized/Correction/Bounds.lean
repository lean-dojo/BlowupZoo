/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.CorrectionBudget
public import Euler.Correction.AllOrder.Drift.Pressure.Bounds

/-!
# Source constants of the initialized correction

Fixed source constants in the smaller-radius estimates for the initialized all-order correction
of §3.6. They do not depend on the cutoff or the frequency.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionConstants

open Euler.PacketCorrectionCoefficients Euler.GevreyMetricEstimate
  Euler.GevreyCorrectionSourceBounds Euler.PacketCorrectionScalar

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]
  (Kc : CorrectionCoefficientBudget D P)

/-- The base of the metric amplification, from the inverse bound of the flow. -/
@[expose] def correctionBase : ℝ := metricAmplification D.inverseBound⁻¹/2

/-- The source cost of the correction at the initial radius. -/
@[expose] def correctionSourceCost (R H C : ℝ) : ℝ :=
  sourceBound P (2*velocity R H C) (12*velocity R H C*(4*R)) Kc.A0 Kc.A2 1
    (correctionBase D) ((8/initialRadius R Kc.M Kc.Rc)*correctionBase D)

/-- The pressure cost, `2M` times the source cost. -/
@[expose] def correctionPressureCost (R H C : ℝ) : ℝ := 2*Kc.M*correctionSourceCost D P Kc R H C

/-- The time-derivative cost of the correction. -/
@[expose] def correctionTimeCost (R H C : ℝ) : ℝ :=
  (1+2*Kc.M*(448*Kc.B+1))*correctionSourceCost D P Kc R H C

end Euler.PacketCorrectionConstants

