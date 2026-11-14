/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Equation.Data.LowerData

/-!
# Restriction of the higher correction fields

The higher raw source, projected forcing and signed pressure restrict to the continuous
source and pressure of the lower mild correction equation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionEnergyRestriction

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.CylinderSobolev Euler.SpatialSobolevInverse
  Euler.SobolevCoefficientPressure Euler.CorrectionOperators Euler.SobolevTransport
  Euler.CorrectionEnergyTime Euler.CorrectionLowerData Euler.TimeCorrectionSource
  Euler.SobolevWordValueIdentity Euler.TimeLp Euler.VolterraConvolution Euler.RegularizedTopBlocks
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]
  {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
  (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
  (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
  (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
  (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
  (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
  (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
  (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
  (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (U : TimeLp T (SobolevSpace period (2 + q)))
  (hU : Filter.Tendsto (fun n ↦ pathLp T hT (maximalApproximation period q T n e))
    Filter.atTop (𝓝 U))

include hU

/-- The higher raw nonlinear time field restricts to the continuous source of the
lower equation. -/
theorem rawTime_restriction :
    (fun t ↦ truncateOperator period q (rawTime period (by omega : 6 ≤ q + 1) T hT D e U t))
      =ᵐ[timeMeasure T]
      extendPath T hT (rawPath period hq (lowerData period D KG KL KQ hG hL hQ) e) := by
  have h := rawSourceTime_restriction period hq T hT (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear D.quadratic KL KQ D.approximation D.residual e (reindexMaximalTime period q T U)
    (reindexMaximalTime_restriction period T hT e U hU)
  filter_upwards [h] with t ht
  exact ht.trans (rawPath_lower period hq D KG KL KQ hG hL hQ e (projIcc 0 T hT t)).symm

/-- The full-order projected time forcing restricts to the lower mild source. -/
theorem sourceTime_restriction :
    (fun t ↦ truncateOperator period q (sourceTime period (by omega : 6 ≤ q + 1) T hT D e U t))
      =ᵐ[timeMeasure T]
      extendPath T hT (forcingPath period hq (lowerData period D KG KL KQ hG hL hQ) e) :=
  projectedTime_restriction period T hT D.metric KG D.κ D.direction D.coercivity
      D.coercivity_pos D.metric_pos
    (rawTime period (by omega : 6 ≤ q+1) T hT D e U)
    (extendPath T hT (rawPath period hq (lowerData period D KG KL KQ hG hL hQ) e))
    (rawTime_restriction period hq T hT D KG KL KQ hG hL hQ e U hU)

/-- The full-order signed pressure restricts to the continuous pressure in the lower
correction equation. -/
theorem signedPressureTime_restriction :
    (fun t ↦
        truncateOperator period q (signedPressureTime period (by omega : 6 ≤ q + 1) T hT D e U t))
          =ᵐ[timeMeasure T]
      extendPath T hT (pressurePath period hq (lowerData period D KG KL KQ hG hL hQ) e) :=
  pressureTime_restriction period T hT D.metric KG D.κ D.direction D.coercivity
      D.coercivity_pos D.metric_pos
    (rawTime period (by omega : 6 ≤ q+1) T hT D e U)
    (extendPath T hT (rawPath period hq (lowerData period D KG KL KQ hG hL hQ) e))
    (rawTime_restriction period hq T hT D KG KL KQ hG hL hQ e U hU)

end Euler.CorrectionEnergyRestriction
