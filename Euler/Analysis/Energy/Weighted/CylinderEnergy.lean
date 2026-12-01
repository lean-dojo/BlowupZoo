/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Energy.Weighted.Energy
public import Euler.Analysis.Cylinder.Heat.ViscousEnergy
public import Euler.Analysis.Finite.MetricEnergy

/-!
# Gevrey-weighted cylinder energy

Finite Gevrey sums over external words of the base-word metric roots, of the radius-loss terms
and of the forcing norms, and the growth coefficient of the viscous metric-root estimate.

## Main definitions

* `weightedMetricSum`, `weightedMetricLoss`, `weightedForcingSum`
* `viscousGrowthCoefficient`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.WeightedCylinderEnergy

open MeasureTheory Set Real InnerProductSpace Euler.LiftedGradientSpace Euler.SpatialSobolevInverse
  Euler.FiniteMetricEnergy Euler.CylinderViscousEnergy Euler.PacketWeights
open scoped ContDiff ENNReal NNReal Topology

section WeightedNorms

variable {α β H : Type*} [Fintype α] [Fintype β]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The finite external-word Gevrey sum of the base-word metric roots. -/
@[expose] def weightedMetricSum (ρ : ℝ) (order : α → ℕ) (K : H →L[ℝ] H) (e : α → β → H) : ℝ :=
  ∑ i, weight ρ (order i) * familyMetricNorm K (e i)

/-- The same metric sum with the external derivative count, giving the radius-loss term. -/
@[expose] def weightedMetricLoss (ρ : ℝ) (order : α → ℕ) (K : H →L[ℝ] H) (e : α → β → H) : ℝ :=
  ∑ i, (order i : ℝ) * weight ρ (order i) * familyMetricNorm K (e i)

/-- The finite weighted sum of base-word Hilbert forcing norms. -/
@[expose] def weightedForcingSum (ρ : ℝ) (order : α → ℕ) (f : α → β → H) : ℝ :=
  ∑ i, weight ρ (order i) * familyNorm (f i)

end WeightedNorms

variable (period : ℝ) [Fact (0 < period)]

/-- The common growth coefficient of the viscous metric-root estimate. -/
@[expose] def viscousGrowthCoefficient (K : SmoothCoefficient period)
    (K' : LiftL2 period →L[ℝ] LiftL2 period) (κ : ℝ) (m : ℝ^3) (c ν : ℝ) (B : ℝ≥0) : ℝ :=
  (‖K'‖ + 2 * transportEnergyConstant period K κ m B +
    2 * ν * heatEnergyConstant period K c) / (2 * c ^ 2)

end Euler.WeightedCylinderEnergy
