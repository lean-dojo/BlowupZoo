/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Analysis.Gevrey.Norms.Restrictions.Restriction

public import Euler.Original.Correction.Energy.Data
public import Euler.Original.Analysis.Energy.Forcing.NonlinearEnergyConstants
public import Euler.Original.Analysis.Energy.Metric.Paths
public import Euler.Original.Correction.Energy.Evolution.Time

/-!
# Continuous majorants for the correction energy

The metric energy and radius loss are nonnegative along every positive-radius solution, and the
total velocity is bounded by the metric energy. The metric growth has an affine continuous majorant
and the nonlinear forcing a continuous polynomial majorant, both from the coefficient budgets.
`combinedConstant` collects them into one positive constant that does not depend on the cutoff.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionEnergyMajorants

open MeasureTheory Set InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CorrectionOperators Euler.CorrectionEnergyData Euler.CorrectionEnergyTime
  Euler.EnergyMetricPaths Euler.GevreyMetricEstimate Euler.GevreyGrowthCoefficient
  Euler.GevreyRestriction Euler.NonlinearEnergyConstants Euler.WeightedCylinderEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Metric energy is nonnegative along every positive-radius solution path. -/
theorem energy_nonneg {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (t : Icc (0 : ℝ) T) :
    0 ≤ energyPath period N hN T R (K.operatorPath period) e t := by
  rw [energyPath_apply]
  exact energyNorm_nonneg period N hN (R t) (S.radius_pos t) _ _

/-- Metric radius loss is nonnegative along the same solution path. -/
theorem loss_nonneg {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (t : Icc (0 : ℝ) T) :
    0 ≤ lossPath period N hN T R (K.operatorPath period) e t := by
  rw [lossPath_apply]
  exact energyLoss_nonneg period N hN (R t) (S.radius_pos t) _ _

/-- The total velocity has the metric-energy pointwise bound. -/
theorem velocity_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure period, ‖value period (velocityPath period D e t) x‖ ≤
      metricVelocityBound period K.c S.B0
        (energyPath period N hN T R (K.operatorPath period) e t) := by
  have hz : Euler.SobolevGevreyOperators.weightedNorm period 6 N (R t)
      (truncateOperator period (q+1) (D.approximation t)) ≤ S.B0 := by
    rw [weightedNorm_truncate period 6 N hN]
    exact S.background t
  rw [energyPath_apply]
  exact velocity_ae_metric period N hN (R t) (S.radius_pos t) (K.operatorPath period t)
    (truncateOperator period (q + 1) (D.approximation t)) (e t) K.c S.B0 K.c_pos
        (K.operator_coercive period t) hz

/-- Adding the divergence-free approximation and error preserves the lifted constraint. -/
theorem velocity_divergenceFree {q : ℕ} {T : ℝ}
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (he : ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction)
    (t : Icc (0 : ℝ) T) :
    value period (velocityPath period D e t) ∈ divergenceFreeSpace period D.κ D.direction :=
  (divergenceFreeSpace period D.κ D.direction).add_mem (hz t) (he t)

/-- The fixed affine continuous majorant of metric growth. -/
@[expose] def growthPath {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ K.growth0 period S.B0 + K.growth1 period *
        energyPath period N hN T R (K.operatorPath period) e t,
    continuous_const.add
        (continuous_const.mul (energyPath period N hN T R (K.operatorPath period) e).continuous)⟩

/-- The signed radius derivative divided by the positive radius. -/
@[expose] def radiusLossPath {T : ℝ} (R Rdot : C(Icc (0 : ℝ) T, ℝ))
    (hR : ∀ t, 0 < R t) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ Rdot t/R t, Rdot.continuous.div R.continuous (fun t ↦ (hR t).ne')⟩

/-- The metric-growth coefficient is bounded by the continuous affine majorant. -/
theorem growthPath_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (ν : ℝ) (hν : ν ≤ 1) (t : Icc (0 : ℝ) T) :
    viscousGrowthCoefficient period (K.metric t) (K.derivative t) D.κ D.direction K.c ν
      (metricVelocityBound period K.c S.B0
          (energyPath period N hN T R (K.operatorPath period) e t)) ≤
      growthPath period S hN K e t :=
  viscousGrowth_fixed_metric period (K.metric t) (K.derivative t) D.κ D.direction K.c
      ν K.time K.first S.B0
    (energyPath period N hN T R (K.operatorPath period) e t) K.c_pos hν
        D.scale_bound D.direction_bound
    (K.time_le t) (K.first_le t) S.B0_nonneg (energy_nonneg period S hN K e t)

/-- The explicit cutoff-independent constant in the scalar shrinking-radius estimate. -/
@[expose] def combinedConstant {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) {hT : 0 ≤ T} (K : MetricBudget period T hT D) : ℝ :=
  energyConstant period (K.growth0 period S.B0) (K.growth1 period) (K.multiplier period)
    S.B S.M S.B0 S.B1 S.A0 S.A2 K.c

/-- The combined constant is strictly positive. -/
theorem combinedConstant_pos {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) {hT : 0 ≤ T} (K : MetricBudget period T hT D) :
    0 < combinedConstant period S K := by
  obtain ⟨hg0,hg1,hk⟩ := K.constants_nonneg period S.B0 S.B0_nonneg
  exact energyConstant_pos period _ _ _ _ _ _ _ _ _ _ hg0 hg1 hk S.B_nonneg
    (zero_le_one.trans S.M_one_le) S.B0_nonneg S.B1_nonneg S.A0_nonneg S.A2_nonneg K.c_pos

end Euler.CorrectionEnergyMajorants
