/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Drift.Correction.Budget
public import Euler.Correction.Assembly.Data
public import Euler.Correction.Energy.Majorants

/-!
# Drift-aware budgets for the all-order correction

These budgets differ from the plain all-order budgets in how the Gevrey radius shrinks. The full
background norms enter only the polynomial constants, while the slope of the shrinking radius is set
by the transport drift `b` alone, which is small on the cylinder. This is the regime of Lemma 3.3,
where the radius stays above a fixed fraction of its initial value. A budget also supplies the
comparison data needed by finite-order uniqueness.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 10.
-/

public section

noncomputable section

namespace Euler.AllOrderDriftCorrection

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CorrectionEnergyData
  Euler.CorrectionEnergyMajorants Euler.AllOrderCorrectionData Euler.CorrectionAssembly

variable (period : ℝ) [Fact (0 < period)]

/-- Coherent input budgets for the drift-aware all-order correction theorem. Full background
norms enter the proved polynomial constants; only the transport drift enters the
shrinking-radius slope. -/
structure Budget {T : ℝ} (hT : 0 < T) (A : Data period T) where
  /-- The common inverse metric and its time derivative. -/
  metric : MetricBudget period T hT.le (A.atOrder period 1)
  /-- The common positive shrinking radius. -/
  radius : C(Icc (0 : ℝ) T, ℝ)
  /-- The common scalar dominating the proved nonlinear growth constants. -/
  growthCoefficient : ℝ
  /-- The desired common correction bound. -/
  delta : ℝ
  /-- The common initial radius. -/
  initialRadius : ℝ
  /-- Coefficient, full-velocity, drift and residual bounds at every construction order. -/
  spatial : ∀ q (hq : 6 ≤ q), Euler.DriftCorrectionBudget.Budget period
    (hq.trans (by omega : q ≤ (q+1)+1)) (A.atOrder period ((q+1)+1)) (q-4) radius
  /-- The common scalar bounds each proved energy constant. -/
  growth_bound : ∀ q hq, combinedConstant period (spatial q hq).full
    (A.metricBudget period hT.le metric (q+1)) ≤ growthCoefficient
  /-- The target error is strictly positive. -/
  delta_pos : 0 < delta
  /-- The target error is at most one. -/
  delta_le_one : delta ≤ 1
  /-- The initial radius is strictly positive. -/
  radius_pos : 0 < initialRadius
  /-- The drift permits retention of half of the initial radius. -/
  decay : ∀ q hq, 2*growthCoefficient*((spatial q hq).drift+delta)*T ≤ initialRadius/2
  /-- The coefficient scale fits the initial radius. -/
  scale : ∀ q hq, initialRadius*(spatial q hq).full.Rc ≤ 1
  /-- The residual bound beats the Gronwall factor. -/
  small : ∀ q hq, 2*(spatial q hq).full.residual*Real.exp (3*growthCoefficient*T) ≤ delta/2
  /-- The same radius is used at every order, with slope determined by the drift envelope. -/
  radius_eq : ∀ q hq t,
    radius t = initialRadius-2*growthCoefficient*((spatial q hq).drift+delta)*t.val
  /-- The prescribed approximation satisfies the lifted divergence constraint. -/
  divergence : ∀ t, A.approximation.field t ∈ divergenceFreeSpace period A.κ A.direction

/-- The drift-aware input budget provides the comparison data required by finite-order
uniqueness. -/
def Budget.comparisonData {T : ℝ} {hT : 0 < T} {A : Data period T}
    (B : Budget period hT A) : ComparisonData period hT A where
  metric := B.metric
  radius := B.radius
  spatial := (B.spatial 6 le_rfl).full
  divergence := B.divergence

end Euler.AllOrderDriftCorrection
