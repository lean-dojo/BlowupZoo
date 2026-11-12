/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Gevrey.Norms.Growth.Coefficient

/-!
# The constants of the nonlinear energy estimate

The coefficients of the metric-linear, metric-quadratic and derivative-loss parts of the
nonlinear forcing, and one constant, independent of the external cutoff, that dominates them
together with the metric growth.

## Main definitions

* `linearCoefficient`, `quadraticCoefficient`, `lossCoefficient`, `energyConstant`

## Main results

* `coefficients_nonneg`, `energyConstant_pos`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.NonlinearEnergyConstants

open Euler.GevreyCorrectionBound Euler.GevreyMetricEstimate Euler.H6Nonlinear

variable (period : ℝ) [Fact (0 < period)]

/-- The fixed coefficient of the metric-linear part of the nonlinear forcing. -/
@[expose] def linearCoefficient (B M B0 B1 A0 A2 c : ℝ) : ℝ :=
  (sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*B0)+
    transportConstant period B M*B0)*metricAmplification c

/-- The fixed coefficient of the metric-quadratic part of the nonlinear forcing. -/
@[expose] def quadraticCoefficient (B M A2 c : ℝ) : ℝ :=
  (sourceConstant B M * A2 * productConstant period 3 + transportConstant period B M) *
      (metricAmplification c) ^ 2

/-- The fixed coefficient of the single derivative-loss factor in the nonlinear forcing. -/
@[expose] def lossCoefficient (M c : ℝ) : ℝ := lossConstant period M*(metricAmplification c)^2

/-- A constant, independent of the external cutoff, that controls all scalar energy
coefficients. -/
@[expose] def energyConstant (g0 g1 k B M B0 B1 A0 A2 c : ℝ) : ℝ :=
  1+g0+g1+k*sourceConstant B M+k*linearCoefficient period B M B0 B1 A0 A2 c+
    k*quadraticCoefficient period B M A2 c+k*lossCoefficient period M c

/-- The three nonlinear forcing coefficients are nonnegative under their norm budgets. -/
theorem coefficients_nonneg (B M B0 B1 A0 A2 c : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A0)
    (hA2 : 0 ≤ A2) (hc : 0 < c) :
    0 ≤ linearCoefficient period B M B0 B1 A0 A2 c ∧
      0 ≤ quadraticCoefficient period B M A2 c ∧ 0 ≤ lossCoefficient period M c := by
  have hs := sourceConstant_nonneg hB hM
  have ht := transportConstant_nonneg period hB hM
  have hl := lossConstant_nonneg period hM
  have hp := productConstant_nonneg period 3
  have hm : 0 ≤ metricAmplification c :=
      (by norm_num : (0 : ℝ) ≤ 1).trans (metricAmplification_one_le hc)
  unfold linearCoefficient quadraticCoefficient lossCoefficient
  constructor
  · positivity
  constructor <;> positivity

/-- The combined energy constant is strictly positive. -/
theorem energyConstant_pos (g0 g1 k B M B0 B1 A0 A2 c : ℝ)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hk : 0 ≤ k) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2) (hc : 0 < c) :
    0 < energyConstant period g0 g1 k B M B0 B1 A0 A2 c := by
  obtain ⟨hl,hq,hd⟩ := coefficients_nonneg period B M B0 B1 A0 A2 c hB hM hB0 hB1 hA0 hA2 hc
  have hs := sourceConstant_nonneg hB hM
  unfold energyConstant
  positivity

end Euler.NonlinearEnergyConstants
