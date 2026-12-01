/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Heat.Maximal.Cauchy
public import Euler.Original.Correction.Regularized.MildEquation

/-!
# Maximal spatial regularity of the viscous mild solution

The existence argument of §3.6 uses heat maximal regularity
`‖e^ν‖_{L²(I; H^{q+1})} ≤ C (‖e^ν(t₁)‖_{H^q} + ‖f^ν‖_{L²(I; H^{q-1})})`. It holds for the viscous
mild solution. The data and forcing are regularized by the heat flow, the regularized solutions are
Cauchy in `L²(I; H²)`, and the strong limit is identified with the mild solution.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.HeatMaximalRegularity

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.SobolevHeat Euler.TimeLp
  Euler.VolterraConvolution Euler.RegularizedMildEquation Euler.HeatMaximalCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The regularized mild solutions are strongly Cauchy in Bochner L² time with two derivatives. -/
theorem regularized_mild_cauchy (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u₀ : SobolevSpace period 1) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period 1 (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period 0 ν hν r (extendPath T hT f (t.val - r))) :
    CauchySeq (fun n ↦ higherTime period T hT (regularizedState period T n u)) := by
  apply heat_H2_cauchy period T hT ν hν (fun n ↦ regularizedState period T n u)
    (fun n ↦ regularizedForcing period T n f)
    (regularizedState_first_time_derivative period T hT ν hν u₀ f u hsol)
  · exact (regularizedState_low_tendsto period T u).cauchySeq
  · exact (((pathLp T hT).continuous.tendsto _).comp
      (regularizedForcing_value_tendsto period T f)).cauchySeq

end Euler.HeatMaximalRegularity
