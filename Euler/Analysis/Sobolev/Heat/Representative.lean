/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Regularized.TopBlocks
public import Euler.Analysis.Time.Lp.Map

/-!
# The representative of a viscous solution one Sobolev order higher

The energy estimate of §3.6 at the order `q + 1` of a viscous mild solution needs one more spatial
derivative of the solution, square integrable in time. The paper takes it from heat maximal
regularity. Here the solution is the truncation of the mild solution one order higher, which exists
on the same interval by `Euler.CorrectionContinuation.exists_global_correction_of_truncate_bound`.
So it has a continuous representative in `H^{q+2}`, and the heat approximations of the solution
converge to that representative in the Bochner space `L²(I; H^{q+2})`. Any such limit restricts
almost everywhere to the given solution.

## Main results

* `tendsto_lift`: the heat approximations converge to a continuous representative of order `q + 2`.
* `limit_restriction`: a limit of the heat approximations restricts to the solution.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevRepresentative

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.SobolevHeat Euler.TimeLp
  Euler.VolterraConvolution Euler.RegularizedTopBlocks Euler.HeatRegularizedPaths
  Euler.MildWordEquation Euler.GaussianCylinderHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The heat approximations of a path `u` with a continuous representative `V` of order `q + 2`
converge to `V` in `L²(I; H^{q+2})`. -/
theorem tendsto_lift {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (V : C(Icc (0 : ℝ) T, SobolevSpace period (2 + q)))
    (hV : ∀ t, restrictOperator period (by omega : q + 1 ≤ 2 + q) (V t) = u t) :
    Filter.Tendsto (fun n ↦ pathLp T hT (heatApproximation period q T n u)) Filter.atTop
      (𝓝 (pathLp T hT V)) := by
  have he (n : ℕ) : heatApproximation period q T n u =
      pathHeat period (2 + q) T (regularizerVariance n) V := by
    apply ContinuousMap.ext
    intro t
    apply value_injective period
    have hv : value period (u t) = value period (V t) :=
      congrArg (value period (q := q + 1)) (hV t).symm
    calc value period (restrictOperator period (by omega : 2 + q ≤ q + 3)
          (heatRegularizer period q n (truncateOperator period q (u t))))
        = cylinderHeat period (regularizerVariance n) (value period (u t)) := by
          rw [value_restrictOperator, heatRegularizer_value, value_truncateOperator]
      _ = cylinderHeat period (regularizerVariance n) (value period (V t)) :=
          congrArg (cylinderHeat period (regularizerVariance n)) hv
      _ = value period (heatOperator period (2 + q) (regularizerVariance n) (V t)) :=
          (heatOperator_value period (regularizerVariance n) (V t)).symm
  have h := (pathHeat_continuous period T V).continuousAt.tendsto.comp regularizerVariance_tendsto
  have hzero : pathHeat period (2 + q) T 0 V = V := by
    apply ContinuousMap.ext
    intro t
    exact heatOperator_zero period (V t)
  rw [hzero] at h
  have hl := ((pathLp T hT).continuous.tendsto V).comp h
  simpa only [he, Function.comp_def] using hl

/-- A limit of the heat approximations in `L²(I; H^{q+2})` restricts to the original solution almost
everywhere. -/
theorem limit_restriction {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (U : TimeLp T (SobolevSpace period (2 + q)))
    (hU : Filter.Tendsto (fun n ↦ pathLp T hT (heatApproximation period q T n u))
      Filter.atTop (𝓝 U)) :
    ((fun t ↦ restrictOperator period (by omega : q + 1 ≤ 2 + q) (U t)) =ᵐ[timeMeasure T]
        extendPath T hT u) :=
  limit_restriction_ae T hT (restrictOperator period (by omega : q+1 ≤ 2+q))
    (fun n ↦ heatApproximation period q T n u) u U hU
        (heatApproximation_low_tendsto period q T u)

end Euler.SobolevRepresentative
