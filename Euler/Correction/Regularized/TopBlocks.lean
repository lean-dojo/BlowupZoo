/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Mild.TopWord
public import Euler.Analysis.Heat.RegularizedPaths

/-!
# Heat regularization and the top derivative blocks

The top derivative words of the energy estimate in §3.6 act on the highest Sobolev blocks. The heat
regularizer commutes with these word blocks. The heat approximation of a path in `H^{q+1}`, kept at
order `q + 2`, has low-order part converging to the path.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.RegularizedTopBlocks

open Set Euler.CylinderSobolevSpace Euler.SobolevHeat Euler.GaussianCylinderHeat
  Euler.HeatRegularizedPaths Euler.MildWordEquation Euler.MildTopWord Euler.SobolevWordBlocks
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every preexisting derivative word of a heat regularizer is regularized by the same L² heat
operator. -/
theorem heatRegularizer_word {q m : ℕ} (n : ℕ) (hm : m ≤ q) (w : Fin m → Fin 4)
    (u : SobolevSpace period q) :
    word period (heatRegularizer period q n u) (by omega : m ≤ q + 3) w =
      cylinderHeat period (regularizerVariance n) (word period u hm w) := by
  have h := congrArg (fun v : SobolevSpace period q ↦ word period v hm w)
    (restrict_heatRegularizer period n u)
  exact h

/-- The heat regularization of a path in `H^{q+1}`, retained at the spatial order `q + 2`. -/
@[expose] def heatApproximation (q : ℕ) (T : ℝ) (n : ℕ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    C(Icc (0 : ℝ) T, SobolevSpace period (2 + q)) :=
  mapPath period T ((restrictOperator period (by omega : 2 + q ≤ q + 3)).comp
    ((heatRegularizer period q n).comp (truncateOperator period q))) u

/-- Restricting the approximation to the original order gives the heat path. -/
theorem heatApproximation_low (q : ℕ) (T : ℝ) (n : ℕ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    (restrictOperator period (by omega : q + 1 ≤ 2 + q)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (heatApproximation period q T n u) =
          pathHeat period (q + 1) T (regularizerVariance n) u := by
  apply ContinuousMap.ext
  intro t
  apply value_injective period
  change value period (restrictOperator period (by omega : q + 1 ≤ 2 + q)
    (restrictOperator period (by omega : 2 + q ≤ q + 3)
        (heatRegularizer period q n (truncateOperator period q (u t))))) =
      value period (heatOperator period (q + 1) (regularizerVariance n) (u t))
  rw [value_restrictOperator, value_restrictOperator, heatRegularizer_value, value_truncateOperator,
      heatOperator_value]

/-- The full approximation converges uniformly in the original Sobolev topology. -/
theorem heatApproximation_low_tendsto (q : ℕ) (T : ℝ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    Filter.Tendsto
      (fun n ↦ (restrictOperator period (by omega : q + 1 ≤ 2 + q)).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (heatApproximation period q T n u)) Filter.atTop (𝓝 u) := by
  have h := (pathHeat_continuous period T u).continuousAt.tendsto.comp regularizerVariance_tendsto
  have hzero : pathHeat period (q + 1) T 0 u = u := by
    apply ContinuousMap.ext
    intro t
    exact heatOperator_zero period (u t)
  rw [hzero] at h
  simpa only [heatApproximation_low, Function.comp_def] using h

end Euler.RegularizedTopBlocks
