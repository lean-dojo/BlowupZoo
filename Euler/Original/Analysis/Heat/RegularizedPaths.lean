/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Heat.Restart
public import Euler.Analysis.Sobolev.Limits.SmoothApproximation

/-!
# Heat regularization of continuous Sobolev paths

Applying the heat flow for a short time to a continuous Sobolev path gives a smoother
path, and the regularization converges uniformly in time as the heat time tends to zero.
The heat time is chosen from a sequence of variances tending to zero. These paths are
the smooth approximations used in the maximal regularity argument of §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.HeatRegularizedPaths

open Set Euler.CylinderSobolevSpace Euler.SobolevHeat Euler.GaussianCylinderHeat
  Euler.MildWordEquation
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A concrete three-derivative heat regularizer on the Sobolev scale. -/
@[expose] def heatRegularizer (q n : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period (q + 3) :=
  heatGainIterate period q 3 (smoothingVariance n) (smoothingVariance_pos n)

/-- The total Gaussian variance of the regularizer. -/
def regularizerVariance (n : ℕ) : ℝ≥0 := (3 : ℕ) • smoothingVariance n

/-- The total regularizing variance tends to zero. -/
theorem regularizerVariance_tendsto : Filter.Tendsto regularizerVariance Filter.atTop (𝓝 0) := by
  change Filter.Tendsto (fun n ↦ (3 : ℕ) • smoothingVariance n) Filter.atTop (𝓝 0)
  simpa only [smul_zero] using smoothingVariance_tendsto.const_smul (3 : ℕ)

/-- The regularizer has exactly its stated L² heat value. -/
theorem heatRegularizer_value {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    value period (heatRegularizer period q n u) = cylinderHeat period (regularizerVariance n)
      (value period u) :=
  heatGainIterate_value period 3 _ _ u

/-- Forgetting the three extra derivatives gives the contractive heat evolution. -/
theorem restrict_heatRegularizer {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    restrictOperator period (by omega : q ≤ q + 3) (heatRegularizer period q n u) =
      heatOperator period q (regularizerVariance n) u :=
  restrict_heatGainIterate period 3 _ _ u

/-- The regularizer commutes with heat. -/
theorem heatRegularizer_heat {q : ℕ} (n : ℕ) (v : ℝ≥0) (u : SobolevSpace period q) :
    heatRegularizer period q n (heatOperator period q v u) =
      heatOperator period (q + 3) v (heatRegularizer period q n u) := by
  apply value_injective period
  rw [heatRegularizer_value, heatOperator_value, heatOperator_value, heatRegularizer_value,
    cylinderHeat_semigroup, cylinderHeat_semigroup, add_comm]

/-- Heat acting pointwise on a continuous Sobolev time path. -/
@[expose] def pathHeat (q : ℕ) (T : ℝ) (v : ℝ≥0) (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    C(Icc (0 : ℝ) T, SobolevSpace period q) := mapPath period T (heatOperator period q v) u

/-- Strong heat continuity is uniform over every compact continuous time path. -/
theorem pathHeat_continuous {q : ℕ} (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    Continuous (fun v : ℝ≥0 ↦ pathHeat period q T v u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Continuous.comp
    (g := fun p : ℝ≥0 × SobolevSpace period q ↦ heatOperator period q p.1 p.2)
    (f := fun p : ℝ≥0 × Icc (0 : ℝ) T ↦ (p.1, u p.2))
    (heatOperator_joint_continuous period q)
        (continuous_fst.prodMk (u.continuous.comp continuous_snd))

/-- Regularization at adjacent Sobolev levels has exactly the same underlying field. -/
theorem heatRegularizer_truncate {q : ℕ} (n : ℕ) (u : SobolevSpace period (q + 1)) :
    heatRegularizer period q n (truncateOperator period q u) =
      restrictOperator period (by omega : q + 3 ≤ q + 1 + 3)
          (heatRegularizer period (q + 1) n u) := by
  apply value_injective period
  rw [heatRegularizer_value, value_truncateOperator, value_restrictOperator, heatRegularizer_value]

end Euler.HeatRegularizedPaths
