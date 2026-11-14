/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Heat.DivergenceFree
import Euler.Analysis.Sobolev.Words.Constraints

public import Euler.Correction.Regularized.Word.Equation
import Euler.Analysis.Time.Lp.Strong.Operators
public import Euler.Analysis.Time.Lp.Linearity
import Euler.Analysis.Time.Lp.Observation

/-!
# Time convergence of the regularized words

The energy estimate of §3.6 is proved for the heat-regularized solution and then passed to the
limit. As the regularization is removed, the regularized state, source and pressure words converge
strongly in `L²` in time. The state words converge uniformly in time, and the pressure words stay in
the closed gradient space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.RegularizedWordEquation

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevHeat
  Euler.MildWordEquation Euler.MildTopWord Euler.HeatRegularizedPaths Euler.VolterraConvolution
  Euler.SobolevWordConstraints Euler.DivergenceFreeHeat Euler.GaussianCylinderHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The unregularized energy-order word retained as a H⁰ time path. -/
@[expose] def energyWordPath {q m : ℕ} (hm : m ≤ q + 1) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    C(Icc (0 : ℝ) T, SobolevSpace period 0) :=
  mapPath period T (boundedWordBlock period 0 m (by omega : 0 + m ≤ q + 1) w) u

/-- The regularized energy word is exactly the L² value of its H⁰ heat path. -/
private theorem regularizedWordPath_heat_value {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ)
    (w : Fin m → Fin 4) (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    (valueOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    (regularizedWordPath period hm n w T u) =
      (valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)
        (pathHeat period 0 T (regularizerVariance n) (energyWordPath period hm w T u)) := by
  apply ContinuousMap.ext
  intro t
  change value period (regularizedWordBlock period hm n w (truncateOperator period q (u t))) =
    value period
        (heatOperator period 0 (regularizerVariance n)
        (boundedWordBlock period 0 m (by omega) w (u t)))
  rw [regularizedWordBlock_value, heatOperator_value, boundedWordBlock_value]

/-- Every energy-order word of the regularized mild solution converges uniformly in L² time paths,
including the top order. -/
theorem regularizedWordPath_value_tendsto {q m : ℕ} (hm : m ≤ q + 1) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    Filter.Tendsto (fun n ↦ (valueOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (regularizedWordPath period hm n w T u)) Filter.atTop
      (𝓝
          ((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)
          (energyWordPath period hm w T u))) := by
  let v := energyWordPath period hm w T u
  have h := (pathHeat_continuous period T v).continuousAt.tendsto.comp regularizerVariance_tendsto
  have hzero : pathHeat period 0 T 0 v = v := by
    apply ContinuousMap.ext
    intro t
    exact heatOperator_zero period (v t)
  rw [hzero] at h
  have hv :=
      ((valueOperator period 0).compLeftContinuous ℝ
      (Icc (0 : ℝ) T)).continuous.continuousAt.tendsto.comp h
  simpa only [regularizedWordPath_heat_value, Function.comp_def] using hv

/-- Heat smoothing preserves the lifted gradient subspace. -/
private theorem cylinderHeat_gradient (κ : ℝ) (m : ℝ^3) (v : NNReal) (p : LiftL2 period)
    (hp : p ∈ gradientSpace period κ m) : cylinderHeat period v p ∈ gradientSpace period κ m := by
  apply (gradientSpace period κ m).starProjection_eq_self_iff.mp
  change gradientProjection period κ m (cylinderHeat period v p) = cylinderHeat period v p
  rw [gradientProjection_cylinderHeat]
  have hproj : gradientProjection period κ m p = p :=
      (gradientSpace period κ m).starProjection_eq_self_iff.mpr hp
  rw [hproj]

/-- Every regularized pressure word stays in the lifted gradient space. -/
theorem regularizedWordBlock_gradient {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4)
    (κ : ℝ) (m₀ : ℝ^3) (p : SobolevSpace period q)
    (hp : value period p ∈ gradientSpace period κ m₀) :
    value period (regularizedWordBlock period hm n w p) ∈ gradientSpace period κ m₀ := by
  change value period (boundedWordBlock period 2 m (by omega) w (heatRegularizer period q n p)) ∈ _
  rw [boundedWordBlock_value]
  apply word_gradient period (by omega : m ≤ q + 3) κ m₀ (heatRegularizer period q n p) _ w
  rw [heatRegularizer_value]
  exact cylinderHeat_gradient period κ m₀ (regularizerVariance n) (value period p) hp

end Euler.RegularizedWordEquation

end

end

section

/-! Strong L²-time convergence of energy-order regularized state, source, and pressure words. -/

noncomputable section

namespace Euler.RegularizedWordTime

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevHeat
  Euler.MildWordEquation Euler.MildTopWord Euler.RegularizedWordEquation Euler.RegularizedTopBlocks
  Euler.HeatRegularizedPaths Euler.TimeLp Euler.VolterraConvolution Euler.GaussianCylinderHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The L² cylinder heat approximation converges on every Bochner L² time field. -/
private theorem field_heat_timeLp_tendsto (T : ℝ) (u : TimeLp T (LiftL2 period)) :
    Filter.Tendsto
      (fun n ↦ (cylinderHeat period (regularizerVariance n)).compLpL 2 (timeMeasure T) u)
      Filter.atTop (𝓝 u) := by
  apply strong_operator_timeLp_tendsto T (fun n ↦ cylinderHeat period (regularizerVariance n)) 1
  · intro n x
    simpa only [one_mul] using cylinderHeat_norm_le period (regularizerVariance n) x
  · intro x
    have h :=
        (cylinderHeat_continuous period x).continuousAt.tendsto.comp regularizerVariance_tendsto
    simpa only [cylinderHeat_zero, Function.comp_def] using h

/-- A regularized energy-order derivative of a continuous low-order source, as an L² time path. -/
@[expose] def sourceWordPath {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4)
    (T : ℝ) (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  ((valueOperator period 2).comp (regularizedWordBlock period hm n w)).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) f

/-- Source smoothing agrees exactly with heat on a higher-order Bochner representative, whenever
their lower fields agree almost everywhere. -/
private theorem sourceWordPath_time_eq {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (F : TimeLp T (SobolevSpace period (q + 1)))
    (hF : (fun t ↦ truncateOperator period q (F t)) =ᵐ[timeMeasure T] extendPath T hT f) :
    pathLp T hT (sourceWordPath period hm n w T f) =
      (cylinderHeat period (regularizerVariance n)).compLpL 2 (timeMeasure T)
        ((wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q + 1))).compLpL 2
            (timeMeasure T) F) := by
  let W := wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q + 1))
  let D := (valueOperator period 2).comp (regularizedWordBlock period hm n w)
  have hobs := observation_time_eq T hT (truncateOperator period q) D
    ((cylinderHeat period (regularizerVariance n)).comp W)
    (regularizedWordBlock_value period hm n w) F f hF
  exact hobs.trans (compLpL_comp T W (cylinderHeat period (regularizerVariance n)) F).symm

/-- The regularized source words converge strongly at the full energy order using the proved higher
time regularity. -/
theorem sourceWordPath_time_tendsto {q m : ℕ} (hm : m ≤ q + 1) (w : Fin m → Fin 4)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (F : TimeLp T (SobolevSpace period (q + 1)))
    (hF : (fun t ↦ truncateOperator period q (F t)) =ᵐ[timeMeasure T] extendPath T hT f) :
    Filter.Tendsto (fun n ↦ pathLp T hT (sourceWordPath period hm n w T f)) Filter.atTop
      (𝓝
          ((wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q + 1))).compLpL 2
          (timeMeasure T) F)) := by
  simpa only [sourceWordPath_time_eq period hm _ w T hT f F hF] using
    field_heat_timeLp_tendsto period T
      ((wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q + 1))).compLpL 2
          (timeMeasure T) F)

/-- The H¹ restriction of a regularized energy word is the corresponding block of the full heat
approximation. -/
theorem regularizedWordPath_first_eq {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    (truncateOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    (regularizedWordPath period hm n w T u) =
      (boundedWordBlock period 1 m (by omega : 1 + m ≤ 2 + q) w).compLeftContinuous ℝ
          (Icc (0 : ℝ) T)
        (heatApproximation period q T n u) := by
  apply ContinuousMap.ext
  intro t
  apply value_injective period
  change value period
      (truncateOperator period 1
      (regularizedWordBlock period hm n w (truncateOperator period q (u t)))) =
    value period (boundedWordBlock period 1 m (by omega) w
      (restrictOperator period (by omega : 2 + q ≤ q + 3)
          (heatRegularizer period q n (truncateOperator period q (u t)))))
  rw [value_truncateOperator, boundedWordBlock_value]
  change value period
      (boundedWordBlock period 2 m (by omega) w
      (heatRegularizer period q n (truncateOperator period q (u t)))) = _
  rw [boundedWordBlock_value]
  rfl

/-- Convergence of the heat approximations in `L²(I; H^{q+2})` gives strong H¹ time convergence for
every full energy-order derivative word. -/
theorem regularizedWordPath_first_tendsto {q m : ℕ} (hm : m ≤ q + 1) (w : Fin m → Fin 4)
    (T : ℝ) (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (U : TimeLp T (SobolevSpace period (2 + q)))
    (hU : Filter.Tendsto (fun n ↦ pathLp T hT (heatApproximation period q T n u)) Filter.atTop
      (𝓝 U)) :
    Filter.Tendsto
      (fun n ↦ pathLp T hT ((truncateOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (regularizedWordPath period hm n w T u))) Filter.atTop
      (𝓝
          ((boundedWordBlock period 1 m (by omega : 1 + m ≤ 2 + q) w).compLpL 2 (timeMeasure T)
          U)) := by
  let A := boundedWordBlock period 1 m (by omega : 1 + m ≤ 2 + q) w
  have h := (A.compLpL 2 (timeMeasure T)).continuous.continuousAt.tendsto.comp hU
  simpa only [regularizedWordPath_first_eq, pathLp_map, Function.comp_def] using h

end Euler.RegularizedWordTime

end

end
