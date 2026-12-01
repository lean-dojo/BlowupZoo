/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.AllOrder.Correction.Data

/-!
# Finite correction families and comparison data

The assembly works with any family of finite-order corrections, independent of how the Gevrey radius
shrinks. `FiniteFamily` records the paths, zero initial data, divergence constraints and
equations of the finite solutions. `ComparisonData` holds the input bounds
needed to compare two finite solutions of the same data, and one inverse metric with base
coefficient bounds gives a stability budget at every finite order.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionAssembly

open MeasureTheory Set Euler.LiftedGradientSpace Euler.LiftedPressure Euler.CylinderSobolevSpace
  Euler.CorrectionOperators Euler.CorrectionEnergyData Euler.AllOrderCorrectionData
  Euler.CorrectionStabilityBudget Euler.GevreyStabilityBudget Euler.VolterraConvolution

variable (period : ℝ) [Fact (0 < period)]

/-- One inverse metric and base coefficient bounds provide stability at every finite
Sobolev order. -/
def stabilityBudgetOfBase {T : ℝ} (hT : 0 < T) (A : Data period T)
    (K : MetricBudget period T hT.le (A.atOrder period 1))
    (R : C(Icc (0 : ℝ) T, ℝ))
    (S : SpatialBudget period (by norm_num : 6 ≤ 8) (A.atOrder period 8) 2 R)
    (q : ℕ) : StabilityBudget period hT.le (A.atOrder period q) where
  metric := K.metric
  continuous := K.continuous
  derivative := K.derivative
  hasDeriv := K.hasDeriv
  c := K.c
  c_pos := K.c_pos
  symmetric := K.symmetric
  coercive := K.coercive
  inverse := K.inverse
  bound := K.bound
  first := K.first
  time := K.time
  linear := S.A0
  quadratic := S.A2
  bound_le t := (coefficientOperator_norm_le (K.metric t).coefficient
    (K.metric t).measurable (K.metric t).bound (K.metric t).norm_bound).trans (K.bound_le t)
  first_le := K.first_le
  time_le := K.time_le
  linear_le t := (coefficient_bound_le_weighted period (A.linear.jet 8 t) 2 (R t)
    (S.radius_pos t)).trans (S.linear t)
  quadratic_le t := (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦
    coefficient_bound_le_weighted period ((A.quadratic i).jet 8 t) 2 (R t)
      (S.radius_pos t))).trans (S.quadratic t)

/-- Input bounds sufficient to compare any finite solutions of the same prescribed data. -/
structure ComparisonData {T : ℝ} (hT : 0 < T) (A : Data period T) where
  /-- The common inverse metric and its time derivative. -/
  metric : MetricBudget period T hT.le (A.atOrder period 1)
  /-- The radius at which the base coefficient bounds are stated. -/
  radius : C(Icc (0 : ℝ) T, ℝ)
  /-- Base-order spatial bounds; their background bounds need not be small. -/
  spatial : SpatialBudget period (by norm_num : 6 ≤ 8) (A.atOrder period 8) 2 radius
  /-- The prescribed approximate solution obeys the lifted divergence constraint. -/
  divergence : ∀ t, A.approximation.field t ∈ divergenceFreeSpace period A.κ A.direction

/-- The supplied comparison data construct a stability budget at any order. -/
def ComparisonData.stabilityBudget {T : ℝ} {hT : 0 < T} {A : Data period T}
    (C : ComparisonData period hT A) (q : ℕ) : StabilityBudget period hT.le (A.atOrder period q) :=
  stabilityBudgetOfBase period hT A C.metric C.radius C.spatial q

/-- A finite-order correction family: at each order a path with zero initial value, the
divergence constraint and the projected inviscid equation. -/
structure FiniteFamily {T : ℝ} (hT : 0 < T) (A : Data period T) where
  /-- A continuous finite Sobolev correction at each order. -/
  solution : ∀ q, 6 ≤ q → C(Icc (0 : ℝ) T, SobolevSpace period (q+1))
  /-- Every correction starts from zero. -/
  initial : ∀ q hq, solution q hq ⟨0, le_rfl, hT.le⟩ = 0
  /-- Every correction satisfies the lifted divergence constraint. -/
  divergence : ∀ q hq t, value period (solution q hq t) ∈ divergenceFreeSpace period A.κ A.direction
  /-- Every correction satisfies the projected inviscid equation at interior times. -/
  equation : ∀ q hq t (ht : t ∈ Ioo 0 T),
    HasDerivAt (fun r ↦ value period (extendPath T hT.le (solution q hq) r))
      (value period (((A.atOrder period q).coefficients period hq).apply
        ⟨t, ht.1.le, ht.2.le⟩ (solution q hq ⟨t, ht.1.le, ht.2.le⟩))) t

end Euler.CorrectionAssembly
