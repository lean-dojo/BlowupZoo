/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Pressure.Coefficient

/-!
# Resolvent identity for the pressure inverse

For two coercive coefficient fields `G₁` and `G₂`, the pressure inverses satisfy
`T₁ - T₂ = T₁ (G₂ - G₁) T₂`. The identity holds for the `L²` pressure by uniqueness of the projected
equation and lifts to the Sobolev pressure operators. It is the source of the time continuity of
`T(t)` used in §3.6 to place the pressure in `C_t H^j`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevCoefficientPressure

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.PressureSpatialRegularity
  Euler.SpatialSobolevInverse Euler.CylinderSobolev Euler.CylinderSobolevSpace
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Underlying L² evaluation respects addition of complete Sobolev elements. -/
@[simp]
theorem value_add {q : ℕ} (u v : SobolevSpace period q) : value period (u + v) = value period u +
    value period v := by rfl

/-- Underlying L² evaluation respects subtraction of complete Sobolev elements. -/
@[simp]
private theorem value_sub {q : ℕ} (u v : SobolevSpace period q) :
    value period (u - v) = value period u - value period v := rfl

/-- Every Sobolev pressure takes values in the closed lifted gradient space. -/
theorem pressureSobolev_mem_gradient {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    value period (pressureSobolevOperator period K κ m c hc hpos u) ∈ gradientSpace period κ m := by
  rw [pressureSobolevOperator_value]
  exact liftedPressure_mem period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos _

/-- The difference of coefficient multipliers has the expected underlying L² action. -/
private theorem coefficientDifference_value {q : ℕ} {A B : SmoothCoefficient period}
    (KA : CoefficientJet period standardDirection q A)
    (KB : CoefficientJet period standardDirection q B)
    (u : SobolevSpace period q) :
    value period ((coefficientSobolevOperator period KB - coefficientSobolevOperator period KA) u) =
      (B.operator - A.operator) (value period u) := by norm_num

/-- The coercive `L²` pressure satisfies the resolvent formula, by uniqueness of its projected
equation. -/
private theorem pressureL2_resolvent_apply (A B : SmoothCoefficient period) (κ : ℝ) (m : ℝ^3)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hA : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hB : ∀ x v, d * ‖v‖ ^ 2 ≤ ⟪B.coefficient x v, v⟫_ℝ) (f : LiftL2 period) :
    A.pressure κ m c hc hA f - B.pressure κ m d hd hB f =
      A.pressure κ m c hc hA ((B.operator - A.operator) (B.pressure κ m d hd hB f)) := by
  apply liftedPressure_unique period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hA
  · exact (gradientSpace period κ m).sub_mem
      (liftedPressure_mem period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hA f)
      (liftedPressure_mem period κ m B.coefficient B.measurable B.bound B.norm_bound d hd hB f)
  · have hPA :=
      liftedPressure_equation period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hA f
    have hPB :=
        liftedPressure_equation period κ m B.coefficient B.measurable B.bound B.norm_bound d hd hB f
    change gradientProjection period κ m (A.operator (A.pressure κ m c hc hA f)) =
      gradientProjection period κ m f at hPA
    change gradientProjection period κ m (B.operator (B.pressure κ m d hd hB f)) =
      gradientProjection period κ m f at hPB
    change gradientProjection period κ m (A.operator
      (A.pressure κ m c hc hA f - B.pressure κ m d hd hB f)) =
      gradientProjection period κ m ((B.operator - A.operator) (B.pressure κ m d hd hB f))
    rw [map_sub, map_sub, sub_apply, map_sub, hPA, hPB]

/-- The Sobolev pressure inverses obey the exact resolvent identity on every forcing. -/
private theorem pressure_resolvent_apply {q : ℕ} {A B : SmoothCoefficient period}
    (KA : CoefficientJet period standardDirection q A)
    (KB : CoefficientJet period standardDirection q B)
    (κ : ℝ) (m : ℝ^3) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hA : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hB : ∀ x v, d * ‖v‖ ^ 2 ≤ ⟪B.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    pressureSobolevOperator period KA κ m c hc hA u -
      pressureSobolevOperator period KB κ m d hd hB u =
      pressureSobolevOperator period KA κ m c hc hA
        ((coefficientSobolevOperator period KB - coefficientSobolevOperator period KA)
          (pressureSobolevOperator period KB κ m d hd hB u)) := by
  apply value_injective period
  rw [value_sub, pressureSobolevOperator_value period KA κ m c hc hA u,
    pressureSobolevOperator_value period KB κ m d hd hB u,
    pressureSobolevOperator_value period KA κ m c hc hA,
    coefficientDifference_value period KA KB,
    pressureSobolevOperator_value period KB κ m d hd hB u]
  exact pressureL2_resolvent_apply period A B κ m c d hc hd hA hB (value period u)

/-- The pressure resolvent identity as an equality of Sobolev continuous linear maps. -/
theorem pressure_resolvent {q : ℕ} {A B : SmoothCoefficient period}
    (KA : CoefficientJet period standardDirection q A)
    (KB : CoefficientJet period standardDirection q B)
    (κ : ℝ) (m : ℝ^3) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hA : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hB : ∀ x v, d * ‖v‖ ^ 2 ≤ ⟪B.coefficient x v, v⟫_ℝ) :
    pressureSobolevOperator period KA κ m c hc hA - pressureSobolevOperator period KB κ m d hd hB =
      (pressureSobolevOperator period KA κ m c hc hA).comp
        ((coefficientSobolevOperator period KB - coefficientSobolevOperator period KA).comp
          (pressureSobolevOperator period KB κ m d hd hB)) := by
  apply ContinuousLinearMap.ext
  intro u
  exact pressure_resolvent_apply period KA KB κ m c d hc hd hA hB u

end Euler.SobolevCoefficientPressure
