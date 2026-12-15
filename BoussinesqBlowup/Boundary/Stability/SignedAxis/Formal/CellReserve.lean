module

public import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.Uniform
public import Upstream.PDEAtlas.Analysis.InnerProductSpace.RadialSpeed

/-!
# The signed axis test from Cartesian cell endpoints

## Motivation
Can a finite cell comparison pay the radial slope error using only the two coordinate velocities?

## The idea
Bound the radial speed between the smaller lower endpoint and the larger upper endpoint of the
coordinate dilations. Only one of the positive and negative radial losses is charged. Subtract
the horizontal dilation using its lower endpoint, just as in the normalized axis row.

## Main results
* `FrozenProfile.dampingCoefficient_axis_of_cell_endpoints` (all): the physical margin from
  four signed velocity endpoints and a rounded same-cell reserve, at every off-wall point.
* `FrozenProfile.axisCellDamping_spec` (all): one chosen cell entry serves both comparisons.

## Relations
Uses `radial_dilation_mem_Icc`, `signed_cost_le_endpoint_max` and
`dampingCoefficient_axis_of_reserve`.

## What stays open
A positive rounded cell margin need not cover this reserve plus the target rate.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- The larger of the two possible rounding losses on one cell. -/
def axisCellLoss (lower upper : Fin 2 → ℝ) : ℝ := (axisSlopeRoundingShift : ℝ) *
  max ((axisSlopeLossFactors.1 : ℝ) * max (max (upper 0) (upper 1)) 0)
    ((axisSlopeLossFactors.2 : ℝ) * max (-min (lower 0) (lower 1)) 0)

/-- A signed test using only the four coordinate endpoints in the axis cell. Its lower
margin must pay both the prescribed rate and the larger one-sided rounding loss. -/
theorem FrozenProfile.dampingCoefficient_axis_of_cell_endpoints (P : FrozenProfile) {x : ℝ^2}
    (hx : x ∈ quadrant) (lower upper : Fin 2 → ℝ) (rounded cost rate : ℝ)
    (hvel : ∀ j, P.numericalTransport x j / x j ∈ Set.Icc (lower j) (upper j))
    (hrad : P.numericalVorticityRate + ((∑ j, x j * P.numericalTransport x j) / ‖x‖ ^ 2) *
      axisRadialSlope true ‖x‖ ≤ rounded)
    (reserve : rate + axisCellLoss lower upper ≤ -rounded + lower 0 / 2 - cost) :
    P.dampingCoefficient 0 axisWeight x + cost ≤ -rate := by
  apply P.dampingCoefficient_axis_of_reserve hx.1.ne' rounded (lower 0) cost rate hrad (hvel 0).1
  have hradial := PDE.Analysis.radial_dilation_mem_Icc
    (velocity := fun j ↦ P.numericalTransport x j)
    (lower := min (lower 0) (lower 1)) (upper := max (upper 0) (upper 1))
    (show x ≠ 0 by rintro rfl; simpa using hx.1) (fun j _ ↦ by
      fin_cases j
      · exact ⟨(min_le_left _ _).trans (hvel 0).1, (hvel 0).2.trans (le_max_left _ _)⟩
      · exact ⟨(min_le_right _ _).trans (hvel 1).1, (hvel 1).2.trans (le_max_right _ _)⟩)
  have loss := PDE.Analysis.signed_cost_le_endpoint_max hradial
    (show 0 ≤ (axisSlopeLossFactors.1 : ℝ) by norm_num [axisSlopeLossFactors])
    (show 0 ≤ (axisSlopeLossFactors.2 : ℝ) by norm_num [axisSlopeLossFactors])
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left loss
    (show 0 ≤ (axisSlopeRoundingShift : ℝ) by
      norm_num [axisSlopeRoundingShift, binaryVorticityTail]))).trans reserve

/-- Given a verified reserve, choose the cell table once. Its entry bounds the physical
damping and leaves enough room for the cost, without using any independently supplied table. -/
theorem FrozenProfile.axisCellDamping_spec (P : FrozenProfile) {x : ℝ^2} (hx : x ∈ quadrant)
    (lower upper : Fin 2 → ℝ) (rounded cost rate : ℝ)
    (hvel : ∀ j, P.numericalTransport x j / x j ∈ Set.Icc (lower j) (upper j))
    (hrad : P.numericalVorticityRate + ((∑ j, x j * P.numericalTransport x j) / ‖x‖ ^ 2) *
      axisRadialSlope true ‖x‖ ≤ rounded)
    (reserve : rate + axisCellLoss lower upper ≤ -rounded + lower 0 / 2 - cost) :
    let entry := rounded - lower 0 / 2 + axisCellLoss lower upper
    P.dampingCoefficient 0 axisWeight x ≤ entry ∧ rate ≤ -entry - cost := by
  dsimp only
  have h := P.dampingCoefficient_axis_of_cell_endpoints hx lower upper rounded 0
    (-(rounded - lower 0 / 2 + axisCellLoss lower upper)) hvel hrad (by linarith)
  exact ⟨by linarith only [h], by linarith only [reserve]⟩

end Boussinesq.BoundaryBlowup
