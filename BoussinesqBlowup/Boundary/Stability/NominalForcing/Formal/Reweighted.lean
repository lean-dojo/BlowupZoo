module

public import BoussinesqBlowup.Boundary.Stability.AxisMean.Formal.Stream
import Mathlib.Tactic

/-!
# A reweighted product of an axis-vanishing component

## Motivation
Can the smaller vertical transport price bound the actual nonlinearity without bounding two
independent maxima by their product at one point?

## The idea
Move the positive auxiliary weight to the velocity. For the other factor, integrate the mixed
derivative from the axis using the existing stopped-ray comparison with zero strain.

## Main results
* `abs_product_le_reweighted` (all): a common physical product admits a change of weight.
* `abs_vertical_transport_le_min` (all): the raw and stopped prices bound the same transport.

## Relations
Uses `abs_strainFreeRatio_le_rayAverage`; supplies a component of `finiteRankNonlinearBound`.

## What stays open
The enclosures of the exact finite-rank field and of the corrected velocity on the observed mesh.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Analysis.Approximation

/-- Move a positive auxiliary weight to the first factor without changing the product. -/
theorem abs_product_le_reweighted {velocity value weight aux cap residual : ℝ}
    (hw : 0 ≤ weight) (ha : 0 < aux) (first : |velocity| * aux ≤ cap)
    (second : |value| * weight / aux ≤ residual) :
    |velocity * value| * weight ≤ cap * residual := by
  calc |velocity * value| * weight = (|velocity| * aux) * (|value| * weight / aux) := by
         rw [abs_mul]; field_simp
       _ ≤ _ := mul_le_mul first second (div_nonneg (mul_nonneg (abs_nonneg _) hw) ha.le)
         ((mul_nonneg (abs_nonneg _) ha.le).trans first)

/-- The mixed derivative row of an axis-vanishing component and the weighted velocity height
bound the vertical transport at the observation. An independent raw price may improve it. -/
theorem abs_vertical_transport_le_min {field : ℝ^2 → ℝ} {point : ℝ^2} (hp : point ∈ quadrant)
    (regular : ContDiffOn ℝ 2 field {y | 0 ≤ y 1})
    (axis : ∀ y : ℝ^2, y 0 = 0 → 0 < y 1 → field y = 0)
    {velocity weight aux raw cap conversion price : ℝ} {cost : ℝ → ℝ}
    (hw : 0 ≤ weight) (ha : 0 < aux)
    (direct : |velocity * partialDerivWithin 1 field {y | 0 ≤ y 1} point| * weight ≤ raw)
    (first : |velocity| * aux ≤ cap) (ratio : point 0 * weight / aux ≤ conversion)
    (stopped : RayAverageBound cost (point 0) price)
    (mixed : ∀ t, 0 < t → |partialDerivWithin 0 (partialDerivWithin 1 field {y | 0 ≤ y 1})
      {y | 0 ≤ y 1} (coordinateLine 0 point t)| ≤ cost t) :
    |velocity * partialDerivWithin 1 field {y | 0 ≤ y 1} point| * weight ≤
      min raw (cap * (conversion * price)) := by
  apply le_min direct
  apply abs_product_le_reweighted hw ha first
  let value := partialDerivWithin 1 field {y | 0 ≤ y 1} point
  have average := abs_strainFreeRatio_le_rayAverage (stream := field) 0 hp regular axis
    (strain := 0) stopped (fun t ht ↦ by simpa [streamVelocity] using mixed t ht)
  change |(-value - 0 * point 0) / point 0| ≤ price at average
  simp only [zero_mul, sub_zero, neg_div, abs_neg] at average
  calc |value| * weight / aux = (point 0 * weight / aux) * |value / point 0| := by
         rw [abs_div, abs_of_pos hp.1]; field_simp [hp.1.ne']
       _ ≤ _ := mul_le_mul ratio average (abs_nonneg _) ((div_nonneg (mul_nonneg hp.1.le hw)
         ha.le).trans ratio)

end Boussinesq.BoundaryBlowup
