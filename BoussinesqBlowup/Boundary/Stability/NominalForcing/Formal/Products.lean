module

public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.Reweighted
public import BoussinesqBlowup.Boundary.Stability.NonlinearSupBounds
import Mathlib.Tactic

/-!
# The physical product row for the finite-rank forcing

## Motivation
Can each transport and stretching product keep its own least valid price?

## The idea
Apply the existing triangle estimate to exact heights at the observation. Multiply by its
weight, distribute it over the sum and spend one price on each product.

## Main results
* `abs_stretch_le_min` (all): both reweighted prices and the raw price bound one product.
* `abs_jetCorrectedVelocityTerm_le_products` (all): the physical sum bounds every component.

## Relations
Uses `RayAverageBound.abs_div_le` and `abs_jetCorrectedVelocityTerm_le`.

## What stays open
The numerical enclosures of the exact products at the same site, history and relaxation.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Analysis.Approximation Set

/-- Bound the same stretching product by its raw price and both reweighted alternatives. -/
theorem abs_stretch_le_min {field deriv cost : ℝ → ℝ} {point price : ℝ}
    (hp : 0 < point) (zero : field 0 = 0) (cont : ContinuousOn field (Ici 0))
    (diff : ∀ t, 0 < t → HasDerivAt field (deriv t) t)
    (slope : ∀ t, 0 < t → |deriv t| ≤ cost t) (stopped : RayAverageBound cost point price)
    {factor weight aux raw cap conversion plain : ℝ} (hw : 0 ≤ weight) (ha : 0 < aux)
    (direct : |factor * field point| * weight ≤ raw) (first : |factor| * aux ≤ cap)
    (ratio : point * weight / aux ≤ conversion) (height : |field point| * weight / aux ≤ plain) :
    |factor * field point| * weight ≤ min raw (cap * min (conversion * price) plain) := by
  apply le_min direct
  apply abs_product_le_reweighted hw ha first
  apply le_min _ height
  calc |field point| * weight / aux = (point * weight / aux) * |field point / point| := by
         rw [abs_div, abs_of_pos hp]; field_simp [hp.ne']
       _ ≤ _ := mul_le_mul ratio (stopped.abs_div_le hp zero cont diff slope) (abs_nonneg _)
         ((div_nonneg (mul_nonneg hp.le hw) ha.le).trans ratio)

/-- The weighted transport, strain-flow and stretch prices bound the exact jet-corrected
forcing at their common observation. No separately maximized velocity or range is priced. -/
theorem abs_jetCorrectedVelocityTerm_le_products (velocity : VelocityComponent → ℝ^2 → ℝ)
    (strain : ℝ) (range : PerturbationState) (point : ℝ^2) (component : Fin 3)
    {weight horizontal vertical mode stretch : ℝ} (hw : 0 ≤ weight)
    (ht : |strainFreePart velocity strain .u point *
      partialDerivWithin 0 (range.component component) {y | 0 ≤ y 1} point| * weight ≤ horizontal)
    (hv : |strainFreePart velocity strain .v point *
      partialDerivWithin 1 (range.component component) {y | 0 ≤ y 1} point| * weight ≤ vertical)
    (hm : |strain * (strainFlowTerm range).component component point| * weight ≤ mode)
    (hs : ![0, |strainFreePart velocity strain .ux point * range.component 1 point| +
      |velocity .vx point * range.component 2 point|,
      |velocity .uy point * range.component 1 point| +
      |strainFreePart velocity strain .ux point * range.component 2 point|] component * weight ≤
        stretch) :
    |(jetCorrectedVelocityTerm velocity strain range).component component point| * weight ≤
      horizontal + vertical + mode + stretch := by
  let vel := strainFreePart velocity strain
  have triangle := abs_jetCorrectedVelocityTerm_le (U := velocity) (c := strain) (W₂ := range)
    (x := point) (k := ![|vel .ux point|, |velocity .vx point|, |velocity .uy point|])
    (r := ![|vel .u point|, |vel .v point|]) le_rfl ⟨le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) component
  apply (mul_le_mul_of_nonneg_right triangle hw).trans
  simp only [abs_mul] at ht hv hm hs
  fin_cases component <;>
    simp only [finiteRankNonlinearBound, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, add_mul, vel, zero_mul] at * <;> linarith

end Boussinesq.BoundaryBlowup
