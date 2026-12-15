module

public import BoussinesqBlowup.Boundary.Interfaces.FarFieldCertificates
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import PDE.Analysis.Calculus.CoordinatePaths

/-!
# The frozen axis row outside a finite square

## Motivation
Where can a horizontal derivative of the exterior residual be integrated from its zero trace?

## The idea
Above the square the whole segment stays exterior. Interpolate the height of the weighted
residual with its horizontal derivative there. On the right use the height and the positive
distance from the axis instead. Both prices must fit the allowance used by the signed check.

## Main results
* `FrozenProfile.axisRow_of_square_tables` (all): three regions give the undivided (D.5) row.

## Relations
Uses `PDE.Analysis.abs_sub_div_sqrt_le_sqrt_mul`; supplies `FrozenResidualChecks.axis`.

## What stays open
No numerical assertion that the corrected price fits the exterior stability margin.
-/

public noncomputable section

open PDE Set
namespace Boussinesq.BoundaryBlowup

/-- A height and a slope of the same weighted first component suffice above the last square.
To its right the height alone pays. The compact check includes the sides and the corner. -/
theorem FrozenProfile.axisRow_of_square_tables (P : FrozenProfile) (A : VelocityApproximation)
    (price : ℝ^2 → ℝ) {radius height slope : ℝ} (hr : 0 < radius) (hv : 0 ≤ height)
    (hs : 0 ≤ slope) :
    let field := fun x ↦ (P.localResidual A).omega x * holderWeight 0 x
    let line := fun y h : ℝ ↦ field !₂[h, y]
    (∀ x ∈ boxRegion radius, |field x| ≤ price x * √(x 0)) →
    (∀ x ∈ farRegion radius, |field x| ≤ height) →
    (∀ x ∈ quadrant, radius < x 1 → line (x 1) 0 = 0 ∧
      ContinuousOn (line (x 1)) (Icc 0 (x 0)) ∧ DifferentiableOn ℝ (line (x 1)) (Ioo 0 (x 0)) ∧
      (∀ h ∈ Ioo 0 (x 0), |deriv (line (x 1)) h| ≤ slope) ∧ √(height * slope) ≤ price x) →
    (∀ x ∈ quadrant, radius < x 0 → x 1 ≤ radius → height / √radius ≤ price x) →
    ∀ x ∈ quadrant, |(P.localResidual A).omega x| * holderWeight 0 x ≤ price x * √(x 0) := by
  intro field line compact exterior top right x hx
  have hpos : 0 < x 0 := hx.1
  have hroot := Real.sqrt_pos.2 hpos
  have liftPrice : |(P.localResidual A).omega x| * holderWeight 0 x ≤ |field x| := by
    rw [show field x = _ from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
  apply liftPrice.trans
  by_cases above : radius < x 1
  · obtain ⟨zero, cont, diff, bound, paid⟩ := top x hx above
    obtain ⟨atPoint, inside, secant⟩ := exists_deriv_eq_slope _ hpos cont diff
    have eta : !₂[x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    have endpoint : line (x 1) (x 0) = field x := congrArg field eta
    have lip := bound atPoint inside
    rw [secant, zero, endpoint, sub_zero, sub_zero, abs_div, abs_of_pos hpos,
      div_le_iff₀ hpos] at lip
    have interp := PDE.Analysis.abs_sub_div_sqrt_le_sqrt_mul (f := line (x 1)) (x := x 0)
      (z := 0) hv hs (by simpa [zero, endpoint, Real.norm_eq_abs] using exterior x ⟨hx, .inr above⟩)
      (by simpa [zero, endpoint, Real.norm_eq_abs, abs_of_pos hpos] using lip)
    apply (div_le_iff₀ hroot).mp
    exact le_trans (by simpa [zero, endpoint, Real.norm_eq_abs, abs_of_pos hpos] using interp) paid
  · by_cases beyond : radius < x 0
    · apply (div_le_iff₀ hroot).mp
      exact ((div_le_div_of_nonneg_right (exterior x ⟨hx, .inl beyond⟩) hroot.le).trans
        (div_le_div_of_nonneg_left hv (Real.sqrt_pos.2 hr) (Real.sqrt_le_sqrt beyond.le))).trans
        (right x hx beyond (le_of_not_gt above))
    · exact compact x ⟨hx, le_of_not_gt beyond, le_of_not_gt above⟩

end Boussinesq.BoundaryBlowup
