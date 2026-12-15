module

public import PDE.Analysis.Calculus.AxialPowerBounds

/-!
# Signed transport of axial and radial powers

## Motivation
Which terms survive division by a sum of powers with a common axial exponent?

## The idea
Differentiate each summand off the axis and collect the axial and radial contributions
before division. Neither the velocity nor the radial exponents need a prescribed sign.

## Main results
* `fderiv_common_axial_sum_div` (all): the logarithmic derivative in any direction.

## Relations
Uses `partialDeriv_axialPower` and `hasFDerivAt_axialPowerSum`; applied in `Damping`.

## What stays open
No bound for a velocity is assumed or obtained.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- A single axial and radial power has two signed transport contributions. -/
theorem fderiv_axialPower_apply_transport {dim : ℕ} (axis : Fin dim) (ax rad : ℝ)
    {point : EuclideanSpace ℝ (Fin dim)} (velocity : EuclideanSpace ℝ (Fin dim))
    (hoff : point axis ≠ 0) :
    fderiv ℝ (axialPower axis ax rad) point velocity =
      (ax / point axis * velocity axis + rad * ((∑ j, point j * velocity j) / ‖point‖ ^ 2)) *
        axialPower axis ax rad point := by
  rw [PDE.fderiv_apply_eq_sum_partialDeriv_mul]
  simp_rw [partialDeriv_axialPower axis _ ax rad hoff]
  calc _ = ∑ j, ((if j = axis then ax / point axis * velocity j else 0) +
          (rad / ‖point‖ ^ 2) * (point j * velocity j)) * axialPower axis ax rad point := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring

/-- A common axial exponent contributes once; radial exponents contribute their weighted mean. -/
theorem fderiv_common_axial_sum_div {dim : ℕ} {ι : Type*} [Fintype ι] (axis : Fin dim)
    (coeff exponent : ι → ℝ) (ax : ℝ) {point : EuclideanSpace ℝ (Fin dim)}
    (velocity : EuclideanSpace ℝ (Fin dim)) (hoff : point axis ≠ 0)
    (hw : (∑ k, coeff k * ‖point‖ ^ exponent k) ≠ 0) :
    fderiv ℝ (axialPowerSum axis coeff (fun _ ↦ ax) exponent) point velocity /
      axialPowerSum axis coeff (fun _ ↦ ax) exponent point =
        ax / point axis * velocity axis + ((∑ j, point j * velocity j) / ‖point‖ ^ 2) *
          ((∑ k, coeff k * exponent k * ‖point‖ ^ exponent k) /
            ∑ k, coeff k * ‖point‖ ^ exponent k) := by
  rw [(hasFDerivAt_axialPowerSum axis coeff (fun _ ↦ ax) exponent hoff).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, fderiv_axialPower_apply_transport axis _ _ _ hoff,
    axialPowerSum, axialPower]
  let mass := ∑ k, coeff k * ‖point‖ ^ exponent k
  let moment := ∑ k, coeff k * exponent k * ‖point‖ ^ exponent k
  let normal := ax / point axis * velocity axis
  let radial := (∑ j, point j * velocity j) / ‖point‖ ^ 2
  let side := |point axis| ^ ax
  have hd : ∑ k, coeff k * (side * ‖point‖ ^ exponent k) = side * mass := by
    unfold mass; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have num : ∑ k, coeff k * ((normal + exponent k * radial) * (side * ‖point‖ ^ exponent k)) =
      side * (normal * mass + radial * moment) := by
    unfold mass moment
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  rw [num, hd]
  have hs : side ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hoff) ax).ne'
  change _ = normal + radial * (moment / mass)
  field_simp [hs, show mass ≠ 0 from hw]

end PDE.Analysis
