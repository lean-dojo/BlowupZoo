module

public import BoussinesqBlowup.Boundary.Interfaces.VelocityModes
import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
import PDE.Fluid.Incompressible.HalfPlane.OriginTaylor

/-!
# Cancellation in the shifted boundary kernels at infinity

## Motivation
Does subtracting the origin strain improve the tails of the actual boundary levels?

## The idea
Past all four cutoff squares, the image kernels are untruncated. Apply the planar gradient
expansion, or subtract the mixed Hessian at the origin and use its difference bound.

## Main results
* `symmetrized_truncatedVelocityKernel_eq` (all): remove the cutoff past all four squares.
* `abs_nonsingularKernel_u_le_tail`, `abs_nonsingularKernel_ux_le_tail` (all): corrected tails.

## Relations
Uses `IncompressibleFlow.abs_symmetrizedKernel_gradientKernel_one_sub_le` and
`GreenFunction.abs_symmetrizedKernel_hessianKernel_sub_le`.

## What stays open
Near a shifted pole these tail estimates give no majorant. They do not certify any cell.
-/

@[expose] public noncomputable section

open GreenFunction PotentialTheory.Planar IncompressibleFlow
namespace Boussinesq.BoundaryBlowup

/-- Outside all four shifted cutoff squares, symmetrization uses the uncut kernel. -/
theorem symmetrized_truncatedVelocityKernel_eq (f : VelocityComponent) {a t : ℝ} {y : ℝ^2}
    (hy : y ∈ quadrant) (ht : |a| + t ≤ max (y 0) (y 1)) :
    symmetrizedKernel (truncatedVelocityKernel f t) !₂[a, 0] y =
      symmetrizedKernel (velocityKernel f) !₂[a, 0] y := by
  have h (v w : ℝ) (hv : |v| = y 0) (hw : |w| = y 1) : t ≤ max |a - v| |w| := by
    rcases le_max_iff.mp ht with h₀ | h₁
    · have hd := abs_sub_abs_le_abs_sub v a
      rw [hv, abs_sub_comm v a] at hd
      exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith [abs_nonneg a])
  have h₀ := abs_of_pos hy.1
  have h₁ := abs_of_pos hy.2
  have hm := h _ _ h₀ h₁
  have hp : t ≤ max |a + y 0| |y 1| := by
    simpa only [sub_neg_eq_add] using h (-y 0) (y 1) ((abs_neg _).trans h₀) h₁
  unfold symmetrizedKernel truncatedVelocityKernel
  simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    PDE.Common.coordinateReflection_apply_same,
    PDE.Common.coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide),
    PDE.Common.coordinateReflection_apply_of_ne (1 : Fin 2) 0 (by decide), zero_sub, zero_add,
    abs_neg, sub_neg_eq_add, ite_eq_left hm, ite_eq_left hp]

/-- The signed four-image velocity kernel minus the kernel of the linear origin strain.
The finite-rank approximation is not part of this kernel. -/
def originCorrectedKernel (f : VelocityComponent) (x y : ℝ^2) : ℝ :=
  symmetrizedKernel (velocityKernel f) x y - originCoefficient f x * truncatedStrainKernel 0 y

/-- Outside twice the evaluation radius both signed velocity kernels lose their linear term.
No boundary cutoff or finite-rank modes enter this estimate. -/
theorem abs_originCorrectedKernel_le {f : VelocityComponent} (hf : f = .u ∨ f = .v) {x y : ℝ^2}
    (hy : y ∈ quadrant) (hd : 2 * ‖x‖ ≤ ‖y‖) :
    |originCorrectedKernel f x y| ≤ 32 / Real.pi * ‖x‖ ^ 3 / ‖y‖ ^ 4 := by
  rw [originCorrectedKernel, truncatedStrainKernel, ite_eq_left (hy.1.le.trans (le_max_left ..))]
  rcases hf with rfl | rfl
  · have h := abs_symmetrizedKernel_gradientKernel_one_sub_le (ne_zero_of_mem_quadrant hy) hd
    convert h using 1
    rw [← abs_neg (symmetrizedKernel (gradientKernel 1) x y - _)]
    congr 1
    simp only [symmetrizedKernel, velocityKernel, originCoefficient, strainKernel,
      hessianKernel_zero_one]; ring
  · apply Eq.trans_le _ (abs_symmetrizedKernel_gradientKernel_zero_sub_le
      (ne_zero_of_mem_quadrant hy) hd)
    congr 1
    simp only [symmetrizedKernel, velocityKernel, originCoefficient, strainKernel,
      hessianKernel_zero_one]; ring

/-- Decay of the actual shifted velocity kernel after subtracting its origin strain. -/
theorem abs_nonsingularKernel_u_le_tail {a t : ℝ} {y : ℝ^2} (hy : y ∈ quadrant)
    (ht : |a| + t ≤ max (y 0) (y 1)) (hd : 2 * ‖(!₂[a, 0] : ℝ^2)‖ ≤ ‖y‖) :
    |nonsingularKernel .u a t y| ≤ 32 / Real.pi * ‖(!₂[a, 0] : ℝ^2)‖ ^ 3 / ‖y‖ ^ 4 := by
  simpa only [nonsingularKernel, symmetrized_truncatedVelocityKernel_eq _ hy ht,
    originCorrectedKernel] using abs_originCorrectedKernel_le (f := .u) (Or.inl rfl) hy hd

/-- Decay of the shifted strain kernel from the four-image Lipschitz estimate to the origin. -/
theorem abs_nonsingularKernel_ux_le_tail {a t : ℝ} {y : ℝ^2} (hy : y ∈ quadrant)
    (ht : |a| + t ≤ max (y 0) (y 1)) (hd : 4 * ‖(!₂[a, 0] : ℝ^2)‖ ≤ ‖y‖) :
    |nonsingularKernel .ux a t y| ≤ 8 * ‖(!₂[a, 0] : ℝ^2)‖ / ‖y‖ ^ 3 := by
  have h := abs_symmetrizedKernel_hessianKernel_sub_le 0 1 (b := 0) (ne_zero_of_mem_quadrant hy)
    hd (by simp)
  rw [symmetrizedKernel_zero_one_origin, sub_zero] at h
  rw [nonsingularKernel, symmetrized_truncatedVelocityKernel_eq _ hy ht, truncatedStrainKernel,
    ite_eq_left (hy.1.le.trans (le_max_left ..))]
  have he : symmetrizedKernel (velocityKernel .ux) !₂[a, 0] y - originCoefficient .ux !₂[a, 0] *
      (-(4 / Real.pi) * strainKernel y) = -(symmetrizedKernel (hessianKernel 0 1) !₂[a, 0] y -
        4 * hessianKernel 0 1 y) / Real.pi := by
    simp only [symmetrizedKernel, velocityKernel, originCoefficient, one_mul,
      hessianKernel_zero_one, strainKernel]; ring
  rw [he, abs_div, abs_neg, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
  exact h.trans_eq (by ring)

end Boussinesq.BoundaryBlowup
