module

public import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.BinaryPrices
public import PDE.Analysis.Integration.Rectangle.Grid
import Mathlib.Tactic

/-!
# The corner sampled by the binary elliptic price

## Motivation
Which single inverse-weight value controls a whole quadrant cell?

## The idea
Each radial power decreases with radius and the angular factor decreases with abscissa.
The weight is therefore smallest at the upper right, away from two null axes.

## Main results
* `ae_inv_binaryEllipticWeight_le_corner` (all): the upper-right inverse pays the cell.

## Relations
Uses `binaryEllipticWeight`; `strain_refinedParent_le` accepts the resulting cell caps.

## What stays open
The actual interval operations must enclose the sample and its eventual charge.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory PDE.Analysis

/-- The binary elliptic inverse is almost everywhere no larger than the single value at
the upper-right corner. Each negative power is smallest there; the discarded coordinate
axes have zero area even for a wall-adjacent cell. -/
theorem ae_inv_binaryEllipticWeight_le_corner {l u b v : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b) :
    ∀ᵐ pt ∂volume.restrict (coordinateRectangle l u b v),
      (binaryEllipticWeight pt)⁻¹ ≤ (binaryEllipticWeight !₂[u, v])⁻¹ := by
  have off : ∀ᵐ pt : ℝ^2 ∂volume, pt 0 ≠ 0 := by
    apply ae_iff.mpr; simpa only [not_not] using volume_coordinate_eq (0 : Fin 2) 0
  filter_upwards [ae_restrict_mem (measurableSet_coordinateRectangle ..),
    ae_restrict_of_ae off] with pt mem nonzero
  obtain ⟨hx, hy⟩ := mem_coordinateRectangle.mp mem
  have xpos := lt_of_le_of_ne (hl.trans hx.1) nonzero.symm
  have ypos := hb.trans hy.1
  have upos := xpos.trans_le hx.2
  let corner : ℝ^2 := !₂[u, v]
  have radial : ‖pt‖ ≤ ‖corner‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    exact add_le_add (pow_le_pow_left₀ xpos.le hx.2 2) (pow_le_pow_left₀ ypos hy.2 2)
  have rp : 0 < ‖pt‖ := xpos.trans_le (by
    simpa only [Real.norm_eq_abs, abs_of_pos xpos] using PiLp.norm_apply_le pt 0)
  have rc := rp.trans_le radial
  have middle : 0 ≤ (binaryVorticityMiddleCoeff : ℝ) := by norm_num [binaryVorticityMiddleCoeff]
  have tail : 0 ≤ (binaryVorticityTailCoeff : ℝ) := by norm_num [binaryVorticityTailCoeff]
  change (binaryEllipticWeight pt)⁻¹ ≤ (binaryEllipticWeight corner)⁻¹
  unfold binaryEllipticWeight
  rw [show corner 0 = u from rfl, abs_of_pos xpos, abs_of_pos upos]
  apply inv_anti₀ (by positivity)
  apply add_le_add
  · apply mul_le_mul (Real.rpow_le_rpow_of_nonpos xpos hx.2 (by norm_num)) _ (by positivity)
      (by positivity)
    exact add_le_add (Real.rpow_le_rpow_of_nonpos rp radial (by norm_num))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos rp radial (by norm_num)) middle)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos rp radial
      (by norm_num [binaryVorticityTail])) tail

end Boussinesq.BoundaryBlowup
