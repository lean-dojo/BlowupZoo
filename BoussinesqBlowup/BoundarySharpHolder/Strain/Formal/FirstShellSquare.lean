module

public import BoussinesqBlowup.Boundary.Interfaces.Weights
public import BoussinesqBlowup.Boundary.Interfaces.Norms
public import Upstream.PDEAtlas.Analysis.Integration.RadialRectangle
import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The analytic price of the first source square

## Motivation
Does the analytic singular-square charge of Part II §4.4.1 cover the physical strain kernel?

## The idea
The leading elliptic weight cancels two inverse powers of the radius. The inequality
`2xy ≤ x²+y²` leaves just twice the square root of the horizontal coordinate. Integrate it
on the square and compare with the writer's circumscribed-disk price.

## Main results
* `ellipticInv_le_strainSquareWeight` (all): the required pointwise inverse-weight estimate.
* `lintegral_strain_le_firstRectangle` (all): the rectangle bound before division by π.
* `lintegral_strain_le_analyticSquare` (all): the analytic charge on a square.
* `lintegral_strain_le_secondChild` (all): the second child's price can pay for both children.
* `firstShell_diagonal_height` (all): the positive diagonal witness for that price.

## Relations
Uses `PDE.Analysis.setIntegral_coordinateRectangle` and `ellipticWeight`.
The first tagged mode of `VelocityModeParameters.far_shell_masses` uses this square.

## What stays open
The annular cells, the competing refined table and the actual accumulated source heights.
-/

public noncomputable section

open MeasureTheory Real Set PDE.Analysis
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- Any weight dominating the leading singular term has the required inverse bound. -/
theorem inv_le_strainSquareWeight_of_leading {pt : ℝ^2} (hq : pt ∈ quadrant) {weight : ℝ}
    (lead : |pt 0| ^ (-(1 / 2) : ℝ) * ‖pt‖ ^ (-2 : ℝ) ≤ weight) :
    weight⁻¹ ≤ √(pt 0) * ‖pt‖ ^ 2 := by
  have hr := norm_pos_iff.mpr (ne_zero_of_mem_quadrant hq)
  have hs := Real.sqrt_pos.mpr hq.1
  rw [abs_of_pos hq.1, Real.rpow_neg hq.1.le, ← Real.sqrt_eq_rpow,
    Real.rpow_neg hr.le, Real.rpow_two, ← mul_inv] at lead
  simpa using inv_anti₀ (by positivity : 0 < (√(pt 0) * ‖pt‖ ^ 2)⁻¹) lead

/-- The elliptic weight of (C.2) dominates the leading singular term. -/
theorem ellipticInv_le_strainSquareWeight {pt : ℝ^2} (hq : pt ∈ quadrant) :
    (ellipticWeight pt)⁻¹ ≤ √(pt 0) * ‖pt‖ ^ 2 := by
  apply inv_le_strainSquareWeight_of_leading hq
  unfold ellipticWeight
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Integrating only in the first coordinate gives the physical charge on an origin rectangle,
without evaluating the singular kernel at its corner. -/
theorem lintegral_strain_le_firstRectangle {cell : Set (ℝ^2)} {width height : ℝ}
    (hw : 0 ≤ width) (hh : 0 ≤ height) (hsub : cell ⊆ coordinateRectangle 0 width 0 height)
    (hq : ∀ᵐ pt ∂volume.restrict cell, pt ∈ quadrant) {invWeight : ℝ^2 → ℝ}
    (hweight : ∀ᵐ pt ∂volume.restrict cell, invWeight pt ≤ √(pt 0) * ‖pt‖ ^ 2) :
    (∫⁻ pt in cell, ENNReal.ofReal (4 * strainKernel pt * invWeight pt)) ≤
      ENNReal.ofReal (4 / 3 * height * width ^ (3 / 2 : ℝ)) := by
  let major := fun pt : ℝ^2 ↦ 2 * √(pt 0)
  have cont : Continuous major := by dsimp [major]; fun_prop
  calc
    _ ≤ ∫⁻ pt in cell, ENNReal.ofReal (major pt) := by
      apply lintegral_mono_ae
      filter_upwards [hq, hweight] with pt pos bound
      apply ENNReal.ofReal_le_ofReal
      have hr := norm_pos_iff.mpr (ne_zero_of_mem_quadrant pos)
      have hxy : 2 * pt 0 * pt 1 ≤ ‖pt‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_nonneg (pt 0 - pt 1)]
      unfold strainKernel
      calc
        _ ≤ 4 * (pt 0 * pt 1 / ‖pt‖ ^ 4) * (√(pt 0) * ‖pt‖ ^ 2) :=
          mul_le_mul_of_nonneg_left bound (by have := pos.1; have := pos.2; positivity)
        _ = (2 * pt 0 * pt 1 / ‖pt‖ ^ 2) * (2 * √(pt 0)) := by field_simp; ring
        _ ≤ major pt := by
          dsimp [major]
          exact mul_le_of_le_one_left (by positivity)
            ((div_le_one (by positivity)).mpr hxy)
    _ ≤ ∫⁻ pt in coordinateRectangle 0 width 0 height, ENNReal.ofReal (major pt) :=
      lintegral_mono_set hsub
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (cont.continuousOn.integrableOn_compact (isCompact_coordinateRectangle _ _ _ _))
        (Filter.Eventually.of_forall fun pt ↦ show 0 ≤ major pt by dsimp [major]; positivity),
        setIntegral_coordinateRectangle hw hh cont.continuousOn]
      congr 1
      change (∫ x in 0..width, ∫ _ in (0 : ℝ)..height, 2 * √x) = _
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      simp_rw [Real.sqrt_eq_rpow]
      rw [integral_rpow (Or.inl (by norm_num)), show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero]
      ring

/-- The writer's analytic strain charge pays the first square, whether used as the whole
endpoint price or just on the core removed from an annular quadrature. -/
theorem lintegral_strain_le_analyticSquare {cell : Set (ℝ^2)} {side : ℝ} (hs : 0 ≤ side)
    (hsub : cell ⊆ coordinateRectangle 0 side 0 side)
    (hq : ∀ᵐ pt ∂volume.restrict cell, pt ∈ quadrant) {invWeight : ℝ^2 → ℝ}
    (hweight : ∀ᵐ pt ∂volume.restrict cell, invWeight pt ≤ √(pt 0) * ‖pt‖ ^ 2) :
    (∫⁻ pt in cell, ENNReal.ofReal (4 * strainKernel pt * invWeight pt)) ≤
      ENNReal.ofReal (16 / 25 * (√2 * side) ^ (5 / 2 : ℝ)) := by
  apply (lintegral_strain_le_firstRectangle hs hs hsub hq hweight).trans
  apply ENNReal.ofReal_le_ofReal
  rw [show 4 / 3 * side * side ^ (3 / 2 : ℝ) = 4 / 3 * side ^ (5 / 2 : ℝ) by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
      Real.rpow_add_of_nonneg hs (by norm_num) (by norm_num), Real.rpow_one]; ring,
    Real.mul_rpow (Real.sqrt_nonneg _) hs, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs _)
  have pp : 0 ≤ (√2 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have fourth : ((√2 : ℝ) ^ (5 / 2 : ℝ)) ^ 4 = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
    norm_num [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have threshold : (25 / 12 : ℝ) ≤ (√2 : ℝ) ^ (5 / 2 : ℝ) := by
    by_contra! low
    have := pow_lt_pow_left₀ low pp (by decide : 4 ≠ 0)
    rw [fourth] at this
    norm_num at this
  linarith

/-- One off-origin price `8U` pays both first children, even when the singular child gives no
usable local bound. Both lie in the same coarse source-height cell. -/
theorem lintegral_strain_le_secondChild {cell : Set (ℝ^2)} {step cap : ℝ} (hs : 0 ≤ step)
    (hsub : cell ⊆ coordinateRectangle 0 (2 * step) 0 step)
    (hq : ∀ᵐ pt ∂volume.restrict cell, pt ∈ quadrant) {invWeight : ℝ^2 → ℝ}
    (hweight : ∀ᵐ pt ∂volume.restrict cell, invWeight pt ≤ √(pt 0) * ‖pt‖ ^ 2)
    (hcap : step ^ (5 / 2 : ℝ) / 2 ≤ cap) :
    (∫⁻ pt in cell, ENNReal.ofReal (4 * strainKernel pt * invWeight pt)) ≤
      ENNReal.ofReal (8 * cap) := by
  apply (lintegral_strain_le_firstRectangle (by positivity) hs hsub hq hweight).trans
  apply ENNReal.ofReal_le_ofReal
  have factor : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have square : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [sq_nonneg ((2 : ℝ) ^ (3 / 2 : ℝ) - 3)]
  rw [Real.mul_rpow (by norm_num) hs]
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
    Real.rpow_add_of_nonneg hs (by norm_num) (by norm_num),
    Real.rpow_one] at hcap
  nlinarith only [mul_le_mul_of_nonneg_right factor
    (mul_nonneg hs (Real.rpow_nonneg hs (3 / 2 : ℝ))), hcap]

/-- For either elliptic weight, a cap on its inverse at the diagonal supplies the required
neighbor height. Only the sum of the two lower-order coefficients and the exponent range enter. -/
theorem firstShell_diagonal_height {step radius middle tail exponent cap : ℝ}
    (hs : 0 < step) (small : step ≤ 1) (hr : step ≤ radius)
    (hm : 0 ≤ middle) (ht : 0 ≤ tail) (combined : middle + tail ≤ 1)
    (expLo : -(5 / 2 : ℝ) ≤ exponent) (expHi : exponent ≤ 0)
    (sample : (step ^ (-(1 / 2) : ℝ) * (radius ^ (-2 : ℝ) + middle * radius ^ (-(1 / 2) : ℝ)) +
      tail * radius ^ exponent)⁻¹ ≤ cap) : step ^ (5 / 2 : ℝ) / 2 ≤ cap := by
  have rpos := hs.trans_le hr
  let top := step ^ (-(5 / 2) : ℝ)
  have lead : step ^ (-(1 / 2) : ℝ) * radius ^ (-2 : ℝ) ≤ top := by
    calc _ ≤ step ^ (-(1 / 2) : ℝ) * step ^ (-2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hs.le _)
          exact Real.rpow_le_rpow_of_nonpos hs hr (by norm_num)
         _ = _ := by rw [← Real.rpow_add hs]; norm_num [top]
  have mid : step ^ (-(1 / 2) : ℝ) * radius ^ (-(1 / 2) : ℝ) ≤ top := by
    calc _ ≤ step ^ (-(1 / 2) : ℝ) * step ^ (-(1 / 2) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hs.le _)
          exact Real.rpow_le_rpow_of_nonpos hs hr (by norm_num)
         _ ≤ _ := by
           rw [← Real.rpow_add hs]
           exact Real.rpow_le_rpow_of_exponent_ge hs small (by norm_num)
  have last := (Real.rpow_le_rpow_of_nonpos hs hr expHi).trans
    (Real.rpow_le_rpow_of_exponent_ge hs small expLo)
  have htop : 0 < top := Real.rpow_pos_of_pos hs _
  have upper : step ^ (-(1 / 2) : ℝ) * (radius ^ (-2 : ℝ) + middle * radius ^ (-(1 / 2) : ℝ)) +
      tail * radius ^ exponent ≤ 2 * top := by
    nlinarith only [lead, mul_le_mul_of_nonneg_left mid hm, mul_le_mul_of_nonneg_left last ht,
      mul_le_mul_of_nonneg_right combined htop.le]
  have := (inv_anti₀ (by positivity) upper).trans sample
  simpa [top, Real.rpow_neg hs.le, div_eq_mul_inv, mul_comm] using this

end Boussinesq.BoundaryBlowup
