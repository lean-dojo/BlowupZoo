module

public import Upstream.PDEAtlas.Analysis.Approximation.InversePowerCell
public import PDE.Analysis.Integration.Rectangle.MixedPrimitive
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
public import BoussinesqBlowup.Boundary.Interfaces.VelocityModes
public import BoussinesqBlowup.Boundary.Interfaces.Constants

/-!
# The origin functional on a bulk source cell

## Motivation
What does a bulk source cell pay for the normalized origin kernel?

## The idea
The quartic kernel is the real part of an inverse fourth power. Its pure second derivatives cost
at most 120 divided by π and the sixth power of the pole distance. The integrated error has
divisor 12. Coordinate invariance of volume transfers the price to the quadrant integral.

## Main results
* `originKernel_bulkCell_le` (all): the absolute integral is at most `originBulkCellCharge`.
* `originKernel_bulkCell_mass_le` (all): the same price bounds the quadrant kernel mass.

## Relations
Uses `inversePower_cell_trapezoid` and `measurePreserving_planeEquiv`; the result supplies a
bulk channel for `VelocityModeParameters.weighted_approx_le_of_cell_channels`.

## What stays open
This does not price the excluded origin square or certify the archived rounding or sums.
-/

public section

open MeasureTheory Set Complex

open PDE.Analysis

namespace Boussinesq.BoundaryBlowup

private theorem originKernel_complex_pair (x y : ℝ) :
    originKernel !₂[x, y] = (((6 / Real.pi : ℝ) : ℂ) * I *
      (((x : ℂ) + (y : ℂ) * I) ^ 4)⁻¹).re := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hn : Complex.normSq z = x ^ 2 + y ^ 2 := by simp [z, Complex.normSq_apply, pow_two]
  have him : (z ^ 4).im = 4 * x * y * (x ^ 2 - y ^ 2) := by
    simp [z, pow_succ, Complex.mul_im, Complex.mul_re]; ring
  have hr : ‖!₂[x, y]‖ ^ 8 = (x ^ 2 + y ^ 2) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, EuclideanSpace.norm_sq_fin_two]; rfl
  change 2 * (12 * x * y * (x ^ 2 - y ^ 2) / ‖!₂[x, y]‖ ^ 8) / Real.pi =
    (((6 / Real.pi : ℝ) : ℂ) * I * (z ^ 4)⁻¹).re
  rw [hr]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.inv_im, map_pow, him, hn, mul_zero, zero_mul,
    mul_one, zero_sub, sub_zero, add_zero]
  ring

/-- Area times the absolute corner mean plus the normalized quadratic bulk remainder. -/
noncomputable def originBulkCellCharge (a b c d : ℝ) : ℝ :=
  let K := fun (x y : ℝ) ↦ originKernel !₂[x, y]
  (b - a) * (d - c) * ((|K a c| + |K a d| + |K b c| + |K b d|) / 4 +
      originBulkQuadratureFactor * ((b - a) ^ 2 + (d - c) ^ 2) / ((a ^ 2 + c ^ 2) ^ 3 * Real.pi))

/-- The normalized origin kernel is bounded on a bulk rectangle by its absolute corner mean
and the quadratic cell-width correction. The deleted origin square is not a bulk cell. -/
theorem originKernel_bulkCell_le {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a < b) (hcd : c < d) (hpos : 0 < a ^ 2 + c ^ 2) :
    ∫ p in Icc a b ×ˢ Icc c d, |originKernel !₂[p.1, p.2]| ≤ originBulkCellCharge a b c d := by
  have sep (u : ℝ) (hu : u ∈ Icc a b) (v : ℝ) (hv : v ∈ Icc c d) :
      Real.sqrt (a ^ 2 + c ^ 2) ≤ ‖(u : ℂ) + (v : ℂ) * I‖ := by
    apply (Real.sqrt_le_iff).2 ⟨norm_nonneg _, ?_⟩
    rw [Complex.sq_norm]
    simpa [Complex.normSq_apply, sq] using add_le_add (pow_le_pow_left₀ ha hu.1 2)
      (pow_le_pow_left₀ hc hv.1 2)
  have h := PDE.Analysis.Approximation.inversePower_cell_trapezoid
    (((6 / Real.pi : ℝ) : ℂ) * I) 4 hab hcd (Real.sqrt_pos.2 hpos) sep
  have hs : Real.sqrt (a ^ 2 + c ^ 2) ^ 6 = (a ^ 2 + c ^ 2) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt hpos.le]
  dsimp only at h
  simp only [← originKernel_complex_pair, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num : 0 < (6:ℝ)) Real.pi_pos)] at h
  apply h.trans_eq
  dsimp only [originBulkCellCharge]
  norm_num [originBulkQuadratureFactor]
  rw [hs, mul_comm ((a ^ 2 + c ^ 2) ^ 3) Real.pi, div_mul_eq_div_div]
  ring


/-- The ordinary bulk price pays the nonnegative kernel mass on the planar source cell. -/
theorem originKernel_bulkCell_mass_le {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a < b) (hcd : c < d) (hpos : 0 < a ^ 2 + c ^ 2) :
    ∫⁻ y in coordinateRectangle a b c d, ‖originKernel y‖ₑ ∂volume.restrict quadrant ≤
      ENNReal.ofReal (originBulkCellCharge a b c d) := by
  let K := fun (x y : ℝ) ↦ originKernel !₂[x, y]
  let R := Icc a b ×ˢ Icc c d
  have hn (p : ℝ × ℝ) (hp : p ∈ R) : (p.1 : ℂ) + (p.2 : ℂ) * I ≠ 0 := by
    intro h
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    simp at hx hy
    obtain ⟨hu, hv⟩ := hp
    have := hu.1; have := hv.1
    nlinarith [sq_nonneg a, sq_nonneg c]
  have hcon : ContinuousOn (fun p : ℝ × ℝ ↦ |K p.1 p.2|) R := by
    intro p hp
    simp only [K, originKernel_complex_pair]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact pow_ne_zero _ (hn p hp))
  apply (lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self _) le_rfl).trans
  have he := measurePreserving_planeEquiv.setLIntegral_comp_preimage_emb
    planeEquiv.measurableEmbedding
    (fun p ↦ ENNReal.ofReal |originKernel (planeEquiv.symm p)|) R
  simp only [MeasurableEquiv.symm_apply_apply, planeEquiv_symm_apply, ← Real.norm_eq_abs,
    ofReal_norm] at he
  rw [show coordinateRectangle a b c d = planeEquiv ⁻¹' R from rfl, he]
  have hi : IntegrableOn (fun p : ℝ × ℝ ↦ |K p.1 p.2|) R volume :=
    hcon.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hb := ENNReal.ofReal_le_ofReal (originKernel_bulkCell_le ha hc hab hcd hpos)
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)] at hb
  simpa only [Real.norm_eq_abs, ← ofReal_norm] using hb

end Boussinesq.BoundaryBlowup
