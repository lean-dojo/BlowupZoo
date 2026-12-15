module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.GradientMass
public import Upstream.PDEAtlas.Analysis.Integration.RadialRectangle
import BoussinesqBlowup.Boundary.Stability.StrainForcing

/-!
# A single uncut strain budget for a quadrant rectangle

## Motivation
Can a single integral cover every inner cell where the cheaper transport price drops stretching?

## The idea
The leading gradient weight cancels three powers of the kernel radius. Integrate the remaining
mixed radial moment exactly. With bounds for both velocity quotients as well, the same moment
prices the full signed kernel, independently of either clipped price.

## Main results
* `lintegral_strain_mass_le_rectangle` (family): one mass for any affected part of a rectangle.
* `lintegral_full_strain_le_rectangle` (family): the complete signed frozen term on that part.

## Relations
Combines `inv_strainWeight_div_sq_le`, `integral_mixedRadialMoment_rectangle` and
`lintegral_uncut_transport_sub_stretch_le` for the uncut first-gradient check (D.17).

## What stays open
The actual rectangle, velocity enclosures and normalized strict margin must be compared together.
-/

public noncomputable section

open Set MeasureTheory PDE PDE.Analysis
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- The gradient-weighted kernel mass of any affected set costs at most the exact mixed moment
of its enclosing rectangle times the cap. This charges a union just once, even near the origin. -/
theorem lintegral_strain_mass_le_rectangle {component : Fin 3} (hcomp : component ≠ 0)
    {cell : Set (ℝ^2)} {left right bottom top cap : ℝ} (hcap : 0 ≤ cap)
    (hleft : 0 ≤ left) (hbottom : 0 ≤ bottom) (hab : left ≤ right) (hcd : bottom ≤ top)
    (hsub : cell ⊆ coordinateRectangle left right bottom top)
    (hquad : ∀ᵐ pt ∂volume.restrict cell, pt ∈ quadrant) :
    ∫⁻ pt in cell, ENNReal.ofReal ((strainWeight component pt)⁻¹ * (cap * |strainKernel pt|)) ≤
      ENNReal.ofReal (cap / (decayCoeff component 0 : ℝ) *
        cornerSum (fun x y : ℝ ↦ (x^2 + y^2) ^ (3/2 : ℝ) / 3) left right bottom top) := by
  let coeff : ℝ := decayCoeff component 0
  have hc : 0 < coeff := by dsimp [coeff]; fin_cases component <;> norm_num [decayCoeff]
  let major := fun pt : ℝ^2 ↦ cap / coeff * (pt 0 * pt 1 / ‖pt‖)
  have cont : Continuous major := continuous_const.mul continuous_mixedRadialMoment
  calc
    _ ≤ ∫⁻ pt in cell, ENNReal.ofReal (major pt) := by
      apply lintegral_mono_ae
      filter_upwards [hquad] with pt hp
      have hr := norm_pos_iff.mpr (ne_zero_of_mem_quadrant hp)
      have hxy := mul_nonneg hp.1.le hp.2.le
      have hk := div_nonneg hxy (pow_nonneg hr.le 4)
      apply ENNReal.ofReal_le_ofReal
      rw [strainKernel, abs_of_nonneg hk]
      calc
        _ = ((strainWeight component pt)⁻¹ / ‖pt‖^2) * (cap * (pt 0 * pt 1 / ‖pt‖^2)) := by
          ring
        _ ≤ (‖pt‖ / coeff) * (cap * (pt 0 * pt 1 / ‖pt‖^2)) :=
          mul_le_mul_of_nonneg_right (inv_strainWeight_div_sq_le component hcomp hp)
            (mul_nonneg hcap (div_nonneg hxy (sq_nonneg _)))
        _ = major pt := by dsimp [major]; field_simp
    _ ≤ ∫⁻ pt in coordinateRectangle left right bottom top, ENNReal.ofReal (major pt) :=
      lintegral_mono_set hsub
    _ = _ := by
      have hi : IntegrableOn major (coordinateRectangle left right bottom top) volume :=
        cont.continuousOn.integrableOn_compact (isCompact_coordinateRectangle _ _ _ _)
      have hpos : 0 ≤ᵐ[volume.restrict (coordinateRectangle left right bottom top)] major := by
        filter_upwards [ae_restrict_mem (measurableSet_coordinateRectangle _ _ _ _)] with pt hp
        exact mul_nonneg (div_nonneg hcap hc.le) (div_nonneg
          (mul_nonneg (hleft.trans hp.1.1) (hbottom.trans hp.2.1)) (norm_nonneg _))
      rw [← ofReal_integral_eq_lintegral_ofReal hi hpos]
      dsimp only [major]
      rw [integral_const_mul, integral_mixedRadialMoment_rectangle hab hcd]

/-- A common enclosure of the two frozen quotients and the horizontal strain bounds the full
signed physical term. No separate validity or slack for the two inner clipped prices is needed. -/
theorem lintegral_full_strain_le_rectangle {component : Fin 3} (hcomp : component ≠ 0)
    {cell : Set (ℝ^2)} {left right bottom top cap : ℝ} (hcap : 0 ≤ cap)
    (hleft : 0 ≤ left) (hbottom : 0 ≤ bottom) (hab : left ≤ right) (hcd : bottom ≤ top)
    (hsub : cell ⊆ coordinateRectangle left right bottom top) (hor ver str : ℝ^2 → ℝ)
    (hencl : ∀ᵐ pt ∂volume.restrict cell, pt ∈ quadrant ∧
      |hor pt| ≤ cap ∧ |ver pt| ≤ cap ∧ |str pt| ≤ cap) :
    ∫⁻ pt in cell, ENNReal.ofReal ((strainWeight component pt)⁻¹ *
      |hor pt * pt 0 * ∂[0] strainKernel pt + ver pt * pt 1 * ∂[1] strainKernel pt -
        str pt * strainKernel pt|) ≤ ENNReal.ofReal (5 * cap / (decayCoeff component 0 : ℝ) *
          cornerSum (fun x y : ℝ ↦ (x^2 + y^2) ^ (3/2 : ℝ) / 3) left right bottom top) := by
  apply lintegral_uncut_transport_sub_stretch_le cell hor ver str _ (fun _ ↦ 5 * cap)
  · filter_upwards [hencl] with pt hp
    obtain ⟨hq, hh, hv, hs⟩ := hp
    have hr := norm_pos_iff.mpr (ne_zero_of_mem_quadrant hq)
    refine ⟨ne_zero_of_mem_quadrant hq, (inv_nonneg.mpr (strainWeight_pos _ hq).le), ?_⟩
    let tilt := (pt 0 ^ 2 - pt 1 ^ 2) / ‖pt‖ ^ 2
    have ht : |tilt| ≤ 1 := by
      rw [abs_le, le_div_iff₀ (sq_pos_of_pos hr), div_le_iff₀ (sq_pos_of_pos hr),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      constructor <;> nlinarith [sq_nonneg (pt 0), sq_nonneg (pt 1)]
    have weights : |1 + 2 * tilt| + |1 - 2 * tilt| ≤ 4 := by
      obtain ⟨hl, hu⟩ := abs_le.mp ht
      rw [abs, abs, max_def, max_def]; split_ifs <;> linarith
    calc
      _ = |(1 + 2 * tilt) * hor pt + (1 - 2 * tilt) * ver pt + str pt| := by
        congr 1; dsimp [tilt]; ring
      _ ≤ |(1 + 2 * tilt) * hor pt| + |(1 - 2 * tilt) * ver pt| + |str pt| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ |1 + 2 * tilt| * cap + |1 - 2 * tilt| * cap + cap := by
        rw [abs_mul, abs_mul]; gcongr
      _ ≤ 5 * cap := by linarith only [mul_le_mul_of_nonneg_right weights hcap]
  · exact lintegral_strain_mass_le_rectangle hcomp (by positivity) hleft hbottom hab hcd hsub
      (hencl.mono fun _ hp ↦ hp.1)

end Boussinesq.BoundaryBlowup
