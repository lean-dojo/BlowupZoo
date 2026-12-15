module

public import Upstream.PDEAtlas.Analysis.Integration.QuadrantAngular

/-!
# Separable prices on a quadrant disk

## Motivation
What does a radial power times a continuous angular profile cost inside a finite radius?

## The idea
Use polar coordinates on the open quadrant. The support condition truncates the radial
integral. Separate the angular mass before integrating the radial power, so a narrow angular
profile is charged by its integral rather than its maximum.

## Main results
* `lintegral_le_polar_disk_price` (all): a finite disk price for a nonnegative density.

## Relations
Uses `PDE.PotentialTheory.Planar.lintegral_le_polar` and
`PDE.PotentialTheory.Planar.lintegral_Ioc_rpow`.

## What stays open
The radial power and angular price must dominate the density including its Jacobian.
-/

public noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace PDE.Analysis

/-- Integrate a separable upper bound on the positive quadrant disk. Only the majorant needs
continuity; the bounded density itself need not be measurable. -/
theorem lintegral_le_polar_disk_price {density : ℝ^2 → ℝ≥0∞} {radius power : ℝ}
    (hr : 0 ≤ radius) (hp : -1 < power) {angle : ℝ → ℝ} (hcont : Continuous angle)
    (hpos : ∀ θ ∈ Ioo 0 (π / 2), 0 ≤ angle θ)
    (hoff : ∀ pt : ℝ^2, ¬ (0 < pt 0 ∧ 0 < pt 1) → density pt = 0)
    (hout : ∀ pt : ℝ^2, radius < ‖pt‖ → density pt = 0)
    (hbound : ∀ r ∈ Ioc 0 radius, ∀ θ ∈ Ioo 0 (π / 2),
      ENNReal.ofReal r * density !₂[r * cos θ, r * sin θ] ≤ ENNReal.ofReal (r ^ power * angle θ)) :
    (∫⁻ pt, density pt) ≤ ENNReal.ofReal (radius ^ (power + 1) / (power + 1) *
      ∫ θ in 0..π / 2, angle θ) := by
  have mass : (∫⁻ θ in Ioo 0 (π / 2), ENNReal.ofReal (angle θ)) =
      ENNReal.ofReal (∫ θ in 0..π / 2, angle θ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioo).mono hpos), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π / 2)]
  apply (PotentialTheory.Planar.lintegral_le_polar hoff).trans
  calc
    _ ≤ ∫⁻ r in Ioi (0:ℝ), (Ioc 0 radius).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ power)) r *
          ENNReal.ofReal (∫ θ in 0..π / 2, angle θ) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hrpos
      by_cases hmem : r ∈ Ioc 0 radius
      · rw [indicator_of_mem hmem, ← mass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_mono' measurableSet_Ioo
        intro θ hθ
        simpa only [ENNReal.ofReal_mul (rpow_nonneg hmem.1.le _)] using hbound r hmem θ hθ
      · rw [indicator_of_notMem hmem, zero_mul]
        apply le_of_eq
        apply setLIntegral_eq_zero measurableSet_Ioo
        intro θ _
        change ENNReal.ofReal r * density !₂[r * cos θ, r * sin θ] = 0
        have outside : radius < r := lt_of_not_ge (fun h ↦ hmem ⟨hrpos, h⟩)
        rw [hout _ ((norm_polar_vec hrpos.le θ).symm ▸ outside), mul_zero]
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, setLIntegral_indicator measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self, PotentialTheory.Planar.lintegral_Ioc_rpow hp hr,
        ← ENNReal.ofReal_mul (div_nonneg (rpow_nonneg hr _) (by linarith))]

end PDE.Analysis
