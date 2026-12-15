module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PDE.Analysis.Approximation.CellBounds
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarQuadrantRadialBounds

/-!
# Integrating a two-term angular envelope

## Motivation
What does a quadrant bound cost when the two angular factors can be integrated exactly?

## The idea
The coordinate `cos (2θ)` has derivative `-4 cos θ sin θ`. Its uniform measure on the
transformed interval integrates a constant and an absolute value explicitly. Apply the
quadrant polar inequality first; only the majorant must be continuous in angle.

## Main results
* `integral_quadrant_cos_sin_comp_cos_double` (all): substitution for a continuous integrand.
* `integral_uncut_angular_majorant` (all): the exact mass of both factors.
* `lintegral_le_radial_half_sum` (all): a radial price for an arbitrary nonnegative density.

* `lintegral_le_polar_angle_bins` (all): sum the prices of a finite angular cover.
* `abs_sin_affine_le_ends` (all): an endpoint enclosure on each angular bin.

## Relations
Uses `PDE.PotentialTheory.Planar.lintegral_le_polar` and `intervalIntegral.integral_comp_mul_deriv`.

## What stays open
The pointwise comparison, the radial caps and their finite integral are application inputs.
-/

@[expose] public noncomputable section

open Real Set intervalIntegral
open scoped ENNReal

namespace PDE.Analysis

/-- The double-angle coordinate sends the weighted angular integral to a uniform interval. -/
theorem integral_quadrant_cos_sin_comp_cos_double {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ θ in 0..π / 2, cos θ * sin θ * f (cos (2 * θ))) = (∫ u in (-1 : ℝ)..1, f u) / 4 := by
  let g := fun θ : ℝ ↦ cos (2 * θ)
  have hd (θ : ℝ) : HasDerivAt g (-sin (2 * θ) * 2) θ := by
    convert! (hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2) using 1; simp
  have hs := integral_comp_mul_deriv (a := 0) (b := π / 2) (fun x _ ↦ hd x)
    (show Continuous (fun θ : ℝ ↦ -sin (2 * θ) * 2) by fun_prop).continuousOn hf
  have he : (∫ θ in 0..π / 2, (f ∘ g) θ * (-sin (2 * θ) * 2)) =
      (-4 : ℝ) * ∫ θ in 0..π / 2, cos θ * sin θ * f (cos (2 * θ)) := by
    rw [← integral_const_mul]
    exact integral_congr fun θ _ ↦ by simp only [Function.comp_apply, g]; rw [sin_two_mul]; ring
  rw [he] at hs
  simp only [g, mul_zero, cos_zero, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), cos_pi] at hs
  rw [integral_symm (-1 : ℝ) 1] at hs
  linarith

/-- The exact integral of the two angular factors, before taking any radial bounds. -/
theorem integral_uncut_angular_majorant (sum difference : ℝ) :
    (∫ θ in 0..π / 2, cos θ * sin θ * (sum + 2 * difference * |cos (2 * θ)|)) =
      (sum + difference) / 2 := by
  have habs : (∫ u in (-1 : ℝ)..1, |u|) = 1 := by
    have half (a b : ℝ) := (continuous_abs.intervalIntegrable (μ := MeasureTheory.volume) a b)
    rw [← integral_add_adjacent_intervals (half (-1) 0) (half 0 1)]
    have hm : (∫ u in (-1 : ℝ)..0, |u|) = ∫ u in (-1 : ℝ)..0, -u := by
      apply integral_congr; intro u hu; rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
      exact abs_of_nonpos hu.2
    have hp : (∫ u in (0 : ℝ)..1, |u|) = ∫ u in (0 : ℝ)..1, u := by
      apply integral_congr; intro u hu; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact abs_of_nonneg hu.1
    rw [hm, hp, integral_neg, integral_id, integral_id]; norm_num
  rw [integral_quadrant_cos_sin_comp_cos_double (f := fun u ↦ sum + 2 * difference * |u|)
    (by fun_prop), integral_add (f := fun _ : ℝ ↦ sum) (g := fun u : ℝ ↦ 2 * difference * |u|)
      (continuous_const.intervalIntegrable ..)
      ((show Continuous (fun u : ℝ ↦ 2 * difference * |u|) by fun_prop).intervalIntegrable ..),
    integral_const_mul, habs]
  simp only [integral_const, smul_eq_mul]; ring

/-- Integrate a two-term angular majorant on the quadrant. `sum` and `difference` already
include the radial Jacobian; only their sum is integrated in radius. -/
theorem lintegral_le_radial_half_sum {F : ℝ^2 → ℝ≥0∞} {sum difference : ℝ → ℝ}
    (hoff : ∀ y : ℝ^2, ¬ (0 < y 0 ∧ 0 < y 1) → F y = 0)
    (hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ sum r ∧ 0 ≤ difference r)
    (hprice : ∀ r ∈ Ioi (0 : ℝ), ∀ θ ∈ Ioo 0 (π / 2),
      ENNReal.ofReal r * F !₂[r * cos θ, r * sin θ] ≤
        ENNReal.ofReal (cos θ * sin θ * (sum r + 2 * difference r * |cos (2 * θ)|))) :
    (∫⁻ y, F y) ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((sum r + difference r) / 2) := by
  refine (PotentialTheory.Planar.lintegral_le_polar hoff).trans (MeasureTheory.lintegral_mono_ae ?_)
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
  let density := fun θ ↦ cos θ * sin θ * (sum r + 2 * difference r * |cos (2 * θ)|)
  have hcont : Continuous density := by dsimp only [density]; fun_prop
  have hn (θ : ℝ) (hθ : θ ∈ Ioo 0 (π / 2)) : 0 ≤ density θ := by
    have hc := cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hs := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    obtain ⟨ha, hb⟩ := hpos r hr
    dsimp only [density]; positivity
  calc _ ≤ ∫⁻ θ in Ioo (0 : ℝ) (π / 2), ENNReal.ofReal (density θ) :=
          MeasureTheory.lintegral_mono_ae
            ((MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono (hprice r hr))
       _ = _ := by
         rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
           (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
           ((MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono hn),
           ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
           ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
         exact congrArg ENNReal.ofReal (integral_uncut_angular_majorant ..)

/-- The Euclidean length of the planar polar coordinate vector is its nonnegative radius. -/
theorem norm_polar_vec {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(!₂[r * cos θ, r * sin θ] : ℝ^2)‖ = r := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr).1
  rw [PotentialTheory.Planar.norm_sq_vec]
  linear_combination r ^ 2 * (sin_sq_add_cos_sq θ)

/-- Bound the absolute sine on a whole bin by the endpoints and the interpolation error. -/
theorem abs_sin_affine_le_ends {a b θ : ℝ} (hθ : θ ∈ Icc a b) (k phase : ℝ) :
    |sin (k * θ + phase)| ≤ max |sin (k * a + phase)| |sin (k * b + phase)| +
      k ^ 2 * (b - a) ^ 2 / 8 := by
  let φ := fun x : ℝ ↦ k * x + phase
  have hd (x) : HasDerivAt φ k x := (hasDerivAt_const_mul k).add_const phase
  apply Approximation.abs_le_of_abs_endpoint_le (f := fun x ↦ sin (φ x))
    (f' := fun x ↦ cos (φ x) * k) (f'' := fun x ↦ -sin (φ x) * k * k)
    (by dsimp [φ]; fun_prop) (fun x _ ↦ (hasDerivAt_sin _).comp x (hd x))
    (fun x _ ↦ ((hasDerivAt_cos _).comp x (hd x)).mul_const k) _
    (le_max_left ..) (le_max_right ..) hθ
  intro x _
  rw [mul_assoc, ← sq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
  exact mul_le_of_le_one_left (sq_nonneg _) (abs_le.mpr ⟨neg_one_le_sin _, sin_le_one _⟩)

open MeasureTheory in
/-- Integrate a uniform price on each angular bin against a common radial density. The bins
may overlap and only the majorizing radial density must be measurable. -/
theorem lintegral_le_polar_angle_bins {ι : Type*} [Fintype ι] (l u : ι → ℝ)
    (cover : Ioo 0 (π / 2) ⊆ ⋃ i, Icc (l i) (u i)) (H : ι → ℝ≥0∞) (g : ℝ → ℝ≥0∞)
    (hg : AEMeasurable g (volume.restrict (Ioi 0)))
    (F : ℝ^2 → ℝ≥0∞) (hoff : ∀ y : ℝ^2, ¬ (0 < y 0 ∧ 0 < y 1) → F y = 0)
    (h : ∀ r ∈ Ioi (0 : ℝ), ∀ i, ∀ θ ∈ Icc (l i) (u i), θ ∈ Ioo 0 (π / 2) →
      ENNReal.ofReal r * F !₂[r * cos θ, r * sin θ] ≤ H i * g r) :
    (∫⁻ y, F y) ≤ (∑ i, H i * ENNReal.ofReal (u i - l i)) * ∫⁻ r in Ioi (0 : ℝ), g r := by
  classical
  let cell := fun i ↦ Icc (l i) (u i) ∩ Ioo 0 (π / 2)
  have hcover : Ioo 0 (π / 2) ⊆ ⋃ i, cell i := by
    intro θ hθ; obtain ⟨i, hi⟩ := mem_iUnion.mp (cover hθ); exact mem_iUnion.mpr ⟨i, hi, hθ⟩
  refine (PotentialTheory.Planar.lintegral_le_polar hoff).trans ?_
  calc
    _ ≤ ∫⁻ r in Ioi (0 : ℝ), (∑ i, H i * ENNReal.ofReal (u i - l i)) * g r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
      refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le cell _).trans ?_)
      rw [tsum_fintype, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hm : MeasurableSet (cell i) := measurableSet_Icc.inter measurableSet_Ioo
      refine (setLIntegral_mono' hm (fun θ hθ ↦ h r hr i θ hθ.1 hθ.2)).trans ?_
      rw [setLIntegral_const]
      calc H i * g r * volume (cell i) ≤ H i * g r * volume (Icc (l i) (u i)) :=
             mul_le_mul' le_rfl (measure_mono inter_subset_left)
           _ = _ := by rw [Real.volume_Icc]; ac_rfl
    _ = _ := lintegral_const_mul'' _ hg

end PDE.Analysis
