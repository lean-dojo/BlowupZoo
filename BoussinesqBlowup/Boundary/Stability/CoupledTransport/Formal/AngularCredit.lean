module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.DiagonalDebit

/-!
# Which angular surplus survives the cell minimum?

## Motivation
Can a retained horizontal allowance pay the deficit of frozen stretching near the diagonal?

## The idea
For positive double-angle cosine above one quarter, the doubled transport price has an
explicit surplus. Integrate it against the same angular measure as the diagonal deficit.
An exact raw competitor illustrates why the credit may disappear after clipping.

## Main results
* `uncut_frozen_add_credit_le` (all): pointwise debit and credit for the same signed coefficient.
* `integral_uncut_defect_le_of_horizontal_credit` (all): integrate a retained angular comparison.
* `integral_uncut_exact_raw_clipped_defect` (example): clipping can remove the entire credit.

## Relations
Extends `uncut_frozen_le_doubled_add_wedge` and uses `integral_uncutDiagonalExcess`.

## What stays open
The source minimizes integrated cell prices. Their surviving surplus is not a pointwise density.
-/

@[expose] public noncomputable section

open Set Real intervalIntegral MeasureTheory

namespace Boussinesq.BoundaryBlowup

/-- Guaranteed surplus per unit quotient half-difference on the horizontal side of the quadrant. -/
def uncutHorizontalCredit (tilt : ℝ) : ℝ := max 0 (4 * tilt - 1)

/-- Keep the horizontal surplus: beyond the crossing the angular coefficient plus the credit
equals the doubled price. This does not give credit for a discarded price. -/
theorem uncut_frozen_add_credit_le (hor ver strain tilt : ℝ) :
    |(hor + ver) + 2 * tilt * (hor - ver) + strain| +
      |hor - ver| / 2 * uncutHorizontalCredit tilt ≤
      2 * |hor + ver| + 4 * |tilt| * |hor - ver| + |strain - (hor - ver) / 2| +
        |hor - ver| / 2 * uncutDiagonalExcess tilt := by
  by_cases paid : 4 * tilt ≤ 1
  · simpa [uncutHorizontalCredit, max_eq_left (sub_nonpos.mpr paid)] using
      uncut_frozen_le_doubled_add_wedge hor ver strain tilt
  have ht : 0 ≤ tilt := by linarith
  have iden : (hor + ver) + 2 * tilt * (hor - ver) + strain =
      ((hor + ver) + (1 + 4 * tilt) * ((hor - ver) / 2)) + (strain - (hor - ver) / 2) := by ring
  have bound := (abs_add_le ((hor + ver) + (1 + 4 * tilt) * ((hor - ver) / 2))
    (strain - (hor - ver) / 2)).trans
      (add_le_add_left (abs_add_le (hor + ver) ((1 + 4 * tilt) * ((hor - ver) / 2))) _)
  rw [abs_mul, abs_div, abs_of_nonneg (by linarith : 0 ≤ 1 + 4 * tilt),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at bound
  rw [iden, uncutHorizontalCredit, max_eq_right (by linarith), uncutDiagonalExcess,
    abs_of_nonneg (by linarith : 0 ≤ 1 + 4 * tilt), abs_of_nonneg ht,
    max_eq_left (by linarith)]
  linarith only [bound, abs_nonneg (hor + ver)]

/-- The horizontal surplus has mass `9/32` in the kernel measure, by a double-angle substitution. -/
theorem integral_uncutHorizontalCredit :
    (∫ θ in 0..π / 2, cos θ * sin θ * uncutHorizontalCredit (cos (2 * θ))) = 9 / 32 := by
  have cont : Continuous uncutHorizontalCredit := by unfold uncutHorizontalCredit; fun_prop
  rw [PDE.Analysis.integral_quadrant_cos_sin_comp_cos_double cont,
    ← integral_add_adjacent_intervals (cont.intervalIntegrable (-1) (1/4 : ℝ))
      (cont.intervalIntegrable _ _)]
  have left : (∫ t in (-1 : ℝ)..1/4, uncutHorizontalCredit t) = 0 := by
    rw [integral_congr (g := fun _ ↦ 0) (fun t ht ↦ ?_), intervalIntegral.integral_zero]
    rw [uIcc_of_le (by norm_num)] at ht
    exact max_eq_left (by linarith only [ht.2])
  have right : (∫ t in (1/4 : ℝ)..1, uncutHorizontalCredit t) = 9 / 8 := by
    rw [integral_congr (g := fun t ↦ 4 * t - 1) (fun t ht ↦ ?_),
      integral_sub (f := fun t : ℝ ↦ 4 * t) (g := fun _ ↦ 1)
        ((continuous_const.mul continuous_id).intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..), intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    · norm_num
    · rw [uIcc_of_le (by norm_num)] at ht
      exact max_eq_right (by linarith only [ht.1])
  rw [left, right]; norm_num

/-- The retained horizontal surplus pays a whole-quadrant angular defect when `4 * high ≤ 27 * low`.
Integrate the given comparison; no unobserved cell surplus is assumed. -/
theorem integral_uncut_defect_le_of_horizontal_credit {defect : ℝ → ℝ} (high low : ℝ)
    (integ : IntervalIntegrable (fun θ ↦ cos θ * sin θ * defect θ) volume 0 (π / 2))
    (budget : ∀ θ ∈ Icc 0 (π / 2), defect θ ≤ high * uncutDiagonalExcess (cos (2 * θ)) -
      low * uncutHorizontalCredit (cos (2 * θ))) :
    (∫ θ in 0..π / 2, cos θ * sin θ * defect θ) ≤ high / 24 - 9 * low / 32 := by
  let wedge := fun θ ↦ cos θ * sin θ * uncutDiagonalExcess (cos (2 * θ))
  let credit := fun θ ↦ cos θ * sin θ * uncutHorizontalCredit (cos (2 * θ))
  have hW : Continuous wedge := by dsimp [wedge, uncutDiagonalExcess]; fun_prop
  have hC : Continuous credit := by dsimp [credit, uncutHorizontalCredit]; fun_prop
  have hp := Real.pi_pos
  have bound := integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2) integ
    (((hW.const_mul high).sub (hC.const_mul low)).intervalIntegrable 0 (π / 2))
    (fun θ hθ ↦ by
      have nonneg := mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith only [hθ.1, hp], hθ.2⟩)
        (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith only [hθ.2, hp]))
      calc _ ≤ cos θ * sin θ * _ := mul_le_mul_of_nonneg_left (budget θ hθ) nonneg
           _ = _ := by dsimp [wedge, credit]; ring)
  change _ ≤ ∫ θ in 0..π / 2, high * wedge θ - low * credit θ at bound
  rw [integral_sub ((hW.const_mul high).intervalIntegrable ..)
      ((hC.const_mul low).intervalIntegrable ..), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at bound
  dsimp only [wedge, credit] at bound
  rw [integral_uncutDiagonalExcess, integral_uncutHorizontalCredit] at bound
  linarith only [bound]

/-- For unit affine strain and an exact raw competitor, the minimum loses all the horizontal
surplus. Its deficit is exactly the positive part of the angular difference. -/
theorem integral_uncut_exact_raw_clipped_defect :
    (∫ θ in 0..π / 2, cos θ * sin θ * (|1 + 4 * cos (2 * θ)| -
      min (|1 + 4 * cos (2 * θ)|) (8 * |cos (2 * θ)|))) = 1 / 24 := by
  have clipped (actual doubled : ℝ) : actual - min actual doubled = max 0 (actual - doubled) := by
    by_cases order : actual ≤ doubled
    · rw [min_eq_left order, sub_self, max_eq_left (sub_nonpos.mpr order)]
    · rw [min_eq_right (le_of_not_ge order), max_eq_right (sub_nonneg.mpr (le_of_not_ge order))]
  simpa only [uncutDiagonalExcess, clipped] using integral_uncutDiagonalExcess

end Boussinesq.BoundaryBlowup
