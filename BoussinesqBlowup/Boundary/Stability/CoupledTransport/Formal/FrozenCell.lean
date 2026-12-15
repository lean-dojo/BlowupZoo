module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.FrozenStretch
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A signed angular price from four interval enclosures

## Motivation
How can a cell retain the frozen stretching term in the uncut first-gradient kernel?

## The idea
Keep the velocity quotients and stretching signed. At fixed angle the kernel coefficient
is affine in each of them; at fixed velocity it is affine in the angular factor. Endpoint
tests therefore suffice. Only the weighted mass of the unsigned kernel is integrated.

## Main results
* `abs_frozen_coefficient_le_of_endpoints` (all): one signed cap on the four intervals.
* `lintegral_frozen_cell_le_of_endpoints` (all): its price for the physical kernel.
* `lintegral_frozen_cell_le_area` (all): evaluate the mass using angular and radial caps.

## Relations
Uses `lintegral_uncut_transport_sub_stretch_le` for the first eta column of (D.17).

## What stays open
The four enclosures are not a receipt for the corrected integral or its normalized margin.
-/

@[expose] public noncomputable section

open Set MeasureTheory PDE
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- The sixteen endpoint tuples suffice even when the coefficient of a velocity quotient
changes sign in the angular interval. No independent maxima of its sum and difference enter. -/
theorem abs_frozen_coefficient_le_of_endpoints {horizontal vertical angle stretch cap : ℝ}
    {hLo hHi vLo vHi aLo aHi sLo sHi : ℝ}
    (hh : horizontal ∈ Icc hLo hHi) (hv : vertical ∈ Icc vLo vHi)
    (ha : angle ∈ Icc aLo aHi) (hs : stretch ∈ Icc sLo sHi)
    (hends : ∀ hor ∈ ({hLo, hHi} : Set ℝ), ∀ ver ∈ ({vLo, vHi} : Set ℝ),
      ∀ ang ∈ ({aLo, aHi} : Set ℝ), ∀ str ∈ ({sLo, sHi} : Set ℝ),
        |(hor + ver) + 2 * ang * (hor - ver) + str| ≤ cap) :
    |(horizontal + vertical) + 2 * angle * (horizontal - vertical) + stretch| ≤ cap := by
  let coeff := fun hor ver ang str : ℝ ↦ (hor + ver) + 2 * ang * (hor - ver) + str
  have ends (value : ℝ → ℝ) {lo hi point : ℝ} (hp : point ∈ Icc lo hi) (slope offset : ℝ)
      (form : ∀ arg, value arg = slope * arg + offset)
      (prices : ∀ arg ∈ ({lo, hi} : Set ℝ), |value arg| ≤ cap) : |value point| ≤ cap := by
    have convex := (convexOn_norm (E := ℝ) convex_univ).comp_affineMap
      (AffineMap.lineMap offset (slope + offset))
    have bound := convex.le_max_of_mem_Icc (by trivial) (by trivial) hp
    simp only [Function.comp_apply, Real.norm_eq_abs, AffineMap.lineMap_apply_ring',
      add_sub_cancel_right, mul_comm _ slope, ← form] at bound
    exact bound.trans (max_le (prices lo (by simp)) (prices hi (by simp)))
  apply ends (fun hor ↦ coeff hor vertical angle stretch) hh (1 + 2 * angle)
    (vertical - 2 * angle * vertical + stretch) (fun _ ↦ by dsimp [coeff]; ring)
  intro hor hhor
  apply ends (fun ver ↦ coeff hor ver angle stretch) hv (1 - 2 * angle)
    (hor + 2 * angle * hor + stretch) (fun _ ↦ by dsimp [coeff]; ring)
  intro ver hver
  apply ends (fun ang ↦ coeff hor ver ang stretch) ha (2 * (hor - ver))
    (hor + ver + stretch) (fun _ ↦ by dsimp [coeff]; ring)
  intro ang hang
  exact ends (coeff hor ver ang) hs 1 ((hor + ver) + 2 * ang * (hor - ver))
    (fun _ ↦ by dsimp [coeff]; ring) (hends hor hhor ver hver ang hang)

/-- Price the actual signed transport minus stretching by one finite coefficient cap times
the weighted kernel mass on the same cell. The origin need only be excluded almost everywhere. -/
theorem lintegral_frozen_cell_le_of_endpoints (cell : Set (ℝ^2))
    (horizontal vertical stretching weight : ℝ^2 → ℝ) {cap hLo hHi vLo vHi aLo aHi sLo sHi : ℝ}
    {mass : ℝ≥0∞} (hcell : ∀ᵐ pt ∂volume.restrict cell, pt ≠ 0 ∧ 0 ≤ weight pt ∧
      horizontal pt ∈ Icc hLo hHi ∧ vertical pt ∈ Icc vLo vHi ∧
      (pt 0 ^ 2 - pt 1 ^ 2) / ‖pt‖ ^ 2 ∈ Icc aLo aHi ∧ stretching pt ∈ Icc sLo sHi)
    (hends : ∀ hor ∈ ({hLo, hHi} : Set ℝ), ∀ ver ∈ ({vLo, vHi} : Set ℝ),
      ∀ ang ∈ ({aLo, aHi} : Set ℝ), ∀ str ∈ ({sLo, sHi} : Set ℝ),
        |(hor + ver) + 2 * ang * (hor - ver) + str| ≤ cap)
    (hmass : ∫⁻ pt in cell, ENNReal.ofReal (weight pt * |strainKernel pt|) ≤ mass) :
    ∫⁻ pt in cell, ENNReal.ofReal (weight pt * |horizontal pt * pt 0 * ∂[0] strainKernel pt +
      vertical pt * pt 1 * ∂[1] strainKernel pt - stretching pt * strainKernel pt|) ≤
      ENNReal.ofReal cap * mass := by
  apply lintegral_uncut_transport_sub_stretch_le cell horizontal vertical stretching weight
    (fun _ ↦ cap)
  · filter_upwards [hcell] with pt hp
    obtain ⟨hne, hw, hh, hv, ha, hs⟩ := hp
    exact ⟨hne, hw, abs_frozen_coefficient_le_of_endpoints hh hv ha hs hends⟩
  · have hcap := (abs_nonneg _).trans
      (hends hLo (by simp) vLo (by simp) aLo (by simp) sLo (by simp))
    simp_rw [mul_left_comm (weight _) cap, ENNReal.ofReal_mul hcap]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hmass _

/-- The unsigned mass need not itself be a numerical integral: the cosine, sine and
inverse radial weight bounds on one fine cell give an area price, even next to the origin. -/
theorem lintegral_frozen_cell_le_area (cell : Set (ℝ^2))
    (horizontal vertical stretching weight : ℝ^2 → ℝ)
    {cap hLo hHi vLo vHi sLo sHi lo hi top radial : ℝ} (hlo : 0 ≤ lo)
    (hcell : ∀ᵐ pt ∂volume.restrict cell, pt ∈ quadrant ∧
      pt 0 / ‖pt‖ ∈ Icc lo hi ∧ pt 1 / ‖pt‖ ≤ top ∧ weight pt / ‖pt‖ ^ 2 ∈ Icc 0 radial ∧
      horizontal pt ∈ Icc hLo hHi ∧ vertical pt ∈ Icc vLo vHi ∧ stretching pt ∈ Icc sLo sHi)
    (hends : ∀ hor ∈ ({hLo, hHi} : Set ℝ), ∀ ver ∈ ({vLo, vHi} : Set ℝ),
      ∀ ang ∈ ({2 * lo ^ 2 - 1, 2 * hi ^ 2 - 1} : Set ℝ), ∀ str ∈ ({sLo, sHi} : Set ℝ),
        |(hor + ver) + 2 * ang * (hor - ver) + str| ≤ cap) :
    ∫⁻ pt in cell, ENNReal.ofReal (weight pt * |horizontal pt * pt 0 * ∂[0] strainKernel pt +
      vertical pt * pt 1 * ∂[1] strainKernel pt - stretching pt * strainKernel pt|) ≤
      ENNReal.ofReal cap * (ENNReal.ofReal (radial * (hi * top)) * volume cell) := by
  refine lintegral_frozen_cell_le_of_endpoints cell horizontal vertical stretching weight
    ?_ hends ?_
  · filter_upwards [hcell] with pt hp
    obtain ⟨hq, hc, _, hw, hh, hv, hs⟩ := hp
    have hn : pt ≠ 0 := by rintro rfl; simpa using hq.1
    have hr := norm_pos_iff.mpr hn
    have hnorm : ‖pt‖ ^ 2 = pt 0 ^ 2 + pt 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hid : (pt 0 ^ 2 - pt 1 ^ 2) / ‖pt‖ ^ 2 = 2 * (pt 0 / ‖pt‖) ^ 2 - 1 := by
      field_simp; nlinarith only [hnorm]
    refine ⟨hn, ?_, hh, hv, ?_, hs⟩
    · simpa using (le_div_iff₀ (sq_pos_of_pos hr)).mp hw.1
    rw [hid]
    exact ⟨by linarith only [pow_le_pow_left₀ hlo hc.1 2],
      by linarith only [pow_le_pow_left₀ (hlo.trans hc.1) hc.2 2]⟩
  · have hmass := lintegral_angular_split_le_subcell cell weight (fun _ ↦ 1) (fun _ ↦ 0)
        (sumCap := 1) (ratioCap := 0) (hi := hi) (top := top) (weight := radial) hlo (by
          filter_upwards [hcell] with pt hp
          exact ⟨hp.1, hp.2.1.1, hp.2.1.2, hp.2.2.1, hp.2.2.2.1.1, hp.2.2.2.1.2,
            zero_le_one, le_rfl, le_rfl, le_rfl⟩)
    simp only [mul_zero, zero_mul, add_zero, mul_one] at hmass
    apply le_trans _ hmass
    apply lintegral_mono_ae
    filter_upwards [hcell] with pt hp
    have hid := uncut_strain_split_eq_angular hp.1 1 0
    simp only [one_mul, zero_mul, zero_div, add_zero, mul_zero, mul_one] at hid
    exact le_of_eq (by rw [hid])

end Boussinesq.BoundaryBlowup
