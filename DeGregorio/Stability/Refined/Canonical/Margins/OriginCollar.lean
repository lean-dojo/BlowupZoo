/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.EndpointJets
public import DeGregorio.Stability.Refined.Canonical.Margins.Clamps
public import DeGregorio.Stability.Refined.Canonical.Margins.CurvatureCollars
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.EndpointJets
public meta import DeGregorio.Stability.Refined.Canonical.Margins.Clamps
public meta import DeGregorio.Stability.Refined.Canonical.Margins.CurvatureCollars

/-!
# The comparison margin on the origin collar

Dividing out the simple profile zero at the origin leaves a polynomial margin
in bounded profile secants and jets. The entire punctured first cell is handled
by one rational enclosure.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set CAS.Continuum RationalInterval Profiles
open _root_.DeGregorio.LinearStability

/-- The first closed paper cell. -/
def originCoordinate : RationalInterval := ⟨⟨0, 1 / 800⟩, by norm_num⟩

/-- The common range of the profile secant and first derivative at the origin. -/
def originSlope : RationalInterval := ⟨⟨-1, -999 / 1000⟩, by norm_num⟩

/-- A uniform origin curvature range; sharp curvature accuracy is unnecessary here. -/
def originCurvature : RationalInterval := ⟨⟨-10, 10⟩, by norm_num⟩

/-- The certified origin clamp range. -/
def originClamp : RationalInterval := ⟨⟨-1, 1⟩, by norm_num⟩

/-- The comparison margin after factoring out the positive coordinate. -/
private def originNormalizedRange : RationalInterval :=
  marginRange originCoordinate originSlope
    (originSlope.sub ((const (1 / 5)).mul originSlope)) originCurvature
    (originCoordinate.mul originClamp)

private theorem origin_normalized_checked : 0 ≤ originNormalizedRange.lo := by
  cega [fast]

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

private theorem origin_margin_factor {x : ℝ} (hx : x ≠ 0) (f p u k : ℝ) :
    Comparison.margin x f (f - 1 / 5 * x * p) u k =
      x * Comparison.margin x (f / x) (f / x - 1 / 5 * p) u (x * k) := by
  unfold Comparison.margin Comparison.kernelNumerator
  cas using hx

/-- The origin comparison margin is nonnegative on the complete punctured first cell. -/
theorem origin_margin_collar {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 800)) :
    0 ≤ Comparison.margin x (f₀ x) (originProfileFactor f₀ (deriv f₀) x)
      (deriv (deriv u₀) x) (Comparison.coefficient x) := by
  have hX : originCoordinate.MemReal x := by
    simpa [originCoordinate, MemReal] using And.intro hx.1.le hx.2
  have hF : originSlope.MemReal (f₀ x / x) := by
    simpa [originSlope, MemReal] using profile_div_coord_mem_origin hx
  have hP : originSlope.MemReal (deriv f₀ x) := by
    simpa [originSlope, MemReal] using deriv_profile_mem_origin hx
  have hU : originCurvature.MemReal (deriv (deriv u₀) x) := by
    simpa [originCurvature, MemReal] using abs_le.mp (abs_curvature_origin_le hx)
  have hK : originClamp.MemReal (Comparison.coefficient x) := by
    simpa [originClamp, MemReal] using
      abs_le.mp (abs_coefficient_left_le (by linarith [hx.2] : x ≤ 1 / 2))
  have hD := sub_sound hF (mul_sound (memReal_const (1 / 5)) hP)
  have h := marginRange_sound hX hF hD hU (mul_sound hX hK)
  change originNormalizedRange.MemReal _ at h
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  have hnonneg := (Rat.cast_nonneg.mpr origin_normalized_checked).trans h.1
  rw [originProfileFactor, origin_margin_factor hx.1.ne']
  exact mul_nonneg hx.1.le hnonneg

end

end DeGregorio.Stability.Refined.Canonical.Margins
