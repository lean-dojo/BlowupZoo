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
# The comparison margin at the right support endpoint

The simple profile zero is divided out before interval evaluation. The remaining
curvature variable is `(10-x)u''`, which is bounded on the final cell even though
`u''` has a logarithmic singularity. One rational box proves the whole collar.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set CAS.Splines CAS.Continuum RationalInterval Profiles
open _root_.DeGregorio.LinearStability

/-- The final closed paper cell. -/
def rightCoordinate : RationalInterval := ⟨⟨7999 / 800, 10⟩, by norm_num⟩

/-- The common range of the endpoint profile secant and first derivative. -/
def rightSlope : RationalInterval := ⟨⟨663 / 1000, 665 / 1000⟩, by norm_num⟩

/-- The support distance times the curvature. -/
def rightScaledCurvature : RationalInterval := ⟨⟨-1 / 50, 1 / 50⟩, by norm_num⟩

/-- The certified right constant clamp range. -/
def rightClamp : RationalInterval := ⟨⟨-11 / 1000, 11 / 1000⟩, by norm_num⟩

/-- The right margin with its positive support distance factored out. -/
private def rightNormalizedRange : RationalInterval :=
  let X := rightCoordinate
  let X₂ := X.powNat 2
  let P := ((const 100).sub ((const (1 / 2)).mul X₂)).add
    ((const (3 / 1000)).mul (X.powNat 4))
  let D := rightSlope.sub ((const (1 / 3)).mul rightSlope)
  let R := ((X.add (const 10)).mul rightScaledCurvature).sub
    (((((const 100).mul X).mul rightClamp).mul ((const 10).sub X)).mul rightSlope)
  (P.mul rightSlope).sub ((D.mul X₂).mul (R.powNat 2))

private theorem right_normalized_checked : 0 ≤ rightNormalizedRange.lo := by
  cega [fast]

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

private theorem right_margin_factor {x : ℝ} (hx : x - 10 ≠ 0) (f p u k : ℝ) :
    Comparison.margin x f (f - 1 / 3 * (x - 10) * p) u k =
      (10 - x) * (Comparison.kernelNumerator x * (f / (x - 10)) -
        (f / (x - 10) - 1 / 3 * p) * x ^ 2 *
          ((x + 10) * ((10 - x) * u) - 100 * x * k * (10 - x) * (f / (x - 10))) ^ 2) := by
  unfold Comparison.margin Comparison.kernelNumerator
  cas using hx

/-- The right comparison margin holds on the complete punctured final paper cell. -/
theorem right_margin_collar {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    0 ≤ Comparison.margin x (f₀ x) (rightProfileFactor 10 f₀ (deriv f₀) x)
      (deriv (deriv u₀) x) (Comparison.coefficient x) := by
  have hX : rightCoordinate.MemReal x := by
    simpa [rightCoordinate, MemReal] using And.intro hx.1 hx.2.le
  have hF : rightSlope.MemReal (f₀ x / (x - 10)) := by
    simpa [rightSlope, MemReal] using
      profile_div_endpoint_mem_right ⟨by linarith [hx.1], hx.2⟩
  have hp : x ∈ Icc (referenceMesh.panelLeft 7999) (referenceMesh.panelRight 7999) := by
    norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot]
    exact ⟨hx.1, hx.2.le⟩
  have hP : rightSlope.MemReal (deriv f₀ x) := by
    simpa [rightSlope, MemReal] using
      (jets_mem_right 7999 (by norm_num) ⟨by linarith [hx.1], hx.2⟩ hp).1
  have hU : rightScaledCurvature.MemReal ((10 - x) * deriv (deriv u₀) x) := by
    simpa [rightScaledCurvature, MemReal, neg_div] using
      abs_le.mp (abs_distance_mul_curvature_right_le hx)
  have hK : rightClamp.MemReal (Comparison.coefficient x) := by
    simpa [rightClamp, MemReal, neg_div] using
      abs_le.mp (abs_coefficient_right_le (by linarith [hx.1] : 19 / 2 ≤ x))
  have hX₂ := powNat_sound hX 2
  have hN := add_sound (sub_sound (memReal_const 100)
    (mul_sound (memReal_const (1 / 2)) hX₂))
    (mul_sound (memReal_const (3 / 1000)) (powNat_sound hX 4))
  have hD := sub_sound hF (mul_sound (memReal_const (1 / 3)) hP)
  have hR := sub_sound (mul_sound (add_sound hX (memReal_const 10)) hU)
    (mul_sound (mul_sound (mul_sound (mul_sound (memReal_const 100) hX) hK)
      (sub_sound (memReal_const 10) hX)) hF)
  have h := sub_sound (mul_sound hN hF)
    (mul_sound (mul_sound hD hX₂) (powNat_sound hR 2))
  change rightNormalizedRange.MemReal _ at h
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  have hnonneg := (Rat.cast_nonneg.mpr right_normalized_checked).trans h.1
  rw [rightProfileFactor, right_margin_factor (sub_ne_zero.mpr hx.2.ne)]
  apply mul_nonneg (sub_nonneg.mpr hx.2.le)
  convert hnonneg using 1
  unfold Comparison.kernelNumerator
  cas

end

end DeGregorio.Stability.Refined.Canonical.Margins
