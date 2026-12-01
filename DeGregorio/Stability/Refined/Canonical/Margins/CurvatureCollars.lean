/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.CurvatureCells
public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.EndpointPrimitive
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.Margins.CurvatureCells
public meta import DeGregorio.Stability.Nonlocal.Canonical.Curvature.EndpointPrimitive

/-!
# Curvature bounds on the two endpoint collars

At the origin a coarse uniform bound suffices. At the right support endpoint
the curvature itself has a logarithmic singularity; its product with `10-x`
is bounded using the continuous logarithmic primitive.
-/

@[expose] public noncomputable section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set CAS.Splines CAS.Continuum RationalInterval Profiles

local notation "u₀" => interpolatedVelocity exactSlopes
local notation "s₀" => exactSlopes (Fin.last 8000) / Real.pi

private theorem endpoint_ranges_checked :
    (regularCurvatureRange 0).absMax ≤ 1 / 100 ∧
      (regularCurvatureRange 7999).absMax ≤ 1 / 2 ∧
      finalSlopeRange.absMax ≤ 1 := by
  cega [fast]

/-- The exact final slope divided by pi has absolute value at most one third. -/
private theorem abs_support_slope_div_pi_le : |s₀| ≤ 1 / 3 := by
  have hs : |exactSlopes (Fin.last 8000)| ≤ 1 := by
    exact (abs_le_absMax finalSlopeRange_sound).trans
      (by exact_mod_cast endpoint_ranges_checked.2.2)
  rw [abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_div_of_nonneg_right hs Real.pi_pos.le).trans
    (one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le)

/-- A bounded curvature enclosure suffices on the first punctured paper cell. -/
theorem abs_curvature_origin_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 800)) :
    |deriv (deriv u₀) x| ≤ 10 := by
  have hp : x ∈ Icc (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) := by
    simpa [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot] using And.intro hx.1.le hx.2
  have hr : |regularCurvature exactSlopes x| ≤ 1 / 100 :=
    (abs_le_absMax (regularCurvatureRange_sound 0 hp)).trans
      (by
        have h := (Rat.cast_le (K := ℝ)).mpr endpoint_ranges_checked.1
        norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
        exact h)
  have hlog (y : ℝ) (hy : y ∈ Icc (1 : ℝ) 11) : |Real.log y| ≤ 10 := by
    rw [abs_of_nonneg (Real.log_nonneg hy.1)]
    exact (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hy.1)).trans
      (by linarith [hy.2])
  have hl : |Real.log (x + 10) - Real.log (x - 10)| ≤ 20 := by
    rw [show x - 10 = -(10 - x) by cas, Real.log_neg_eq_log]
    exact (abs_sub _ _).trans ((add_le_add
      (hlog (x + 10) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (hlog (10 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)).trans (by norm_num))
  rw [velocity_curvature_eq_regular ⟨hx.1, by linarith [hx.2]⟩]
  have hs := mul_le_mul abs_support_slope_div_pi_le hl (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hs
  exact (abs_add_le _ _).trans ((add_le_add hr hs).trans (by norm_num))

/-- The right support distance absorbs the curvature's logarithmic singularity. -/
theorem abs_distance_mul_curvature_right_le {x : ℝ}
    (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    |(10 - x) * deriv (deriv u₀) x| ≤ 1 / 50 := by
  have hδ : 0 < 10 - x := sub_pos.mpr hx.2
  have hδ' : 10 - x ≤ 1 / 800 := by linarith [hx.1]
  have hp : x ∈ Icc (referenceMesh.panelLeft 7999) (referenceMesh.panelRight 7999) := by
    norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot]
    exact ⟨hx.1, hx.2.le⟩
  have hr : |regularCurvature exactSlopes x| ≤ 1 / 2 :=
    (abs_le_absMax (regularCurvatureRange_sound 7999 hp)).trans
      (by
        have h := (Rat.cast_le (K := ℝ)).mpr endpoint_ranges_checked.2.1
        norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
        exact h)
  have hlogp : |Real.log (x + 10)| ≤ 20 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [hx.1]))]
    exact (Real.log_le_sub_one_of_pos (by linarith [hx.1])).trans
      (by linarith [hx.2])
  have hlogn : |(10 - x) * Real.log (x - 10)| ≤ 9 / 1000 := by
    have h := Nonlocal.Canonical.Curvature.endpoint_mul_log_mem ⟨hx.1, hx.2.le⟩
    rw [show 10 - x = -(x - 10) by cas, neg_mul, abs_neg,
      abs_of_nonneg h.1]
    exact h.2
  have hl : |(10 - x) * (Real.log (x + 10) - Real.log (x - 10))| ≤
      17 / 500 := by
    rw [mul_sub]
    apply (abs_sub _ _).trans
    have h := mul_le_mul hδ' hlogp (abs_nonneg _) (by norm_num)
    rw [← abs_of_pos hδ, ← abs_mul] at h
    exact (add_le_add h hlogn).trans (by norm_num)
  have hregular : |(10 - x) * regularCurvature exactSlopes x| ≤ 1 / 1600 := by
    rw [abs_mul, abs_of_pos hδ]
    exact (mul_le_mul hδ' hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hs : |s₀ * ((10 - x) * (Real.log (x + 10) - Real.log (x - 10)))| ≤
      17 / 1500 := by
    rw [abs_mul]
    exact (mul_le_mul abs_support_slope_div_pi_le hl (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  rw [velocity_curvature_eq_regular ⟨by linarith [hx.1], hx.2⟩, mul_add,
    show (10 - x) * (s₀ * (Real.log (x + 10) - Real.log (x - 10))) =
      s₀ * ((10 - x) * (Real.log (x + 10) - Real.log (x - 10))) by cas]
  exact (abs_add_le _ _).trans ((add_le_add hregular hs).trans (by norm_num))

end DeGregorio.Stability.Refined.Canonical.Margins
