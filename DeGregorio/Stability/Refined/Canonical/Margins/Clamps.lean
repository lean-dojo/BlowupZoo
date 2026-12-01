/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.Ranges
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.Margins.Ranges

/-!
# Checked bounds for the two constant comparison clamps

The clamp values come from weighted curvature at the prescribed fine
nodes. Both nodes lie in closed coarse cells with checked curvature enclosures.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set CAS.Splines CAS.Continuum RationalInterval Profiles

/-- The computed left clamp box; its successful evaluation is checked below. -/
def leftClampRange : RationalInterval :=
  (weightedCurvatureRange 400).getD (const 0)

/-- The computed right clamp box; its successful evaluation is checked below. -/
private def rightClampRange : RationalInterval :=
  (weightedCurvatureRange 7599).getD (const 0)

private theorem left_clamp_checked :
    weightedCurvatureRange 400 = some leftClampRange ∧ leftClampRange.absMax ≤ 1 := by
  cega [fast]

private theorem right_clamp_checked :
    weightedCurvatureRange 7599 = some rightClampRange ∧
      rightClampRange.absMax ≤ 11 / 1000 := by
  cega [fast]

noncomputable section

/-- The left constant clamp has absolute value at most one. -/
theorem abs_coefficient_left_le {x : ℝ} (hx : x ≤ 1 / 2) :
    |Comparison.coefficient x| ≤ 1 := by
  rw [Comparison.coefficient_eq_left hx]
  have h := weightedCurvatureRange_sound 400 left_clamp_checked.1
    (Comparison.knot_mem_support (i := 0) (by norm_num))
    (by norm_num [Comparison.knot, referenceMesh, StrictKnotMesh.panelLeft,
      StrictKnotMesh.panelRight, StrictKnotMesh.knot])
  exact (abs_le_absMax h).trans (by exact_mod_cast left_clamp_checked.2)

/-- The right constant clamp has absolute value at most `0.011`. -/
theorem abs_coefficient_right_le {x : ℝ} (hx : 19 / 2 ≤ x) :
    |Comparison.coefficient x| ≤ 11 / 1000 := by
  rw [Comparison.coefficient_eq_right hx]
  have h := weightedCurvatureRange_sound 7599 right_clamp_checked.1
    (Comparison.knot_mem_support (i := 360000) (by norm_num))
    (by norm_num [Comparison.knot, referenceMesh, StrictKnotMesh.panelLeft,
      StrictKnotMesh.panelRight, StrictKnotMesh.knot])
  apply (abs_le_absMax h).trans
  have hc := (Rat.cast_le (K := ℝ)).mpr right_clamp_checked.2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hc
  exact hc

end

end DeGregorio.Stability.Refined.Canonical.Margins
