/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.Data.Replay
public import PDE.Analysis.Approximation.Splines.HermiteRightRegularity

/-!
# The paper cells covering the two comparison regions outside their collars

The two comparison margins are checked panel by panel, so we record which panels of the mesh cover
each region. `exists_origin_margin_panel` shows that every `x` in `(1/800, 6)` lies in a closed
panel `i` with `1 ≤ i < 4800`, and `exists_right_margin_panel` that every `x` in `(4, 7999/800)`
lies in one with `3200 ≤ i < 7999`. The first and the last panel are the collars, which are treated
separately. `DeGregorio.Stability.Refined.Canonical.OriginMargin` and
`DeGregorio.Stability.Refined.Canonical.RightMargin` use the two lemmas.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set CAS.Splines Profiles

/-- A point of the support belongs to a reference panel with the corresponding index bounds. -/
private theorem exists_reference_panel {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 10) :
    ∃ i : Fin 8000, (i.val : ℝ) / 800 ≤ x ∧ x < ((i.val : ℝ) + 1) / 800 ∧
      x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_Ico (by norm_num)
    (by simpa only [referenceMesh_endpoints.1, referenceMesh_endpoints.2] using hx)
  have hl : (i.val : ℝ) / 800 ≤ x := by
    simpa only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot,
      Fin.val_castSucc] using hi.1
  have hr : x < ((i.val : ℝ) + 1) / 800 := by
    simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi.2
  exact ⟨i, hl, hr, hi.1, hi.2.le⟩

/-- Outside the origin collar, the origin factor uses cells 1 through 4799. -/
theorem exists_origin_margin_panel {x : ℝ} (hx : x ∈ Ioo (1 / 800 : ℝ) 6) :
    ∃ i : Fin 8000, 1 ≤ i.val ∧ i.val < 4800 ∧
      x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  obtain ⟨i, hl, hr, hi⟩ := exists_reference_panel
    (show x ∈ Ico (0 : ℝ) 10 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hlo : (0 : ℝ) < i.val := by linarith [hx.1]
  have hhi : (i.val : ℝ) < 4800 := by linarith [hx.2]
  have hlo' : 0 < i.val := by exact_mod_cast hlo
  have hhi' : i.val < 4800 := by exact_mod_cast hhi
  exact ⟨i, hlo', hhi', hi⟩

/-- Before the support collar, the right factor uses cells 3200 through 7998. -/
theorem exists_right_margin_panel {x : ℝ} (hx : x ∈ Ioo (4 : ℝ) (7999 / 800)) :
    ∃ i : Fin 8000, 3200 ≤ i.val ∧ i.val < 7999 ∧
      x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  obtain ⟨i, hl, hr, hi⟩ := exists_reference_panel
    (show x ∈ Ico (0 : ℝ) 10 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hlo : (3200 : ℝ) < (i.val : ℝ) + 1 := by linarith [hx.1]
  have hhi : (i.val : ℝ) < 7999 := by linarith [hx.2]
  have hlo' : 3200 < i.val + 1 := by exact_mod_cast hlo
  have hhi' : i.val < 7999 := by exact_mod_cast hhi
  exact ⟨i, by omega, hhi', hi⟩

end DeGregorio.Stability.Refined.Canonical.Margins
