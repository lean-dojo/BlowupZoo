/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.InteriorVariation

/-!
# Curvature on the first 7999 open paper panels

The finite midpoint certificate and the logarithmic translation estimate give
the range `[-3/2,5/2]` throughout each open panel before the last one. This is a
continuum bound for the frozen candidate, with no numerical hypotheses.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Curvature

/-- An open paper panel contains no mesh knot. -/
theorem referencePanel_ne_knot (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    ∀ k, x ≠ referenceMesh.knot k := by
  intro k
  by_cases hk : k ≤ i.castSucc
  · exact (lt_of_le_of_lt (referenceMesh.strictMono_knot.monotone hk) hx.1).ne'
  · have hk' : i.succ ≤ k := by
      change i.val + 1 ≤ k.val
      have : ¬ k.val ≤ i.val := hk
      omega
    exact (lt_of_lt_of_le hx.2 (referenceMesh.strictMono_knot.monotone hk')).ne

/-- Reflection of a point in an open positive panel lies below every mesh knot. -/
theorem neg_referencePanel_ne_knot (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    ∀ k, -x ≠ referenceMesh.knot k := by
  have hleft : 0 ≤ referenceMesh.panelLeft i := by
    simpa only [referenceMesh_endpoints.1, StrictKnotMesh.panelLeft] using
      referenceMesh.strictMono_knot.monotone (Fin.zero_le i.castSucc)
  intro k
  have hk : 0 ≤ referenceMesh.knot k := by
    simpa only [referenceMesh_endpoints.1] using
      referenceMesh.strictMono_knot.monotone (Fin.zero_le k)
  exact (lt_of_lt_of_le (neg_neg_of_pos (hleft.trans_lt hx.1)) hk).ne

/-- Every point in a panel before the last stays a full cell away from ten. -/
theorem referencePanel_subset_interior (i : Fin 8000) (hi : i.val < 7999) :
    Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) ⊆ Icc (0 : ℝ) (10 - 1 / 800) := by
  intro x hx
  have hi' : (i.val : ℝ) ≤ 7998 := by exact_mod_cast (show i.val ≤ 7998 by omega)
  have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  rw [← panelLeftQ_cast, ← panelRightQ_cast] at hx
  simp only [panelLeftQ, panelRightQ] at hx
  push_cast at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The paper midpoint belongs to its closed source panel. -/
theorem referenceMidpoint_mem_panel (i : Fin 8000) :
    (referenceMidpointQ i : ℝ) ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  rw [← panelLeftQ_cast, ← panelRightQ_cast]
  simp only [panelLeftQ, panelRightQ, referenceMidpointQ]
  push_cast
  constructor <;> linarith

/-- Certified curvature throughout each of the first 7999 open paper panels. -/
theorem candidateCurvature_mem_cell (i : Fin 8000) (hi : i.val < 7999) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x ∈
      Icc (-3 / 2 : ℝ) (5 / 2) := by
  have hc := Convolution.CurvatureBounds.candidateCurvature_mem i
  have hm := referenceMidpoint_mem_panel i
  have hd := abs_candidateCurvature_sub_le
    (referencePanel_subset_interior i hi ⟨hx.1.le, hx.2.le⟩)
    (referencePanel_subset_interior i hi hm)
    (Convolution.abs_sub_referenceMidpoint_le i ⟨hx.1.le, hx.2.le⟩)
    (referencePanel_ne_knot i hx) (neg_referencePanel_ne_knot i hx)
    (by simpa using referenceMidpoint_ne_knot false i)
    (by simpa using referenceMidpoint_ne_knot true i)
  have hdiff := abs_le.mp hd
  exact ⟨by linarith [hc.1, hdiff.1], by linarith [hc.2, hdiff.2]⟩

end DeGregorio.Stability.Nonlocal.Canonical.Curvature
