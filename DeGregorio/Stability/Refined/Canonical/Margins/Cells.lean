/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.Mesh
public import DeGregorio.Stability.Refined.Canonical.Margins.Ranges

/-!
# Soundness of the two comparison margin cell checks

The curvature and comparison coefficient are the canonical functions.
The fine interpolation geometry, including both constant clamps, discharges the
coefficient enclosure. A successful rational check therefore proves the margin
on the entire closed paper cell, rather than just at its midpoint.
-/

@[expose] public noncomputable section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set CAS.Splines CAS.Continuum RationalInterval Profiles
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

/-- A paper cell away from the first and last cell lies in the open support. -/
private theorem mem_interior_of_panel (i : Fin 8000) (hi : 1 ≤ i.val) (hi' : i.val < 7999)
    {x : ℝ} (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    x ∈ Ioo (0 : ℝ) 10 := by
  have h₁ : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
  have h₂ : (i.val : ℝ) + 1 ≤ 7999 := by exact_mod_cast hi'
  simp only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
    StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
    Nat.cast_one, mem_Icc] at hx
  constructor <;> linarith [hx.1, hx.2]

/-- The comparison range encloses the clamped fine-mesh interpolant on every cell. -/
private theorem coefficientRange_sound (i : Fin 8000) {K : RationalInterval}
    (hK : coefficientRange i = some K) {x : ℝ}
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    K.MemReal (Comparison.coefficient x) := by
  unfold coefficientRange coefficientPanel at hK
  split at hK
  next hi =>
    have hi' : (i.val : ℝ) + 1 ≤ 400 := by exact_mod_cast hi
    have hx := hpanel.2
    simp only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] at hx
    rw [Comparison.coefficient_eq_left (by linarith)]
    exact weightedCurvatureRange_sound ⟨400, by omega⟩ hK
      (Comparison.knot_mem_support (by norm_num))
      (by norm_num [Comparison.knot, referenceMesh, StrictKnotMesh.panelLeft,
        StrictKnotMesh.panelRight, StrictKnotMesh.knot])
  next hi =>
    split at hK
    next hi' =>
      have hil : (7600 : ℝ) ≤ i.val := by exact_mod_cast hi'
      have hx := hpanel.1
      simp only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot,
        Fin.val_castSucc] at hx
      rw [Comparison.coefficient_eq_right (by linarith)]
      exact weightedCurvatureRange_sound ⟨7599, by omega⟩ hK
        (Comparison.knot_mem_support (by norm_num))
        (by norm_num [Comparison.knot, referenceMesh, StrictKnotMesh.panelLeft,
          StrictKnotMesh.panelRight, StrictKnotMesh.knot])
    next hi' =>
      apply coefficient_mem_of_weighted_curvature i (by omega) (by omega) hpanel
      intro y hy
      exact weightedCurvatureRange_sound i hK
        (mem_interior_of_panel i (by omega) (by omega) hy) hy

/-- Both checked margins hold on their respective factor supports throughout the closed cell. -/
theorem marginCellCheck_sound (i : Fin 8000) (hi : 1 ≤ i.val) (hi' : i.val < 7999)
    (hcheck : marginCellCheck i.val = true) {x : ℝ}
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (i.val < 4800 →
      0 ≤ Comparison.margin x (f₀ x) (originProfileFactor f₀ (deriv f₀) x)
        (deriv (deriv u₀) x) (Comparison.coefficient x)) ∧
    (3200 ≤ i.val →
      0 ≤ Comparison.margin x (f₀ x) (rightProfileFactor 10 f₀ (deriv f₀) x)
        (deriv (deriv u₀) x) (Comparison.coefficient x)) := by
  have hx := mem_interior_of_panel i hi hi' hpanel
  have hX := (ranges_mem_actual i hx hpanel).1
  have hF := (ranges_mem_actual i hx hpanel).2.1
  simp only [marginCellCheck, dite_eq_left i.isLt,
    ite_eq_left (show 1 ≤ i.val ∧ i.val < 7999 from ⟨hi, hi'⟩)] at hcheck
  cases hU : curvatureRange i with
  | none => simp only [hU, Bool.false_eq_true] at hcheck
  | some U =>
    cases hK : coefficientRange i with
    | none => simp only [hU, hK, Bool.false_eq_true] at hcheck
    | some K =>
      simp only [hU, hK, Bool.and_eq_true] at hcheck
      have hu := curvatureRange_sound i hU hx hpanel
      have hk := coefficientRange_sound i hK hpanel
      constructor
      · intro horigin
        have hc := hcheck.1
        simp only [ite_eq_left horigin, decide_eq_true_eq] at hc
        exact (Rat.cast_nonneg.mpr hc).trans
          (marginRange_sound hX hF (originFactorRange_sound i hx hpanel) hu hk).1
      · intro hright
        have hc := hcheck.2
        simp only [ite_eq_left hright, decide_eq_true_eq] at hc
        exact (Rat.cast_nonneg.mpr hc).trans
          (marginRange_sound hX hF (rightFactorRange_sound i hx hpanel) hu hk).1

end DeGregorio.Stability.Refined.Canonical.Margins
