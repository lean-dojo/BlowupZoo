/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Algebra
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Replay
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Checks

/-! # The canonical mixed-moment coefficient satisfies the requested budget

Integer Bernstein comparisons enclose the exact spline, including the certified
slope error, on each paper panel. A second finite check assigns these panels to
261 rational boxes and verifies the normalized coefficient throughout each box.
The resulting bound has no spatial certificate hypotheses.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open Profiles Set CAS.Continuum RationalInterval

/-- A paper panel and its checked row lie in the assigned coefficient box. -/
private theorem box_enclosures (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    let b := coefficientBox (boxAddress i.val)
    (boxRange b).MemReal x ∧
      (profileRange b.bounds).MemReal (normalizedProfile x) ∧
      (denominatorRange b.bounds).MemReal (normalizedDenominator x) := by
  obtain ⟨_, hfirst, hlast, hp, hslo, hshi⟩ := all_box_cover_checks i
  have hrow := all_control_checks i
  have hP := hrow.profile_bound i (row i.val) hx hpanel
  have hS := hrow.denominator_bounds i (row i.val) hx hpanel
  have hleft : ((coefficientBox (boxAddress i.val)).first : ℝ) / 800 ≤ x := by
    have hl : (i.val : ℝ) / 800 ≤ x := hpanel.1
    have hf : ((coefficientBox (boxAddress i.val)).first : ℝ) ≤ i.val := by
      exact_mod_cast hfirst
    linarith only [hl, hf]
  have hright : x ≤ ((coefficientBox (boxAddress i.val)).last : ℝ) / 800 := by
    have hr : x ≤ ((i.val : ℝ) + 1) / 800 := by
      have h := hpanel.2
      change x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hl : (i.val : ℝ) + 1 ≤ (coefficientBox (boxAddress i.val)).last := by
      exact_mod_cast Nat.succ_le_iff.mpr hlast
    linarith only [hr, hl]
  have hp' : ((row i.val).profileUpper : ℝ) ≤
      (coefficientBox (boxAddress i.val)).bounds.profileUpper := by exact_mod_cast hp
  have hslo' : ((coefficientBox (boxAddress i.val)).bounds.denominatorLower : ℝ) ≤
      (row i.val).denominatorLower := by exact_mod_cast hslo
  have hshi' : ((row i.val).denominatorUpper : ℝ) ≤
      (coefficientBox (boxAddress i.val)).bounds.denominatorUpper := by exact_mod_cast hshi
  refine ⟨?_, ?_, ?_⟩
  · simp only [boxRange, MemReal, hull_lo, hull_hi, const_lo, const_hi]
    push_cast
    exact ⟨(min_le_left _ _).trans hleft, hright.trans (le_max_right _ _)⟩
  · simp only [profileRange, MemReal, hull_lo, hull_hi, const_lo, const_hi]
    push_cast
    refine ⟨(min_le_left _ _).trans (normalizedProfile_pos hx).le, ?_⟩
    exact (hP.trans (div_le_div_of_nonneg_right hp' (by norm_num))).trans
      (le_max_right _ _)
  · simp only [denominatorRange, MemReal, hull_lo, hull_hi, const_lo, const_hi]
    push_cast
    exact ⟨(min_le_left _ _).trans
        ((div_le_div_of_nonneg_right hslo' (by norm_num)).trans hS.1),
      (hS.2.trans (div_le_div_of_nonneg_right hshi' (by norm_num))).trans
        (le_max_right _ _)⟩

/-- Checked coefficient boxes certify the supplied budget throughout the support. -/
private theorem coefficientMajorantWith_le (parameters : MomentParameters)
    (hparameters : parameters.Valid)
    (hchecks : ∀ j : Fin coefficientBoxes.size, BoxCoefficientCheckWith parameters j.val)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    coefficientMajorantWith parameters x ≤ (parameters.budget : ℝ) := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨hX, hP, hS⟩ := box_enclosures i hx hi
  have hC := hchecks ⟨boxAddress i.val, (all_box_cover_checks i).1⟩
  have hs := coefficientRangeWith_sound parameters hX hP hS hC.1
  rw [coefficientMajorantWith_eq_normalized parameters hparameters hx]
  exact hs.2.trans (by exact_mod_cast hC.2)


/-- The exact canonical coefficient satisfies the mixed-moment budget everywhere. -/
theorem coefficientMajorant_le {x : ℝ} (hx : x ∈ Ioo 0 10) :
    coefficientMajorant x ≤ (canonicalMomentParameters.budget : ℝ) := by
  have h := coefficientMajorantWith_le canonicalMomentParameters
    canonicalMomentParameters_valid all_box_coefficient_checks hx
  simpa only [coefficientMajorant] using h

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant
