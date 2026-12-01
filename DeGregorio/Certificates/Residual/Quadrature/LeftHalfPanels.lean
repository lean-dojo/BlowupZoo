/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.Data.Replay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrating over the left half of the paper mesh

The first 4000 cells partition `[0,5]`. Telescoping their integrals lets us use
a single weighted estimate on that interval, including integrable singularities
at the origin or at a knot.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- Integrability on the left half of the support restricts to each of its cells. -/
theorem intervalIntegrable_referenceLeftPanel {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 5) (i : Fin 4000) :
    IntervalIntegrable f volume (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000)) := by
  apply hf.mono_set
  rw [uIcc_of_le (referenceMesh.panelLeft_lt_panelRight _).le,
    uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5)]
  have hi : (i.val : ℝ) + 1 ≤ 4000 := by exact_mod_cast i.isLt
  intro x hx
  simp only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
    StrictKnotMesh.knot, Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one] at hx
  constructor <;> linarith [hx.1, hx.2, Nat.cast_nonneg (α := ℝ) i.val]

/-- The first 4000 paper cells integrate exactly over `[0,5]`. -/
theorem sum_integral_reference_left_panels_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 5) :
    (∑ i : Fin 4000, ∫ x in referenceMesh.panelLeft (i.castAdd 4000)..
      referenceMesh.panelRight (i.castAdd 4000), f x) = ∫ x in (0 : ℝ)..5, f x := by
  have hp (k : ℕ) (hk : k < 4000) :
      IntervalIntegrable f volume ((k : ℝ) / 800) (((k + 1 : ℕ) : ℝ) / 800) := by
    simpa only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot, Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ] using
      intervalIntegrable_referenceLeftPanel hf ⟨k, hk⟩
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) / 800) (n := 4000) hp
  rw [Finset.sum_range] at h
  simpa only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
    StrictKnotMesh.knot, Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_zero, zero_div, Nat.cast_ofNat,
    show (4000 : ℝ) / 800 = 5 by norm_num] using h

end DeGregorio.Certificates.Residual
