/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.StageStep.Landing.Prefix.DressingBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.NextStage.StageHyps.StateTransport

/-!
# The class facts of the drive

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `chain_drive_classfacts_aux_fan`: For unit vectors at angle `δ`, `(v_0 - w_0)^2 ≤ δ^2` and `‖v -
  w‖^2 ≤ δ^2`.
* `chain_drive_classfacts_aux_perp`: Identities for perpendiculars and unit vectors near `e_1`.
* `chain_drive_classfacts_aux_closure`: A bound on `(a, b)` passes to `[a, b]` by continuity.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- For unit vectors at angle `δ`, `(v_0 - w_0)^2 ≤ δ^2` and `‖v - w‖^2 ≤ δ^2`. -/
theorem chain_drive_classfacts_aux_fan (v w : R2) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (δ : ℝ)
    (hcos : Real.cos δ = inner ℝ v w) : (v 0 - w 0) ^ 2 ≤ δ ^ 2 ∧ ‖v - w‖ ^ 2 ≤ δ ^ 2 := by
  have h1 : ‖v - w‖ ^ 2 = 2 - 2 * inner ℝ v w := by
    rw [@norm_sub_sq_real, hv, hw]; ring
  have h2 : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
  have h3 : (v 0 - w 0) ^ 2 ≤ ‖v - w‖ ^ 2 := by
    have := (WindowKit.child_sweep_band_aux_frame (v - w)).2.2.2.2
    simp only [PiLp.sub_apply] at this
    rw [this]; nlinarith [sq_nonneg (v 1 - w 1)]
  constructor <;> nlinarith

/-- Identities for perpendiculars and unit vectors near `e_1`. -/
theorem chain_drive_classfacts_aux_perp (a b : R2) :
    inner ℝ a (perp b) = -(inner ℝ (perp a) b) ∧ inner ℝ b (perp b) = 0 ∧
    (‖a‖ = 1 → ‖a - e 1‖ ^ 2 = 2 - 2 * a 1) ∧ inner ℝ a (perp b) ^ 2 ≤ ‖a - b‖ ^ 2 * ‖b‖ ^ 2 := by
  have h1 : inner ℝ a (perp b) = -(a 0 * b 1) + a 1 * b 0 := by
    rw [inner_coord]; simp [perp, e]
  have h2 : inner ℝ (perp a) b = -(a 1 * b 0) + a 0 * b 1 := by
    rw [inner_coord]; simp [perp, e]
  have h3 : inner ℝ b (perp b) = 0 := by
    rw [inner_coord]; simp only [perp, e]; simp; ring
  have hna := (WindowKit.child_sweep_band_aux_frame a).2.2.2.2
  have hnb := (WindowKit.child_sweep_band_aux_frame b).2.2.2.2
  have hnab := (WindowKit.child_sweep_band_aux_frame (a - b)).2.2.2.2
  simp only [PiLp.sub_apply] at hnab
  refine ⟨by rw [h1, h2]; ring, h3, fun ha ↦ ?_, ?_⟩
  · have hne := (WindowKit.child_sweep_band_aux_frame (a - e 1)).2.2.2.2
    simp only [PiLp.sub_apply] at hne
    rw [hne]; rw [ha] at hna; simp [e]; nlinarith
  · rw [h1, hnab, hnb]
    nlinarith [sq_nonneg ((a 0 - b 0) * b 0 + (a 1 - b 1) * b 1)]

/-- A bound on `(a, b)` passes to `[a, b]` by continuity. -/
theorem chain_drive_classfacts_aux_closure (f : ℝ → ℝ) (a b B : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, |f x| ≤ B) : ∀ x ∈ Icc a b, |f x| ≤ B := by
  have hZ : IsClosed {x ∈ Icc a b | |f x| ≤ B} :=
    (hf.abs).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := B))
  have hsub : Ioo a b ⊆ {x ∈ Icc a b | |f x| ≤ B} := fun x hx ↦ ⟨Ioo_subset_Icc_self hx, h x hx⟩
  have hcl := closure_minimal hsub hZ
  rw [closure_Ioo hab.ne] at hcl
  exact fun x hx ↦ (hcl hx).2

end Tower
end BoussinesqBlowup
