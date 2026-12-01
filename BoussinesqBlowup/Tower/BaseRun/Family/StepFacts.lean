/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.StageStep.ControlSmooth
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.TowerEstimates.PDE
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Tower.BaseRun.Selection
import CAS.CEGA

/-!
# The step facts of the base stage

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `base_stepFacts_aux_svCoast`: On the base stage every crossing comes at slow time at least `1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer PDE

/-- On the base stage every crossing comes at slow time at least `1`. -/
theorem base_stepFacts_aux_svCoast {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr) (t₁ : ℝ)
    (ht₀ : T₀.t 0 = 0)
    (hSD : ∀ s ∈ Icc 0 t₁, StageDrive T₀ T' 0 s) (hms : 0 < T'.manStart 1)
    (hϖ : 0 < T'.varpiS 0) (hψ : 0 < T'.psi0 1) (hψ' : T'.psi0 1 ≤ 1 / 100) :
    ∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.ofSlow 0 sv ≤ t₁ → 1 ≤ sv := by
  intro sv hsv hsvt
  by_contra hlt
  push Not at hlt
  have hofs : T'.manStart 1 ≤ T'.ofSlow 0 sv := by
    unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv.1.le hϖ.le)
  have hslow : T'.slow 0 (T'.ofSlow 0 sv) = sv := by
    change T'.varpiS 0 * (T'.manStart (0 + 1) + sv / T'.varpiS 0 - T'.manStart (0 + 1)) = sv
    field_simp; ring
  have hu : T'.ofSlow 0 sv ∈ Icc 0 t₁ := ⟨hms.le.trans hofs, hsvt⟩
  have hcoast := (hSD _ hu).2.2.2.2.2.2.2.1 (T'.ofSlow 0 sv) ⟨by rw [ht₀]; exact hu.1, le_rfl⟩ hofs
    (by rw [hslow]; exact hlt.le)
  have hcross := hsv.2.2
  unfold overTilt at hcross
  have hp := ReducedSystem.flatRealizedControl_smooth_step_aux sv
  have hψpi : T'.psi0 1 < Real.pi / 2 := by linarith only [hψ', Real.pi_gt_three]
  have htanψ : Real.tan (T'.psi0 1) ≤ 4 / 3 * T'.psi0 1 := by
    have h := stepFacts_suppliers_aux_tan _ hψ hψ'
    have htpos : 0 < Real.tan (T'.psi0 1) := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hψpi
    rw [le_div_iff₀ htpos] at h; linarith only [h]
  have htan_le : Real.tan (T'.psi0 1 * flatControl sv) ≤ Real.tan (T'.psi0 1) := by
    unfold flatControl
    have h0 : 0 ≤ T'.psi0 1 * flatStep sv := mul_nonneg hψ.le hp.1
    have h1 : T'.psi0 1 * flatStep sv ≤ T'.psi0 1 := by nlinarith only [hp.2, hψ]
    rcases eq_or_lt_of_le h1 with he | hl
    · rw [he]
    · exact (Real.strictMonoOn_tan ⟨by linarith only [Real.pi_pos, h0], by linarith only [h1, hψpi]⟩
        ⟨by linarith only [Real.pi_pos, hψ], hψpi⟩ hl).le
  have htan0 : 0 ≤ Real.tan (T'.psi0 1 * flatControl sv) := by
    unfold flatControl
    apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg hψ.le hp.1)
    nlinarith only [hp.1, hp.2, hψpi.le, hψ]
  have hval : T'.childC 0 (T'.ofSlow 0 sv) * Real.tan (T'.psi0 1 * flatControl sv) /
      T'.psi0 1 ≤ 4 / 5 := by
    rw [div_le_iff₀ hψ]
    rcases le_or_gt 0 (T'.childC 0 (T'.ofSlow 0 sv)) with _ | hC0
    · calc T'.childC 0 (T'.ofSlow 0 sv) * Real.tan (T'.psi0 1 * flatControl sv)
          ≤ 3 / 5 * Real.tan (T'.psi0 1) := mul_le_mul hcoast htan_le htan0 (by norm_num)
        _ ≤ 4 / 5 * T'.psi0 1 := by nlinarith only [htanψ, hψ]
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hC0.le htan0, hψ]
  linarith only [hval, hcross]

end Tower
end BoussinesqBlowup
