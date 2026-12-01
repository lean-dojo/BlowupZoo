/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Angles
import BoussinesqBlowup.TowerEstimates.OlderLayers.PropagatorBound
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.NextStage.ChildGauge.GaugeScalars
import BoussinesqBlowup.StageStep.NextStage.LeverBudget
import CAS.CEGA

/-!
# The reduced state of the next stage

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `StateNextInputs.red_S7_aux_logA`: Under the gap law `log frakA n ≥ 67 n - 32.5` for `n ≥ 1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Under the gap law `log frakA n ≥ 67 n - 32.5` for `n ≥ 1`. -/
theorem StateNextInputs.red_S7_aux_logA (frakA rho : ℕ → ℝ) (h : Tower.Schedule.GapLaw frakA rho) :
    ∀ n : ℕ, 1 ≤ n → 67 * (n : ℝ) - 32.5 ≤ Real.log (frakA n) := by
  obtain ⟨h5, h10, -, -, -, -⟩ := Tower.Schedule.steer_small_facts_aux frakA rho h
  have hA := h.frakA_pos
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (1e15 : ℝ) ≤ frakA 1 := by
      have hstep : (1e10 : ℝ) * frakA 0 ≤ frakA 1 := by
        simpa only [Nat.sub_self] using h10 1 le_rfl
      nlinarith only [h5 0, hstep]
    have : Real.log 1e15 ≤ Real.log (frakA 1) := Real.log_le_log (by norm_num) h1
    have h2 : (67 : ℝ) * 1 - 32.5 ≤ Real.log 1e15 := by cega
    push_cast; linarith
  | succ n hn ih =>
    have hgap := h.gap n hn
    have hmult := h.mult (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at hmult
    have hAn := hA n
    have hA1 : 1 ≤ frakA n := by linarith [h5 n]
    have hexp : (2.5 : ℝ) + 3.17 * ((n : ℝ) - 1) ≥ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hpow : 1 ≤ frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) := Real.one_le_rpow hA1 hexp
    have hρ : Real.exp 67 ≤ rho (n + 1) := by nlinarith [Real.exp_pos (67 : ℝ)]
    have hstep : Real.exp 67 * frakA n ≤ frakA (n + 1) := by rw [hmult]; nlinarith
    have := Real.log_le_log (by positivity) hstep
    rw [Real.log_mul (Real.exp_pos _).ne' hAn.ne', Real.log_exp] at this
    push_cast at ih ⊢; linarith

end Tower
end BoussinesqBlowup
