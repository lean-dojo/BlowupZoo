/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A smooth radial cutoff

`rcut` is a smooth radial function on `ℝ^n` with values in `[0, 1]`, equal to one on the ball of
radius `1/2` and to zero outside the unit ball. It replaces the sharp truncation of kernels by a
smooth one.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

variable {n : ℕ}

/-- The smooth radial cutoff, `Real.smoothTransition (2 - 2 |z|)`. -/
@[expose] def rcut (z : En n) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace (En n)).toFun 2 ((2 : ℝ) • z)

/-- The cutoff in terms of `Real.smoothTransition`. -/
private theorem rcut_eq (z : En n) : rcut z = Real.smoothTransition (2 - 2 * ‖z‖) := by
  simp only [rcut, ContDiffBumpBase.ofInnerProductSpace, norm_smul, Real.norm_ofNat]
  norm_num

/-- The cutoff is smooth. -/
theorem rcut_contDiff : ContDiff ℝ ∞ (rcut : En n → ℝ) := by
  have h := (ContDiffBumpBase.ofInnerProductSpace (En n)).smooth
  have h2 : ContDiff ℝ ∞ (fun z : En n ↦ ((2 : ℝ), (2 : ℝ) • z)) := by fun_prop
  rw [← contDiffOn_univ]
  refine h.comp h2.contDiffOn ?_
  intro z _
  exact ⟨by norm_num [Set.mem_Ioi], Set.mem_univ _⟩

/-- The cutoff is one on the closed ball of radius `1/2`. -/
theorem rcut_eq_one_of_le {z : En n} (hz : ‖z‖ ≤ 1 / 2) : rcut z = 1 := by
  rw [rcut_eq]
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The cutoff vanishes outside the open unit ball. -/
theorem rcut_eq_zero_of_le {z : En n} (hz : 1 ≤ ‖z‖) : rcut z = 0 := by
  rw [rcut_eq]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cutoff is nonnegative. -/
theorem rcut_nonneg (z : En n) : 0 ≤ rcut z := by
  rw [rcut_eq]; exact Real.smoothTransition.nonneg _

/-- The cutoff is at most one. -/
theorem rcut_le_one (z : En n) : rcut z ≤ 1 := by
  rw [rcut_eq]; exact Real.smoothTransition.le_one _

/-- The cutoff is supported in the closed unit ball and has compact support. -/
theorem rcut_support :
    Function.support (rcut : En n → ℝ) ⊆ closedBall 0 1 ∧
    tsupport (rcut : En n → ℝ) ⊆ closedBall 0 1
      ∧ HasCompactSupport (rcut : En n → ℝ) := by
  have h1 : Function.support (rcut : En n → ℝ) ⊆ closedBall 0 1 := by
    intro z hz
    rw [Function.mem_support] at hz
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hz (rcut_eq_zero_of_le (le_of_lt (not_le.mp h)))
  refine ⟨h1, ?_, ?_⟩
  · exact closure_minimal h1 isClosed_closedBall
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) h1

end BoussinesqBlowup.Lit.CalderonZygmund
