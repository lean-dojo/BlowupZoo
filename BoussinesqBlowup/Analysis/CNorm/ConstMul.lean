/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Analysis.Presentation

/-!
# The `C^j` norm of a constant multiple

`cnorm_const_mul` shows that the `C^j` norm is absolutely homogeneous,
`cnorm j (a g) = |a| cnorm j g`, in `ℝ≥0∞`.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

/-- The `C^j` norm of `a g` is `|a|` times that of `g`. -/
theorem cnorm_const_mul (a : ℝ) (j : ℕ) (g : ℝ^2 → ℝ) :
    cnorm j (fun x ↦ a * g x) = ENNReal.ofReal |a| * cnorm j g := by
  have hc : ENNReal.ofReal |a| = (‖a‖₊ : ℝ≥0∞) := by
    rw [← Real.norm_eq_abs]; exact ofReal_norm a
  rw [hc]
  unfold cnorm
  simp only [iterPartial_const_mul, nnnorm_mul, ENNReal.coe_mul, ENNReal.mul_iSup]

end BoussinesqBlowup.Analysis
