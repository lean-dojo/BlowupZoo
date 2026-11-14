/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public import BoussinesqBlowup.Analysis.Taylor

/-!
# A cosine bound

The elementary bound `|cos x - 1| ≤ x ^ 2 / 2`, `abs_cos_sub_one_le_sq_div_two`, which is item
(iv) of Lemma 2.6 in the Cm24 numbering. The Euler ring and the affine core use it to compare
cosines of small phases with one.
-/

public section

set_option autoImplicit false

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

/-- The cosine differs from one by at most half the square of its argument:
`|cos x - 1| ≤ x ^ 2 / 2` for every real `x`. -/
theorem abs_cos_sub_one_le_sq_div_two (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one x])]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

end BoussinesqBlowup.Analysis
