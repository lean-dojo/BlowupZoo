/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Levels

/-!
# Geometric sums and level sums

The bound of the source constants by `Mcal` and `LevelData.sumV`, the sum of the temperature
parts of levels `a` to `b - 1`. The level gains of a layer are summed with LeanPDE's
`PDE.Analysis.geom_sum_Ico_le_two_mul` (`Σ_{a ≤ n < b} δ^n ≤ 2 δ^a` for `δ ≤ 1/2`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

namespace CascadeCoeffs

/-- The source constants of levels `n ≤ 4k + 20` and orders `r ≤ k` are at most `Mcal k`. -/
theorem sfrak_le_Mcal (K : CascadeCoeffs) {k n r : ℕ} (hn : n ≤ 4 * k + 20) (hr : r ≤ k) :
    K.sfrak n r ≤ K.Mcal k := by
  have := K.le_Mcal hn hr
  have h1 := K.Ccal_nonneg n r; have h2 := K.Ccalp_nonneg n r; have h3 := K.Ccal_nonneg n 0
  linarith

end CascadeCoeffs

namespace LevelData

/-- The sum of the first components of the levels `a ≤ n < b`. -/
@[expose] def sumV (F : ℕ → Pair) (a b : ℕ) : P3 → ℝ := fun x ↦ ∑ n ∈ Finset.Ico a b, (F n).1 x

end LevelData

end AffineCore.Framework.Cascade
