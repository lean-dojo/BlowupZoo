/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Parity
public import AffineCore.Cascade.Construction.Lem56CLevel12Aux

/-!
# The period mean of an odd profile

An odd `2π` periodic profile has mean zero over a period. With it, the temperature of level
zero, `PΘ(t) F(s) f(a / ℓ)`, has zero `s` mean (`lem_5_6_C_asm_lvV_mean_zero`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.SourceMeans

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- An odd `2π` periodic `F` has zero mean over a period. -/
theorem lem_5_6_C_asm_pmean_odd {F : ℝ → ℝ} (hFodd : ∀ s, F (-s) = -F s)
    (hFper : Function.Periodic F (2 * π)) : lem_5_6_C_pmean F = 0 := by
  rw [← lem_5_6_C_lvl_smean_slift F (0 : P3)]
  refine sOdd_smean_eq_zero (fun x ↦ ?_) (fun x ↦ ?_) 0
  · simp [hFodd]
  · show F (x + sPer).2.1 = F x.2.1
    simp [sPer, hFper x.2.1]

end AffineCore.Construction.Cascade.SourceMeans
