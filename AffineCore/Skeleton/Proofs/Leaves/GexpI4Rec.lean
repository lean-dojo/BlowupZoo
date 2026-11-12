/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GExpansionLeaves

/-!
# The growth expansion, item I4

We prove `GexpI4Rec`: along a generic growth run in `GExpansion.Along`, the covector length of the
top layer stays in `[e^{-2 kGrowthDrift εs}, e^{2 kGrowthDrift εs}]`.
-/

public section

namespace AffineCore.Leaves

open AffineCore.Skeleton.StageAux

/-- Along every generic growth run in `Along`, `e^{-2k εs} ≤ ‖ζ_top‖ ≤ e^{2k εs}` with `k =
kGrowthDrift`. -/
theorem GexpI4Rec.proof : GexpI4Rec := by
  intro d c x hst hal
  have hk0 : 0 ≤ d.L.kGrowthDrift * d.epsS := (mul_pos hst.hL.kGrowthDrift_pos hst.hεs).le
  have hk : d.L.kGrowthDrift * d.epsS ≤ 1 / 2 := by
    have h1 := hst.hsmall.blend_chi1
    have h2 : 0 ≤ d.L.kBlendDrift * d.epsS := (mul_pos hst.hL.kBlendDrift_pos hst.hεs).le
    linarith
  exact GExpansionLeaves.gexp_I4_of_letters d hal.2.2.2 (by rw [hst.hcGeq]; rfl)
    (by rw [hst.hcGeq]; rfl) hk0 hk

end AffineCore.Leaves
