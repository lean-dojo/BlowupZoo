/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GExpansionWindowAk

/-!
# The relative window of the effective gradient

We prove `GexpWindowAkRec`: along a generic growth run, the effective gradient `calG` of the top
layer is within relative error `K εs` of `Aamp_prev ‖ζ‖ sin ϑ`, for the constant built from `kEpsA`,
`kGrowthDrift`, `C_ϑ` and `kRhoIncr`. It combines the four items I1 to I4.
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux

/-- Along every generic growth run, `|calG - Aamp_prev ‖ζ‖ sin ϑ| ≤ K εs Aamp_prev ‖ζ‖ sin ϑ` when
`K εs ≤ 1/2`. Derived from items I1 to I4. -/
theorem GexpWindowAkRec.proof (h1 : GexpI1Rec) (h2 : GexpI2Rec) (h3 : GexpI3Rec)
    (h4 : GexpI4Rec) : GexpWindowAkRec := by
  intro d c x hst hA hsm
  have hε : 0 ≤ d.epsS := hst.hεs.le
  have hincr : 0 ≤ d.L.kRhoIncr := hst.hL.kRhoIncr_pos.le
  have h4' : GExpansion.I4 d c x (2 * (d.L.kGrowthDrift + d.L.kRhoIncr)) :=
    GExpansionWindowAk.I4_mono d c x (by linarith) hε (h4 d c x hst hA)
  have hKog : GExpansion.K_og d.W = 1 + 8 * d.W.Cvth := rfl
  have h := GExpansionWindowAk.gWindowAkappaAlong_of d hst c x (h1 d c x hst hA) (h2 d c x hst hA)
    (h3 d c x hst hA) h4' (by rw [hKog]; linarith)
  rw [hKog] at h
  exact h

end AffineCore.Leaves
