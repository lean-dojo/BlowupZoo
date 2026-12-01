/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure

/-!
# Step H (viii) from its mass and frame parts

We prove `HoldFramesStatement`: under the hypotheses of the frame part of Step H (viii), the whole
of Step H (viii) holds at every stage `m ≥ 2`, as the pair of its mass part
`HoldStrainMassStatement` and its frame part `HoldFlowMapsStatement`, both taken as hypotheses.
-/

public section

namespace AffineCore.StageAnalysis

/-- Step H (viii) holds at every later stage once its mass part and its frame part do. -/
theorem HoldFramesStatement.proof (hmass : HoldStrainMassStatement)
    (hframe : HoldFlowMapsStatement) :
    HoldFramesStatement := by
  intro W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m hm hND hHb hNDb hH hidx1
      hidx2 hG hGh hB hS
    h13 h14 h14m h14s hcl hroot hsm hlv hwit hclk h3 h4 hNDall hidxall hfr hzeta hmass0
  exact ⟨hmass W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m hm hND hHb hNDb
      hH hidx1 hidx2 hG
      hGh hB hS h13 h14 h14m h14s hcl hroot hsm hlv hwit hclk h3 h4,
    hframe W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m hm hND hHb hNDb hH hidx1 hidx2 hG
      hGh hB hS h13 h14 h14m h14s hcl hroot hsm hlv hwit hclk h3 h4 hNDall hidxall hfr hzeta hmass0⟩

end AffineCore.StageAnalysis
