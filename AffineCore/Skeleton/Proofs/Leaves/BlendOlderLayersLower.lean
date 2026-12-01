/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.BlendOlderLayersUpper

/-!
# Lower recovery of the carried blend boxes

We prove `BlendOlderLayersLowerStatement`, the stage-schema leaf for the lower edges of all blend
boxes from index 10 on, the carried boxes of the older layers (their vorticities, gradient ratios
and relative tilts). The bands come from the recovery of the older layers in Lemma 4.13(d),
`OlderLayersDriftAlongStatement`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

open AffineCore.StageAnalysis Leaves.BlendOlderLayersUpperStatement in
/-- For every blend box index `n ≥ 10` and every generic stage, a blend-phase solution in the
assumed bands keeps the carried observable `n` above its recovered lower edge. Derived from
`OlderLayersDriftAlongStatement`. -/
theorem BlendOlderLayersLowerStatement.proof (hrec : OlderLayersDriftAlongStatement) :
    BlendOlderLayersLowerStatement := by
  intro n h10 d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (carriedB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hrec h10 hn
      hG hGsol hhit c
    hc x hx hx0 hA t ht).1

end AffineCore.Leaves
