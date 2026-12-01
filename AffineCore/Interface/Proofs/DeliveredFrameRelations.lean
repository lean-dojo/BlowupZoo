/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Stage1Basics

public import AffineCore.Interface.Statement.Hypotheses

/-!
# Proposition 6.1: the facts of Section 2

At every stage the flow maps are inverse to each other with `det M = 1`, `ζ = M⁻ᵀ p` with `|p| = 1`,
`M' = D M`, and the strain below is trace free (`DeliveredFrameRelationsStatement.proof`). They come
from the loop equations of Lemma S.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open Planar Cascade StageAnalysis TwoScale

namespace Interface

namespace DeliveredFrameRelationsStatement

/-- The strain `D_below` of every stage is trace free, since rotations and shears are. -/
theorem s2_tr_Dbelow (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (t : ℝ) : Mat2.tr (S.Dbelow P N1 k m t) = 0 := by
  unfold SkeletonReadout.Dbelow
  rw [Mat2.tr_add, Mat2.tr_smul, Mat2.tr_rotGen, mul_zero, zero_add, Mat2.tr_sum]
  refine Finset.sum_eq_zero (fun j _ ↦ ?_)
  rw [Mat2.tr_smul, Mat2.tr_outer_perp, mul_zero]

/-- The facts of Section 2 at stage `m`, from the loop equations and the clause `FlowMapBounds` of
Lemma S.
-/
private theorem s2_core (P : DesignParams) (W : StageWindows) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m) (hloop : LoopEquations P N1 k S)
    (hf : FlowMapBounds W P N1 k S) :
    FrameRelations P N1 k S m := by
  obtain ⟨-, hAll, -, hp⟩ := hloop.1 m hm
  intro t ht
  obtain ⟨hMd, hζ, -, -⟩ := hAll t ht
  obtain ⟨h1, h2, hdet⟩ := hf.1 m hm t ht
  refine ⟨⟨?_, ?_⟩, hdet, hζ, ?_, hMd, s2_tr_Dbelow P N1 k S m t⟩
  · rw [h2]
    rfl
  · rw [h1]
    rfl
  · rw [hp]
    exact Skeleton.StageAux.Stage1Basics.norm_unitAt _

end DeliveredFrameRelationsStatement

open Interface.DeliveredFrameRelationsStatement in
/-- The facts of Section 2 hold at every stage for every readout in standing with Theorem A. -/
theorem DeliveredFrameRelationsStatement.proof : DeliveredFrameRelationsStatement := by
  intro W Lc A C P B ε _ K N1 k S hA _ m hm
  have hf : ReadoutFacts W P ε N1 k S := hA.skel.facts
  exact s2_core P W N1 k S m hm hf.loop hf.f

end Interface

end AffineCore
