module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Calculus

/-!
# A smooth representative on one set and vanishing on another

## Motivation
Which linear combinations retain an extendible smooth branch without being globally smooth?

## The idea
Add and scale the representatives on the first set; the same operations preserve zero on the
second. No topological closure, compatibility of boundary jets or extension theorem is used.

## Main results
* `smoothBranchSpace` (all): the algebraic subspace associated to two arbitrary sets.
* `laplacian_mem_smoothBranchSpace` (all): the coordinate Laplacian loses two orders.

## Relations
Uses `ContDiff.add` and `ContDiff.const_smul`. A finite separated convolution uses this space.

## What stays open
Membership gives no quantitative bound for the representative.
-/

@[expose] public section

namespace PDE.Analysis

open Set

/-- Functions with a global smooth representative of order `k` on `U`, and zero on `V`. -/
def smoothBranchSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : WithTop ℕ∞) (U V : Set E) :
    Submodule ℝ (E → F) where
  carrier := {f | (∃ g, ContDiff ℝ k g ∧ EqOn f g U) ∧ EqOn f 0 V}
  zero_mem' := ⟨⟨0, contDiff_const, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f h ⟨⟨g, hg, hfg⟩, hf⟩ ⟨⟨l, hl, hhl⟩, hh⟩
    exact ⟨⟨g + l, hg.add hl, fun x hx ↦ congrArg₂ (· + ·) (hfg hx) (hhl hx)⟩,
      fun x hx ↦ by simp [Pi.add_apply, hf hx, hh hx]⟩
  smul_mem' := by
    rintro c f ⟨⟨g, hg, hfg⟩, hf⟩
    exact ⟨⟨c • g, hg.const_smul c, fun x hx ↦ congrArg (c • ·) (hfg hx)⟩,
      fun x hx ↦ by simp [Pi.smul_apply, hf hx]⟩

open Filter Topology

/-- Locality on two open sets transfers a branch to the Laplacian and preserves vanishing.
No differentiability across either boundary is needed. -/
theorem laplacian_mem_smoothBranchSpace {n : ℕ} {f : ℝ^n → ℝ} {k l : WithTop ℕ∞}
    {U V : Set (ℝ^n)} (hU : IsOpen U) (hV : IsOpen V) (hkl : l + 2 ≤ k)
    (hf : f ∈ smoothBranchSpace k U V) : laplacian f ∈ smoothBranchSpace l U V := by
  obtain ⟨⟨g, hg, he⟩, hz⟩ := hf
  refine ⟨⟨laplacian g, hg.coordinate_laplacian hkl, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · exact EuclideanLaplacian.laplacian_congr_nhds (eventuallyEq_of_mem (hU.mem_nhds hx) he)
  · exact (EuclideanLaplacian.laplacian_congr_nhds (eventuallyEq_of_mem (hV.mem_nhds hx) hz)).trans
      (laplacian_const 0 x)

end PDE.Analysis
