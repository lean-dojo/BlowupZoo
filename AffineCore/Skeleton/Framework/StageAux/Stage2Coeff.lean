/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1Landing

/-!
# The coefficients of the second layer during its growth

`hasDerivWithinAt_zero_of_secondStageGrowth` reads the exact description `SecondStageGrowth` of the
second stage and concludes that the coefficients `a` and `b` of the second layer have derivative
zero on the growth window `[tIn 2, tA 2]`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage2Coeff

open StageAnalysis

/-- Under `SecondStageGrowth`, with `tA 2 ≤ tOne 2`, the coefficients `acoef` and `bcoef` of layer
`2` have derivative zero within `[tIn 2, tA 2]` at every point of that window. Both are constant
there because the description fixes them as explicit numbers on `[tIn 2, tOne 2]`. -/
theorem hasDerivWithinAt_zero_of_secondStageGrowth (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (h : SecondStageGrowth P ε N1 k S) (htA : S.tA 2 ≤ S.tOne 2) :
    ∀ t ∈ Icc (S.tIn 2) (S.tA 2),
      HasDerivWithinAt (S.acoef P N1 k 2) 0 (Icc (S.tIn 2) (S.tA 2)) t ∧
      HasDerivWithinAt (S.bcoef P N1 2) 0 (Icc (S.tIn 2) (S.tA 2)) t := by
  intro t ht
  have hsub : Icc (S.tIn 2) (S.tA 2) ⊆ Icc (S.tIn 2) (S.tOne 2) := Icc_subset_Icc le_rfl htA
  have ha : ∀ s ∈ Icc (S.tIn 2) (S.tA 2), S.acoef P N1 k 2 s =
      (P.A0 * Real.sin (S.sTilt P N1 k 2 + P.sStar) + S.Aamp P N1 1 (S.tB 1) *
        Real.sin (S.sTilt P N1 k 2)) /
        N P N1 2 :=
    fun s hs ↦ (h.1 s (hsub hs)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb : ∀ s ∈ Icc (S.tIn 2) (S.tA 2), S.bcoef P N1 2 s =
      N P N1 2 * Real.sin (S.sTilt P N1 k 2) :=
    fun s hs ↦ (h.1 s (hsub hs)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · exact (hasDerivWithinAt_const t _ _).congr_of_mem (fun s hs ↦ ha s hs) ht
  · exact (hasDerivWithinAt_const t _ _).congr_of_mem (fun s hs ↦ hb s hs) ht

end Stage2Coeff
end StageAux
end Skeleton
end AffineCore
