/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.BlendSlots
import AffineCore.Skeleton.Framework.StageAux.BlendTrackLettersOfStanding

/-!
# The letter bounds for tracking in the blend

We prove the leaf `BlendTrackLettersRec`: for a generic stage in standing, the blend bands for `a`
and `b` keep `√(ab)` within `1 ± kGamma εs` of the rate `Γ`, the upper blend band of the growing
mode times `1 + kLogCoef εs` is at most `(1 + kTopPair εs) N / σ_{j-1}`, and `εs ≤ 1`. The proof is
`BlendTrackLettersOfStanding.letters_of_standing`.
-/

public section

namespace AffineCore.Leaves

open AffineCore.Skeleton.StageAux in
/-- Every generic stage in standing satisfies the letter inequalities `BlendTrackReadback.Letters`
used to track the blend. -/
theorem BlendTrackLettersRec.proof : BlendTrackLettersRec :=
  fun d hst ↦ BlendTrackLettersOfStanding.letters_of_standing d hst

end AffineCore.Leaves
