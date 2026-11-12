/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Readout

/-!
# Flow maps up to a time

`FramesUpTo S P N1 k n T` says that the flow maps of the stages `1 ≤ j ≤ n` exist up to the time
`T`: each starts at the identity at its planting time, solves `M' = Dbelow M` and is continuous up
to `T`, together with its strain below.
-/

public section

open Set

namespace AffineCore
namespace Leaves

/-- For each stage `1 ≤ j ≤ n`, `tIn j ≤ T`, the strain below and the flow map are continuous on
`[tIn j, T]`, the flow map solves `M' = Dbelow M` there and starts at the identity. -/
@[expose]
def FramesUpTo (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (T : ℝ) :
    Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ n →
    S.tIn j ≤ T ∧
    ContinuousOn (fun t ↦ S.Dbelow P N1 k j t) (Icc (S.tIn j) T) ∧
    ContinuousOn (S.M j) (Icc (S.tIn j) T) ∧
    (∀ t ∈ Ioo (S.tIn j) T, HasDerivAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) t) ∧
    S.M j (S.tIn j) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

end Leaves
end AffineCore
