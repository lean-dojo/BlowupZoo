/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.OrderChoice

public import AffineCore.Interface.Statement.Hypotheses

/-!
# The order of choice of the derivative counts

`OrderOfChoice`: for every design, master sequence `K` and `N₁ ≥ 1` with `K 0 ≤ log N₁`, the choice
`kOfMaster` of the number of controlled derivatives is admissible and passes its master thresholds
`K (k_m) ≤ log N_m` (`OrderOfChoice.proof`). The assembly picks `k_m` this way once `N₁` is fixed.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Interface

namespace OrderOfChoice

end OrderOfChoice

/-- For `N₁ ≥ 1` and `K 0 ≤ log N₁`, `kOfMaster P N₁ K` is `KAdmissible` and satisfies
`MasterSelected`, that is `K (k_m) ≤ log N_m` at every stage `m ≥ 1`. -/
theorem OrderOfChoice.proof : OrderOfChoice := by
  intro P K N1 h1 hK
  refine ⟨fun m _ ↦ Nat.findGreatest_le _, fun m hm ↦ ?_⟩
  have hNm : N1 ≤ N P N1 m := Construction.Cascade.OrderChoice.N1_le_N P h1 hm
  have h0 : K 0 ≤ Real.log (N P N1 m) :=
    le_trans hK (Real.log_le_log (lt_of_lt_of_le one_pos h1) hNm)
  unfold kOfMaster
  exact Nat.findGreatest_spec (P := fun j ↦ K j ≤ Real.log (N P N1 m)) (Nat.zero_le _) h0

end AffineCore.Interface
