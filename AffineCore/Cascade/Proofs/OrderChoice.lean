/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Skeleton.Construction.OrderChoice

/-!
# Lemma 5.9: choosing the number of derivatives

For `N1 > 1` and a master threshold sequence `K` with `K 0 ≤ log N1`, the choice `kOfMaster` of the
number of controlled derivatives at stage `m` is the largest `j ≤ Q_m / 120` with `K j ≤ log N_m`.
It is admissible, nondecreasing in `m`, and tends to infinity (`OrderChoiceStatement.proof`).
-/

public section

namespace AffineCore.Cascade

open AffineCore.Construction.Cascade

/-- Lemma 5.9. For `1 < N1` and `K 0 ≤ log N1`, `kOfMaster P N1 K m` satisfies `K k_m ≤ log N_m` and
`k_m ≤ Q_m / 120`, is the largest such index, is `KAdmissible`, is monotone in `m ≥ 1`, and tends to
infinity. -/
theorem OrderChoiceStatement.proof : OrderChoiceStatement := by
  intro P N1 K h1 h0
  obtain ⟨hA, hmono, hT⟩ := OrderChoice.kOfMaster_greatest_mono_tendsto P N1 K h1 h0
  exact ⟨hA, OrderChoice.kOfMaster_admissible P N1 K, hmono, hT⟩

end AffineCore.Cascade
