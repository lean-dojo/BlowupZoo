/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper

/-!
# Lower recovery of the carried steer boxes

We prove `SteerOlderLayersLowerStatement`, the stage-schema leaf for the lower edges of all steer
boxes from index 13 on, the carried boxes of the older layers. The bands come from the recovery of
the older layers in Lemma 4.13(d), `OlderLayersDriftAlongStatement`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Leaves

open Leaves.SteerOlderLayersUpperStatement AffineCore.StageAnalysis in
/-- For every steer box index `n ≥ 13`, every generic stage and every kick `λ ∈ [0, λ_max]`, a
steer-phase solution in the assumed bands keeps the carried observable `n` above its recovered lower
edge. Derived from `OlderLayersDriftAlongStatement`. -/
theorem SteerOlderLayersLowerStatement.proof (hrec : OlderLayersDriftAlongStatement) :
    SteerOlderLayersLowerStatement := by
  intro n hn0 d hst hn hG hsolG hAmp hEq hsolPre hB l hl c hc x hx hx0 hIn t ht
  exact (carriedS_bounds_of_steerAssumed hrec n hn0 d hst hn hG hsolG hAmp hEq hsolPre hB l hl c
      hc x hx hx0 hIn t ht).1

end Leaves
end AffineCore
