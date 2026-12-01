/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Assembly
public import AffineCore.Skeleton.Leaves.R05Standing

/-!
# The step of the induction of Lemma S

We prove `InductionStep`: if the stages before `m` have no default, (H) holds up to stage `m` and
the facts of Lemma S hold up to `t_in(m)`, then stage `m` has no default, (H) holds at stage `m + 1`
and the facts hold up to `t_b(m)`. The proof runs the stage schema on the box record and carries the
results with the close and export heads.
-/

public section

namespace AffineCore.StageAnalysis

open Leaves Skeleton.Step

/-- The step of the induction of Lemma S holds. Derived from `GenHeadsRec`, `StandingRec`,
`ExportHeadsRec`, `CloseHeadsRec` and `CloseStatementsRec`. -/
theorem InductionStep.proof (hG : GenHeadsRec) (hSt : StandingRec) (hE : ExportHeadsRec)
    (hCl : CloseHeadsRec) (hCS : CloseStatementsRec) : InductionStep := by
  obtain ⟨ch, hst⟩ := hSt
  exact inductionStep_of_obligations (R := recordOf) (ch := ch)
    { heads := hG
      standing := hst
      closes := fun W L P ε εs N1 k m _ ↦
        closes_of recordOf
          { statements := hCS
            exports := hE
            factsA := fun d hd hS hF hC ↦ closeFactsA_of_heads recordOf hCl hS d hd hF hC
            factsB := fun d hd hS hF hC hT hSch hidx ↦
                closeFactsB_of_heads recordOf hCl hS d hd hF hC hT hSch hidx }
          ch W L P ε εs N1 k (m - 1) }

end AffineCore.StageAnalysis
