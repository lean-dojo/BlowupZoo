/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRule

/-!
# The weights of the rule on the ball with a scale of every panel, over all panels

## Motivation

A node family for the rule on the ball with `P` panels runs its kernel in the panel `p` on
fields divided by a power of two, so the pair values of the panel count with a natural factor
`c p`. The sums over the nodes that the rule asks for, of the rounding terms and of the squares
of the row errors, then carry the factor `c p` with the weight `ω` of the rule. How large is
`∑ ω c p` over all nodes, if the kernel has checked the sum of the scaled integer weights?

## The idea

The statement for a finite set of panels is `sum_panelRuleWeight_mul_scale_le_of_forall_mem`:
the integer weight of a node, over `2 ^ 64`, is within `2⁻⁶⁵` of the weight of the rule, so the
weights of the rule times scales `c p ≤ C` are at most the sum of the scaled integer weights
over `2 ^ 64` plus `32 C / 2 ^ 65` for each panel of the set. The set of all panels has `P`
elements.

## Main results

* `sum_panelRuleWeight_mul_scale_le` (scope: all numbers of panels `P`, all scales `c` with
  `c p ≤ C` for `p < P`, all `N`): if the scaled integer weights add up to at most `N`, then
  `∑ₚ ∑ᵢ ω c p ≤ N / 2 ^ 64 + 32 P C / 2 ^ 65`.

## Relations

It is the case `s = range P` of `sum_panelRuleWeight_mul_scale_le_of_forall_mem`
(`Exact/BallRule/PanelRule.lean`), which also has the sums without scales
`sum_panelRuleWeight_le` and `sum_range_panelRuleWeight_le` as cases. The hypothesis is the
conclusion of `sum_scaledNodeWeight_le_of_scaledWeightSumOk`
(`Exact/BallRule/PanelSumPrograms.lean`), a kernel check of a family. The users are the ball
family of the residual of the solve (`ExactCert/AuxSolve/BallNodeErrors.lean`) and the ball
family of the odd residual columns (`ExactCert/OddBall/FamilyRule.lean`).

## What stays open

A scale that depends on the node is not stated.
-/

@[expose] public noncomputable section

open Finset

namespace NavierStokes.Nonuniqueness.Exact.BallRule

/-- **The weights of the rule times the scales of the panels, from the scaled integer
weights.** For all `P`, all scales `c` with `c p ≤ C` for `p < P` and all `N`: if the scaled
integer weights `scaledNodeWeight c P p i` of the `32 P` nodes add up to at most `N`, then the
weights of the rule times the scales add up to at most `N / 2 ^ 64 + 32 P C / 2 ^ 65`. It is
`sum_panelRuleWeight_mul_scale_le_of_forall_mem` for the set of all `P` panels. -/
theorem sum_panelRuleWeight_mul_scale_le {P C N : ℕ} {c : ℕ → ℕ} (hc : ∀ p < P, c p ≤ C)
    (hN : ∑ p ∈ range P, ∑ i ∈ range 32, scaledNodeWeight c P p i ≤ N) :
    ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * (c p : ℝ) ≤
      N / 2 ^ 64 + 32 * P * C / 2 ^ 65 := by
  have h := sum_panelRuleWeight_mul_scale_le_of_forall_mem (range P)
    (fun p hp ↦ mem_range.mp hp) (fun p hp ↦ hc p (mem_range.mp hp)) hN
  rw [card_range] at h
  exact h

end NavierStokes.Nonuniqueness.Exact.BallRule
