/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes

/-!
# The programs of the radial rule on the ball for any number of panels and a scale of a panel

## Motivation

A certificate of an integral over the ball of radius `32` adds the pair rows of the outputs of a
node kernel over the nodes of a composite rule in the radius, with integer weights. Level 8 has
the weights of the rule with `40` panels (`gramNodeWeight`). A family may need another number
of panels, and it may run the kernel in some panels on fields divided by a power of two, so
that the pairings of such a panel count with a factor. Which integer weights and which sums
does the kernel then use?

## The idea

The weight of node `i` of panel `p` of the rule with `P` panels is `(32 / P / 2) wᵢ r²` with
the weight `wᵢ` of the 32-node rule and the radius `r = 32 u / v` of the node, where
`u = gramNodeU p i` and `v = gramNodeV P i` are natural numbers. The integer weight is this
number times `2 ^ 64`, rounded half up, one division of natural numbers. A panel whose kernel
ran on fields divided by `2 ^ s` has pairings that are `4 ^ s` times too small, so its weights
are multiplied by the natural number `c p = 4 ^ s`. The pair rows of the outputs are widened
from slots of `128` bits to slots of `256` bits before they are multiplied and added.

This module has the definitions that a certificate module evaluates, and nothing else, so that
a change in a proof about them does not make the kernel repeat a sum.

## Main results

Definitions only (scope: all numbers of panels `P`, all scales `c : ℕ → ℕ` of the panels, all
families of outputs).

* `panelNodeWeight P p i`: the integer weight of node `i` of panel `p`.
* `scaledNodeWeight c P p i`: the integer weight times the scale `c p` of the panel.
* `panelPairSum c P n out p`: the sum over the `32` nodes of panel `p` of the first `n` slots of
  the outputs `out p i`, widened to `256` bits, with the scaled weights.
* `panelPairTotal c P n out`: the sum of the `P` panel sums.

## Relations

`radialRuleWeights`, `gramNodeU`, `gramNodeV`, `pairsWide` are level 8's
(`NavierStokes/Nonuniqueness/Ball/RadialRule.lean`, `Ball/QGram/RadialNodes.lean`,
`Ball/QGram/GramNodes.lean`). Level 8's `gramNodeWeight p i` is `panelNodeWeight 40 p i`, and
`November.sectorQPanelSum n out p` (`Exact/Forcing/SectorQPrograms.lean`) is the sum
`panelPairSum (fun _ ↦ 1) 40 n out p` once that equation of the weights is used. The equation,
the scale `1` and the meaning of the sums are in `Exact/BallRule/PanelRule.lean`
(`panelNodeWeight_forty`, `scaledNodeWeight_one`, `totalSlot_eq_panelSlotSum`). The equation
of the two panel sums is not stated there: the module of `sectorQPanelSum` imports the entry
matrices of the November data, which a module about the rule alone does not import.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

open Finset
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.BallRule

/-- **The integer weight of node `i` of panel `p` of the rule with `P` panels**:
`2 ^ 64 · (32 / P / 2) · wᵢ · r²` with `r = 32 u / v`, `u = gramNodeU p i`, `v = gramNodeV P i`,
rounded half up. With `wᵢ = A / B` it is the quotient `(2 ^ 79 A u² + P B v²) / (2 P B v²)` of
natural numbers. Level 8's `gramNodeWeight p i` is the case `P = 40`. -/
def panelNodeWeight (P p i : ℕ) : ℕ :=
  let w := radialRuleWeights.getD i 0
  let u := gramNodeU p i
  let v := gramNodeV P i
  let b := Nat.mul (Nat.mul P w.den) (Nat.mul v v)
  Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.pow 2 79) w.num.toNat) (Nat.mul u u)) b) (Nat.mul 2 b)

/-- **The integer weight of a node times the scale of its panel**: `c p` times
`panelNodeWeight P p i`. A panel whose kernel ran on fields divided by `2 ^ s` has the scale
`c p = 4 ^ s`, and a panel without division has the scale `1`. -/
def scaledNodeWeight (c : ℕ → ℕ) (P p i : ℕ) : ℕ :=
  Nat.mul (c p) (panelNodeWeight P p i)

/-- The first `n` slots of the outputs `out p i` of the `32` nodes of panel `p`, widened to
`256` bits, with the scaled node weights of the rule with `P` panels: slot `k` holds
`∑ᵢ scaledNodeWeight c P p i · (slot k of out p i)`. -/
def panelPairSum (c : ℕ → ℕ) (P n : ℕ) (out : ℕ → ℕ → ℕ) (p : ℕ) : ℤ :=
  ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℤ) * pairsWide n (out p i)

/-- The sum of the panel sums `panelPairSum c P n out p` over the `P` panels of the rule: the
pair rows of all `32 P` nodes with their scaled weights. -/
def panelPairTotal (c : ℕ → ℕ) (P n : ℕ) (out : ℕ → ℕ → ℕ) : ℤ :=
  ∑ p ∈ range P, panelPairSum c P n out p

end NavierStokes.Nonuniqueness.Exact.BallRule
