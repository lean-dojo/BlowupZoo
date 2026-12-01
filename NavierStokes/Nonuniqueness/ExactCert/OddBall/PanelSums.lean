/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeFacts
public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRulePrograms

/-!
# The sums of the pair rows of a panel of the ball family

## Motivation

The rule over the ball behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the pair values of the node kernel over the `2048` nodes of `64` panels with
integer weights. The outputs of the nodes are stored literals of the node modules. Which
number does the kernel compute for one panel and one block of fields, and which sum of the
rule is it?

## The idea

For a panel `p` and a block `g`, the pair rows of the block at the `32` nodes of the panel,
widened to slots of `256` bits, are multiplied by the integer weights of the nodes times the
scale `4 ^ s` of the panel (the kernel of a panel with the scale `s` ran on fields divided by
`2 ^ s`) and added, by a loop that the kernel evaluates. With the bias of `930` slots the sum
is a natural number, which a panel module stores as a literal and checks. When the stored
outputs are the outputs of the nodes, as the six checks of every node give, this sum is the
sum `BallRule.panelPairSum` of the rule for the outputs `ballBlockOut g`.

## Main results

* `panelScale p`: the scale `4 ^ familyShift p` of the pair values in the panel `p`.
* `panelSumInt p g out`, `panelSumNat p g out`: the weighted sum of the pair rows of the block
  `g` at the nodes of the panel `p` for stored outputs `out i`, plus the bias, as an integer
  and as a natural number (definitions that the kernel evaluates; one example, the rule with
  `64` panels and blocks of 30 fields).
* `panelSumInt_eq` (scope: all panels, blocks and stored outputs that are the outputs of the
  nodes): `panelSumInt p g out` is `panelPairSum panelScale 64 930 (ballBlockOut g) p` plus
  the bias `zBias 256 930`.

## Relations

`BallRule.panelPairSum`, `scaledNodeWeight` (`Exact/BallRule/PanelRulePrograms.lean`); level
8's `pairsWide` (`Ball/QGram/GramNodes.lean`); SymLean's `zSum`, `zSum_eq`, `zBias`;
`ballOut`, `ballBlockOut` (`NodeFacts.lean`). The panel modules `Panel<p>.lean` store the
literals; the totals of the rule are the sums of the panel sums
(`BallRule.totalSlot_eq_panelSlotSum_of_panels`).

## What stays open

Nothing here: no literal is checked in this module.
-/

@[expose] public section

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball (pairsWide)
open NavierStokes.Nonuniqueness.Exact.BallRule

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- **The scale of the pair values in the panel `p`**: `4 ^ familyShift p`. The kernel of the
panel ran on fields divided by `2 ^ familyShift p`, so its pair values are those of the fields
over this number. -/
def panelScale (p : ℕ) : ℕ := Nat.pow 4 (familyShift p)

/-- **The weighted sum of the pair rows of the block `g` at the `32` nodes of the panel `p`,
plus the bias**, for stored outputs `out i` of the nodes: the slot `g` of `out i`, its `930`
pair slots widened to `256` bits, times the integer weight of the node times the scale of the
panel, added over the nodes, plus `zBias 256 930`. -/
def panelSumInt (p g : ℕ) (out : ℕ → ℕ) : ℤ :=
  Int.add (zSum 32 fun i ↦ Int.mul (Int.ofNat (scaledNodeWeight panelScale 64 p i))
    (pairsWide 930 (slot (128 * 931) g (out i)))) (zBias 256 930)

/-- The number `panelSumInt p g out` as a natural number: the literal of a panel module. -/
def panelSumNat (p g : ℕ) (out : ℕ → ℕ) : ℕ := Int.toNat (panelSumInt p g out)

/-- **The sum that the kernel computes for a panel is the sum of the rule.** For every panel
`p`, block `g` and stored outputs `out` with `ballOut p i = out i` at the `32` nodes of the
panel: `panelSumInt p g out` is the sum `panelPairSum panelScale 64 930 (ballBlockOut g) p` of
the wide pair rows of the outputs of the block with the scaled integer weights, plus the bias
`zBias 256 930`. -/
theorem panelSumInt_eq (p g : ℕ) {out : ℕ → ℕ} (h : ∀ i < 32, ballOut p i = out i) :
    panelSumInt p g out = panelPairSum panelScale 64 930 (ballBlockOut g) p + zBias 256 930 := by
  have hsum : zSum 32 (fun i ↦ Int.mul (Int.ofNat (scaledNodeWeight panelScale 64 p i))
        (pairsWide 930 (slot (128 * 931) g (out i)))) =
      ∑ i ∈ range 32, (scaledNodeWeight panelScale 64 p i : ℤ) *
        pairsWide 930 (ballBlockOut g p i) := by
    rw [zSum_eq]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [ballBlockOut, h i (mem_range.mp hi)]
    rfl
  unfold panelSumInt panelPairSum
  rw [hsum]
  rfl

end NavierStokes.Nonuniqueness.Exact.OddBall
