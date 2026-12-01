/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ScaledNodeCommand

/-!
# The scale of the ball family in each panel

## Motivation

The ball family of the raw residual columns of the odd family of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) runs its node kernel on fields divided by `2^s`, with one
scale `s` for the `32` nodes of a panel, because the rule over the nodes multiplies the pair
values of a panel by `4^s`. At which scale does each of the `64` panels run?

## The idea

Two things force a scale above `0`. In the first panel (`r < 1/2`) the table part of a column
grows like `1 / r`, and the rows fit the kernel only after a division by `2^8`: this is
`nodeShift` of `NodeCommand.lean`. In the panels `36` and `37` (`18 ≤ r < 19`) the part of a
table row of a column that the cut to the window `399` drops is above the cap `2^10` (in units
of `2^(-48)`) of the group check at the scale `0`: measured in the kernel at the first node of
the panel `37`, `1091` units for the column `0` (`889` for the column `1`), and `540` at the
scale `1`. A float survey of all `2048` nodes (not a proof) finds nodes over the cap in these
two panels only, `16` nodes with at most `1110` units, and at most `329` units in every other
panel but the first. These two panels run at the scale `1`. Everywhere else the scale is that
of `nodeShift`.

The node modules of the panels with a scale of their own state their checks with the literal
scale (`oball_node_at`, `ScaledNodeCommand.lean`); the other node modules state them with
`nodeShift p` (`oball_node`). The theory of the family speaks of `familyShift p` only, and a
panel module proves that the scale of its node modules is `familyShift p`, by evaluation.

## Main results

* `familyShift p` (definition; one example, the November data and the rule with `64` panels):
  the scale of the panel `p`.
* `familyShift_zero`, `familyShift_le`: the scale of the first panel is `8`, and every scale
  is at most `8`.

## Relations

`nodeShift` (`NodeCommand.lean`); `scaledGroupCheck`, `scaledOutputCheck`
(`ScaledNodeCommand.lean`). Used by `NodeFacts.lean` (the outputs of a node as a program of the
node), `NodeWeights.lean`, `PanelSums.lean` (`panelScale p = 4 ^ familyShift p`),
`NodeEnclosure.lean` (the node theorem) and by the table `SHIFT` of
`Computation/Exact/generate-odd-ball.py`, which must agree with it.

## What stays open

That every node passes its checks at these scales is what the node modules prove; a panel that
fails at its scale needs a line here and in the generator, and its eight node modules again.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- **The scale of the ball family in the panel `p` of the rule with `64` panels**: the fields
are divided by `2 ^ familyShift p`. It is `1` in the panels `36` and `37`, where a dropped
tail of a table row is above its cap at the scale `0`, and `nodeShift p` elsewhere (`8` in the
first panel, `0` in the others). -/
def familyShift (p : ℕ) : ℕ := cond (Nat.ble 36 p && Nat.ble p 37) 1 (nodeShift p)

/-- The scale of the first panel is `8`. -/
theorem familyShift_zero : familyShift 0 = 8 := rfl

/-- The scale of every panel is at most `8`. -/
theorem familyShift_le (p : ℕ) : familyShift p ≤ 8 := by
  unfold familyShift nodeShift
  cases (Nat.ble 36 p && Nat.ble p 37) <;> cases Nat.beq p 0 <;> decide

end NavierStokes.Nonuniqueness.Exact.OddBall
