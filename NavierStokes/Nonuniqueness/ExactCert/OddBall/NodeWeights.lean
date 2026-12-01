/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.FamilyShift
public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.Tactic

/-!
# The weights of the tables at the nodes of the rule with 64 panels are small

## Motivation

The table rows of a residual column at a node of the ball family of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) are the rows of its tables times the integer weight of the
node, shifted by the scale of its panel. The statement that gives these rows their meaning
(`columnTable_sound`) asks that this integer is at most `2^92`. Is it, at all `2048` nodes?

## The idea

The weight is `2^88 cos² β / (484 sin β)`, about `2^88 · 22 / (484 r)`, which is large only near
the origin: at the first node, `r = 6.8·10⁻⁴`, it is about `2^94`, and the scale `8` of the
first panel brings it to `2^86`. So the bound is a property of the 2048 integers, and the
kernel evaluates it: one integer square root a node.

## Main results

* `panelWeightsOk p` (definition): the test for the `32` nodes of the panel `p`.
* `panelWeightsOk_all` (one example, the rule with `64` panels): the test passes for every
  `p < 64`.
* `shiftRight_tableWeight_le` (one example): for `p < 64` and `i < 32` the weight
  `tableWeight u v` of the node, shifted by `familyShift p`, is at most `2^92`.

## Relations

`tableWeight` (`Exact/OddBall/TableRowPrograms.lean`), `familyShift` (`FamilyShift.lean`), the
nodes `gramNodeU`, `gramNodeV` (`Ball/QGram/RadialNodes.lean`). The bound is the hypothesis
`hΩ92` of `columnTable_sound` (`Exact/OddBall/ColumnTableSound.lean`) at the weights of the
family.

## What stays open

Nothing here.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (gramNodeU gramNodeV)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- The test that the weight of the tables at each of the `32` nodes of the panel `p` of the
rule with `64` panels, shifted by the scale of the panel, is at most `2^92`. -/
def panelWeightsOk (p : ℕ) : Bool :=
  natAll 32 fun i ↦ Nat.ble
    (Nat.shiftRight (tableWeight (gramNodeU p i) (gramNodeV 64 i)) (familyShift p)) (Nat.pow 2 92)

/-- The weights of the tables pass the test `panelWeightsOk` in every panel of the rule with
`64` panels. -/
theorem panelWeightsOk_all : natAll 64 panelWeightsOk = true := by
  cega [fast]

/-- **The weight of the tables at every node of the rule with `64` panels, shifted by the scale
of its panel, is at most `2^92`.** -/
theorem shiftRight_tableWeight_le {p i : ℕ} (hp : p < 64) (hi : i < 32) :
    Nat.shiftRight (tableWeight (gramNodeU p i) (gramNodeV 64 i)) (familyShift p) ≤ 2 ^ 92 :=
  Nat.le_of_ble_eq_true (natAll_spec (natAll_spec panelWeightsOk_all hp) hi)

end NavierStokes.Nonuniqueness.Exact.OddBall
