/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0Total
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1Total
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2Total
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3Total
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4Total

/-!
# The kernel of the cross pairs over the rule, all blocks

## Motivation

The cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` behind the bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46): have all nodes of the five blocks passed, and
where are the five totals?

## The idea

The five blocks are collected. The total of a block is selected by its number, so that a statement
about the totals can be for all blocks at once.

## Main results

* `oddCrossFlags`, `oddCrossAbs` (one example): the flag is `1` and the table test passes at all
  `6400` nodes of the five blocks.
* `oddCrossTotalLit`, `oddCrossTotalLit_block0` to `oddCrossTotalLit_block4`, `oddCrossTotal` (one
  example): the total of a block is its stored literal, and it is the sum of its `40` panel sums
  plus the bias.

## Relations

The blocks are `B0Total.lean` to `B4Total.lean`. Nothing about the cross matrix is proved in this
module. The statements that turn the slots of `oddCrossTotalLit` into entries of the matrix are in
`Exact/OddFields/BallCrossNode.lean` and `Exact/Forcing/CrossRule.lean`; `Bound.lean` of this
folder applies them to the five totals. The twin for the Gram matrix of the fields `Q ψ̄_a` is
`ExactCert/OddQGram/Total.lean`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- For all blocks, panels and nodes the output of `oddCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass at every node. -/
theorem oddCrossFlags :
    ∀ g < 5, ∀ p < 40, ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut g p i) = 1 := by
  intro g hg
  interval_cases g
  exacts [oddCrossFlagsB0, oddCrossFlagsB1, oddCrossFlagsB2, oddCrossFlagsB3, oddCrossFlagsB4]

/-- For all blocks, panels and nodes the sums of the coefficients of the table rows of the five
stored fields pass their test. -/
theorem oddCrossAbs : ∀ g < 5, ∀ p < 40, ∀ i < 32, oddCrossAbsOk g p i = true := by
  intro g hg
  interval_cases g
  exacts [oddCrossAbsB0, oddCrossAbsB1, oddCrossAbsB2, oddCrossAbsB3, oddCrossAbsB4]

/-- The total of the block `g`: the pair rows of all nodes with the node weights, plus the bias.
For `g ≥ 4` it is the total of the block `4`. -/
def oddCrossTotalLit (g : ℕ) : ℕ :=
  cond (Nat.beq g 0) oddCrossTotalLitB0 <|
  cond (Nat.beq g 1) oddCrossTotalLitB1 <|
  cond (Nat.beq g 2) oddCrossTotalLitB2 <|
  cond (Nat.beq g 3) oddCrossTotalLitB3 oddCrossTotalLitB4

/-- The total of the block `0` is its stored literal. -/
theorem oddCrossTotalLit_block0 : oddCrossTotalLit 0 = oddCrossTotalLitB0 := rfl

/-- The total of the block `1` is its stored literal. -/
theorem oddCrossTotalLit_block1 : oddCrossTotalLit 1 = oddCrossTotalLitB1 := rfl

/-- The total of the block `2` is its stored literal. -/
theorem oddCrossTotalLit_block2 : oddCrossTotalLit 2 = oddCrossTotalLitB2 := rfl

/-- The total of the block `3` is its stored literal. -/
theorem oddCrossTotalLit_block3 : oddCrossTotalLit 3 = oddCrossTotalLitB3 := rfl

/-- The total of the block `4` is its stored literal. -/
theorem oddCrossTotalLit_block4 : oddCrossTotalLit 4 = oddCrossTotalLitB4 := rfl

/-- The stored total of a block is the sum of its `40` weighted panel sums plus `zBias 256 930`. -/
theorem oddCrossTotal (g : ℕ) (hg : g < 5) :
    (oddCrossTotalLit g : ℤ) = ∑ p ∈ range 40, oddCrossPanelSum g p + zBias 256 930 := by
  interval_cases g
  · rw [oddCrossTotalLit_block0]
    exact oddCrossTotalB0
  · rw [oddCrossTotalLit_block1]
    exact oddCrossTotalB1
  · rw [oddCrossTotalLit_block2]
    exact oddCrossTotalB2
  · rw [oddCrossTotalLit_block3]
    exact oddCrossTotalB3
  · rw [oddCrossTotalLit_block4]
    exact oddCrossTotalB4

end NavierStokes.Nonuniqueness.Exact.November
