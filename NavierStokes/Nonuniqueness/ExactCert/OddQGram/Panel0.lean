/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P0G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P0G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P0G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P0G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `0`

## Motivation

What do the `32` nodes of panel `0` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP0` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP0`, `oddQPanelP0` (one example): the literal is `oddQPanelSum 0` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P0G0.lean` and `P0G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `0` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP0 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 0 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP0N0, oddQFlagP0N1, oddQFlagP0N2, oddQFlagP0N3,
    oddQFlagP0N4, oddQFlagP0N5, oddQFlagP0N6, oddQFlagP0N7,
    oddQFlagP0N8, oddQFlagP0N9, oddQFlagP0N10, oddQFlagP0N11,
    oddQFlagP0N12, oddQFlagP0N13, oddQFlagP0N14, oddQFlagP0N15,
    oddQFlagP0N16, oddQFlagP0N17, oddQFlagP0N18, oddQFlagP0N19,
    oddQFlagP0N20, oddQFlagP0N21, oddQFlagP0N22, oddQFlagP0N23,
    oddQFlagP0N24, oddQFlagP0N25, oddQFlagP0N26, oddQFlagP0N27,
    oddQFlagP0N28, oddQFlagP0N29, oddQFlagP0N30, oddQFlagP0N31]

/-- The pair rows of the `32` nodes of panel `0` with the node weights, plus the bias. -/
def oddQPanelLitP0 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 0 0 : ℤ) * pairsWide 650 oddQLitP0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 650 oddQLitP0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 650 oddQLitP0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 650 oddQLitP0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 650 oddQLitP0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 650 oddQLitP0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 650 oddQLitP0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 650 oddQLitP0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 650 oddQLitP0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 650 oddQLitP0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 650 oddQLitP0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 650 oddQLitP0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 650 oddQLitP0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 650 oddQLitP0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 650 oddQLitP0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 650 oddQLitP0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 650 oddQLitP0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 650 oddQLitP0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 650 oddQLitP0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 650 oddQLitP0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 650 oddQLitP0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 650 oddQLitP0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 650 oddQLitP0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 650 oddQLitP0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 650 oddQLitP0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 650 oddQLitP0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 650 oddQLitP0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 650 oddQLitP0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 650 oddQLitP0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 650 oddQLitP0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 650 oddQLitP0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 650 oddQLitP0N31 +
      zBias 256 650))

/-- The literal of panel `0` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP0 : (oddQPanelLitP0 : ℤ) = oddQPanelSum 0 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP0N0, oddQP0N1, oddQP0N2, oddQP0N3, oddQP0N4,
    oddQP0N5, oddQP0N6, oddQP0N7, oddQP0N8, oddQP0N9,
    oddQP0N10, oddQP0N11, oddQP0N12, oddQP0N13, oddQP0N14,
    oddQP0N15, oddQP0N16, oddQP0N17, oddQP0N18, oddQP0N19,
    oddQP0N20, oddQP0N21, oddQP0N22, oddQP0N23, oddQP0N24,
    oddQP0N25, oddQP0N26, oddQP0N27, oddQP0N28, oddQP0N29,
    oddQP0N30, oddQP0N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
