/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P6G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P6G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P6G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P6G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `6`

## Motivation

What do the `32` nodes of panel `6` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP6` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP6`, `oddQPanelP6` (one example): the literal is `oddQPanelSum 6` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P6G0.lean` and `P6G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `6` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP6 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP6N0, oddQFlagP6N1, oddQFlagP6N2, oddQFlagP6N3,
    oddQFlagP6N4, oddQFlagP6N5, oddQFlagP6N6, oddQFlagP6N7,
    oddQFlagP6N8, oddQFlagP6N9, oddQFlagP6N10, oddQFlagP6N11,
    oddQFlagP6N12, oddQFlagP6N13, oddQFlagP6N14, oddQFlagP6N15,
    oddQFlagP6N16, oddQFlagP6N17, oddQFlagP6N18, oddQFlagP6N19,
    oddQFlagP6N20, oddQFlagP6N21, oddQFlagP6N22, oddQFlagP6N23,
    oddQFlagP6N24, oddQFlagP6N25, oddQFlagP6N26, oddQFlagP6N27,
    oddQFlagP6N28, oddQFlagP6N29, oddQFlagP6N30, oddQFlagP6N31]

/-- The pair rows of the `32` nodes of panel `6` with the node weights, plus the bias. -/
def oddQPanelLitP6 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 6 0 : ℤ) * pairsWide 650 oddQLitP6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 650 oddQLitP6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 650 oddQLitP6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 650 oddQLitP6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide 650 oddQLitP6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 650 oddQLitP6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 650 oddQLitP6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 650 oddQLitP6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide 650 oddQLitP6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 650 oddQLitP6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 650 oddQLitP6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 650 oddQLitP6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide 650 oddQLitP6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 650 oddQLitP6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 650 oddQLitP6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 650 oddQLitP6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide 650 oddQLitP6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 650 oddQLitP6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 650 oddQLitP6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 650 oddQLitP6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide 650 oddQLitP6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 650 oddQLitP6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 650 oddQLitP6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 650 oddQLitP6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide 650 oddQLitP6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide 650 oddQLitP6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide 650 oddQLitP6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide 650 oddQLitP6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide 650 oddQLitP6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide 650 oddQLitP6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide 650 oddQLitP6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide 650 oddQLitP6N31 +
      zBias 256 650))

/-- The literal of panel `6` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP6 : (oddQPanelLitP6 : ℤ) = oddQPanelSum 6 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP6N0, oddQP6N1, oddQP6N2, oddQP6N3, oddQP6N4,
    oddQP6N5, oddQP6N6, oddQP6N7, oddQP6N8, oddQP6N9,
    oddQP6N10, oddQP6N11, oddQP6N12, oddQP6N13, oddQP6N14,
    oddQP6N15, oddQP6N16, oddQP6N17, oddQP6N18, oddQP6N19,
    oddQP6N20, oddQP6N21, oddQP6N22, oddQP6N23, oddQP6N24,
    oddQP6N25, oddQP6N26, oddQP6N27, oddQP6N28, oddQP6N29,
    oddQP6N30, oddQP6N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
