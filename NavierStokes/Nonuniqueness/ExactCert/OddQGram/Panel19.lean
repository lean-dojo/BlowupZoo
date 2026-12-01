/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P19G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P19G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P19G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P19G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `19`

## Motivation

What do the `32` nodes of panel `19` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP19` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP19`, `oddQPanelP19` (one example): the literal is `oddQPanelSum 19` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P19G0.lean` and `P19G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `19` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP19 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 19 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP19N0, oddQFlagP19N1, oddQFlagP19N2, oddQFlagP19N3,
    oddQFlagP19N4, oddQFlagP19N5, oddQFlagP19N6, oddQFlagP19N7,
    oddQFlagP19N8, oddQFlagP19N9, oddQFlagP19N10, oddQFlagP19N11,
    oddQFlagP19N12, oddQFlagP19N13, oddQFlagP19N14, oddQFlagP19N15,
    oddQFlagP19N16, oddQFlagP19N17, oddQFlagP19N18, oddQFlagP19N19,
    oddQFlagP19N20, oddQFlagP19N21, oddQFlagP19N22, oddQFlagP19N23,
    oddQFlagP19N24, oddQFlagP19N25, oddQFlagP19N26, oddQFlagP19N27,
    oddQFlagP19N28, oddQFlagP19N29, oddQFlagP19N30, oddQFlagP19N31]

/-- The pair rows of the `32` nodes of panel `19` with the node weights, plus the bias. -/
def oddQPanelLitP19 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 19 0 : ℤ) * pairsWide 650 oddQLitP19N0 +
      (gramNodeWeight 19 1 : ℤ) * pairsWide 650 oddQLitP19N1 +
      (gramNodeWeight 19 2 : ℤ) * pairsWide 650 oddQLitP19N2 +
      (gramNodeWeight 19 3 : ℤ) * pairsWide 650 oddQLitP19N3 +
      (gramNodeWeight 19 4 : ℤ) * pairsWide 650 oddQLitP19N4 +
      (gramNodeWeight 19 5 : ℤ) * pairsWide 650 oddQLitP19N5 +
      (gramNodeWeight 19 6 : ℤ) * pairsWide 650 oddQLitP19N6 +
      (gramNodeWeight 19 7 : ℤ) * pairsWide 650 oddQLitP19N7 +
      (gramNodeWeight 19 8 : ℤ) * pairsWide 650 oddQLitP19N8 +
      (gramNodeWeight 19 9 : ℤ) * pairsWide 650 oddQLitP19N9 +
      (gramNodeWeight 19 10 : ℤ) * pairsWide 650 oddQLitP19N10 +
      (gramNodeWeight 19 11 : ℤ) * pairsWide 650 oddQLitP19N11 +
      (gramNodeWeight 19 12 : ℤ) * pairsWide 650 oddQLitP19N12 +
      (gramNodeWeight 19 13 : ℤ) * pairsWide 650 oddQLitP19N13 +
      (gramNodeWeight 19 14 : ℤ) * pairsWide 650 oddQLitP19N14 +
      (gramNodeWeight 19 15 : ℤ) * pairsWide 650 oddQLitP19N15 +
      (gramNodeWeight 19 16 : ℤ) * pairsWide 650 oddQLitP19N16 +
      (gramNodeWeight 19 17 : ℤ) * pairsWide 650 oddQLitP19N17 +
      (gramNodeWeight 19 18 : ℤ) * pairsWide 650 oddQLitP19N18 +
      (gramNodeWeight 19 19 : ℤ) * pairsWide 650 oddQLitP19N19 +
      (gramNodeWeight 19 20 : ℤ) * pairsWide 650 oddQLitP19N20 +
      (gramNodeWeight 19 21 : ℤ) * pairsWide 650 oddQLitP19N21 +
      (gramNodeWeight 19 22 : ℤ) * pairsWide 650 oddQLitP19N22 +
      (gramNodeWeight 19 23 : ℤ) * pairsWide 650 oddQLitP19N23 +
      (gramNodeWeight 19 24 : ℤ) * pairsWide 650 oddQLitP19N24 +
      (gramNodeWeight 19 25 : ℤ) * pairsWide 650 oddQLitP19N25 +
      (gramNodeWeight 19 26 : ℤ) * pairsWide 650 oddQLitP19N26 +
      (gramNodeWeight 19 27 : ℤ) * pairsWide 650 oddQLitP19N27 +
      (gramNodeWeight 19 28 : ℤ) * pairsWide 650 oddQLitP19N28 +
      (gramNodeWeight 19 29 : ℤ) * pairsWide 650 oddQLitP19N29 +
      (gramNodeWeight 19 30 : ℤ) * pairsWide 650 oddQLitP19N30 +
      (gramNodeWeight 19 31 : ℤ) * pairsWide 650 oddQLitP19N31 +
      zBias 256 650))

/-- The literal of panel `19` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP19 : (oddQPanelLitP19 : ℤ) = oddQPanelSum 19 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP19N0, oddQP19N1, oddQP19N2, oddQP19N3, oddQP19N4,
    oddQP19N5, oddQP19N6, oddQP19N7, oddQP19N8, oddQP19N9,
    oddQP19N10, oddQP19N11, oddQP19N12, oddQP19N13, oddQP19N14,
    oddQP19N15, oddQP19N16, oddQP19N17, oddQP19N18, oddQP19N19,
    oddQP19N20, oddQP19N21, oddQP19N22, oddQP19N23, oddQP19N24,
    oddQP19N25, oddQP19N26, oddQP19N27, oddQP19N28, oddQP19N29,
    oddQP19N30, oddQP19N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
