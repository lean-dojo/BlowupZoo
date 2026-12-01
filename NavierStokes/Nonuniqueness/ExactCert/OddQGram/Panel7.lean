/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P7G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P7G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P7G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P7G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `7`

## Motivation

What do the `32` nodes of panel `7` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP7` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP7`, `oddQPanelP7` (one example): the literal is `oddQPanelSum 7` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P7G0.lean` and `P7G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `7` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP7 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 7 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP7N0, oddQFlagP7N1, oddQFlagP7N2, oddQFlagP7N3,
    oddQFlagP7N4, oddQFlagP7N5, oddQFlagP7N6, oddQFlagP7N7,
    oddQFlagP7N8, oddQFlagP7N9, oddQFlagP7N10, oddQFlagP7N11,
    oddQFlagP7N12, oddQFlagP7N13, oddQFlagP7N14, oddQFlagP7N15,
    oddQFlagP7N16, oddQFlagP7N17, oddQFlagP7N18, oddQFlagP7N19,
    oddQFlagP7N20, oddQFlagP7N21, oddQFlagP7N22, oddQFlagP7N23,
    oddQFlagP7N24, oddQFlagP7N25, oddQFlagP7N26, oddQFlagP7N27,
    oddQFlagP7N28, oddQFlagP7N29, oddQFlagP7N30, oddQFlagP7N31]

/-- The pair rows of the `32` nodes of panel `7` with the node weights, plus the bias. -/
def oddQPanelLitP7 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 7 0 : ℤ) * pairsWide 650 oddQLitP7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 650 oddQLitP7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 650 oddQLitP7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 650 oddQLitP7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide 650 oddQLitP7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 650 oddQLitP7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 650 oddQLitP7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 650 oddQLitP7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide 650 oddQLitP7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide 650 oddQLitP7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide 650 oddQLitP7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide 650 oddQLitP7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide 650 oddQLitP7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide 650 oddQLitP7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide 650 oddQLitP7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide 650 oddQLitP7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide 650 oddQLitP7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 650 oddQLitP7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 650 oddQLitP7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 650 oddQLitP7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide 650 oddQLitP7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 650 oddQLitP7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 650 oddQLitP7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 650 oddQLitP7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide 650 oddQLitP7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 650 oddQLitP7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 650 oddQLitP7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 650 oddQLitP7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide 650 oddQLitP7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 650 oddQLitP7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 650 oddQLitP7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 650 oddQLitP7N31 +
      zBias 256 650))

/-- The literal of panel `7` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP7 : (oddQPanelLitP7 : ℤ) = oddQPanelSum 7 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP7N0, oddQP7N1, oddQP7N2, oddQP7N3, oddQP7N4,
    oddQP7N5, oddQP7N6, oddQP7N7, oddQP7N8, oddQP7N9,
    oddQP7N10, oddQP7N11, oddQP7N12, oddQP7N13, oddQP7N14,
    oddQP7N15, oddQP7N16, oddQP7N17, oddQP7N18, oddQP7N19,
    oddQP7N20, oddQP7N21, oddQP7N22, oddQP7N23, oddQP7N24,
    oddQP7N25, oddQP7N26, oddQP7N27, oddQP7N28, oddQP7N29,
    oddQP7N30, oddQP7N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
