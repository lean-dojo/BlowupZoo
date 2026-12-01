/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P9G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P9G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P9G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P9G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `9`

## Motivation

What do the `32` nodes of panel `9` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP9` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP9`, `oddQPanelP9` (one example): the literal is `oddQPanelSum 9` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P9G0.lean` and `P9G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `9` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP9 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 9 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP9N0, oddQFlagP9N1, oddQFlagP9N2, oddQFlagP9N3,
    oddQFlagP9N4, oddQFlagP9N5, oddQFlagP9N6, oddQFlagP9N7,
    oddQFlagP9N8, oddQFlagP9N9, oddQFlagP9N10, oddQFlagP9N11,
    oddQFlagP9N12, oddQFlagP9N13, oddQFlagP9N14, oddQFlagP9N15,
    oddQFlagP9N16, oddQFlagP9N17, oddQFlagP9N18, oddQFlagP9N19,
    oddQFlagP9N20, oddQFlagP9N21, oddQFlagP9N22, oddQFlagP9N23,
    oddQFlagP9N24, oddQFlagP9N25, oddQFlagP9N26, oddQFlagP9N27,
    oddQFlagP9N28, oddQFlagP9N29, oddQFlagP9N30, oddQFlagP9N31]

/-- The pair rows of the `32` nodes of panel `9` with the node weights, plus the bias. -/
def oddQPanelLitP9 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 9 0 : ℤ) * pairsWide 650 oddQLitP9N0 +
      (gramNodeWeight 9 1 : ℤ) * pairsWide 650 oddQLitP9N1 +
      (gramNodeWeight 9 2 : ℤ) * pairsWide 650 oddQLitP9N2 +
      (gramNodeWeight 9 3 : ℤ) * pairsWide 650 oddQLitP9N3 +
      (gramNodeWeight 9 4 : ℤ) * pairsWide 650 oddQLitP9N4 +
      (gramNodeWeight 9 5 : ℤ) * pairsWide 650 oddQLitP9N5 +
      (gramNodeWeight 9 6 : ℤ) * pairsWide 650 oddQLitP9N6 +
      (gramNodeWeight 9 7 : ℤ) * pairsWide 650 oddQLitP9N7 +
      (gramNodeWeight 9 8 : ℤ) * pairsWide 650 oddQLitP9N8 +
      (gramNodeWeight 9 9 : ℤ) * pairsWide 650 oddQLitP9N9 +
      (gramNodeWeight 9 10 : ℤ) * pairsWide 650 oddQLitP9N10 +
      (gramNodeWeight 9 11 : ℤ) * pairsWide 650 oddQLitP9N11 +
      (gramNodeWeight 9 12 : ℤ) * pairsWide 650 oddQLitP9N12 +
      (gramNodeWeight 9 13 : ℤ) * pairsWide 650 oddQLitP9N13 +
      (gramNodeWeight 9 14 : ℤ) * pairsWide 650 oddQLitP9N14 +
      (gramNodeWeight 9 15 : ℤ) * pairsWide 650 oddQLitP9N15 +
      (gramNodeWeight 9 16 : ℤ) * pairsWide 650 oddQLitP9N16 +
      (gramNodeWeight 9 17 : ℤ) * pairsWide 650 oddQLitP9N17 +
      (gramNodeWeight 9 18 : ℤ) * pairsWide 650 oddQLitP9N18 +
      (gramNodeWeight 9 19 : ℤ) * pairsWide 650 oddQLitP9N19 +
      (gramNodeWeight 9 20 : ℤ) * pairsWide 650 oddQLitP9N20 +
      (gramNodeWeight 9 21 : ℤ) * pairsWide 650 oddQLitP9N21 +
      (gramNodeWeight 9 22 : ℤ) * pairsWide 650 oddQLitP9N22 +
      (gramNodeWeight 9 23 : ℤ) * pairsWide 650 oddQLitP9N23 +
      (gramNodeWeight 9 24 : ℤ) * pairsWide 650 oddQLitP9N24 +
      (gramNodeWeight 9 25 : ℤ) * pairsWide 650 oddQLitP9N25 +
      (gramNodeWeight 9 26 : ℤ) * pairsWide 650 oddQLitP9N26 +
      (gramNodeWeight 9 27 : ℤ) * pairsWide 650 oddQLitP9N27 +
      (gramNodeWeight 9 28 : ℤ) * pairsWide 650 oddQLitP9N28 +
      (gramNodeWeight 9 29 : ℤ) * pairsWide 650 oddQLitP9N29 +
      (gramNodeWeight 9 30 : ℤ) * pairsWide 650 oddQLitP9N30 +
      (gramNodeWeight 9 31 : ℤ) * pairsWide 650 oddQLitP9N31 +
      zBias 256 650))

/-- The literal of panel `9` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP9 : (oddQPanelLitP9 : ℤ) = oddQPanelSum 9 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP9N0, oddQP9N1, oddQP9N2, oddQP9N3, oddQP9N4,
    oddQP9N5, oddQP9N6, oddQP9N7, oddQP9N8, oddQP9N9,
    oddQP9N10, oddQP9N11, oddQP9N12, oddQP9N13, oddQP9N14,
    oddQP9N15, oddQP9N16, oddQP9N17, oddQP9N18, oddQP9N19,
    oddQP9N20, oddQP9N21, oddQP9N22, oddQP9N23, oddQP9N24,
    oddQP9N25, oddQP9N26, oddQP9N27, oddQP9N28, oddQP9N29,
    oddQP9N30, oddQP9N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
