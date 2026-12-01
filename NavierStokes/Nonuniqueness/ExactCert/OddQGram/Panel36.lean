/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P36G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P36G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P36G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P36G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `36`

## Motivation

What do the `32` nodes of panel `36` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP36` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP36`, `oddQPanelP36` (one example): the literal is `oddQPanelSum 36` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P36G0.lean` and `P36G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `36` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP36 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP36N0, oddQFlagP36N1, oddQFlagP36N2, oddQFlagP36N3,
    oddQFlagP36N4, oddQFlagP36N5, oddQFlagP36N6, oddQFlagP36N7,
    oddQFlagP36N8, oddQFlagP36N9, oddQFlagP36N10, oddQFlagP36N11,
    oddQFlagP36N12, oddQFlagP36N13, oddQFlagP36N14, oddQFlagP36N15,
    oddQFlagP36N16, oddQFlagP36N17, oddQFlagP36N18, oddQFlagP36N19,
    oddQFlagP36N20, oddQFlagP36N21, oddQFlagP36N22, oddQFlagP36N23,
    oddQFlagP36N24, oddQFlagP36N25, oddQFlagP36N26, oddQFlagP36N27,
    oddQFlagP36N28, oddQFlagP36N29, oddQFlagP36N30, oddQFlagP36N31]

/-- The pair rows of the `32` nodes of panel `36` with the node weights, plus the bias. -/
def oddQPanelLitP36 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 36 0 : ℤ) * pairsWide 650 oddQLitP36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 650 oddQLitP36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 650 oddQLitP36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 650 oddQLitP36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide 650 oddQLitP36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 650 oddQLitP36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 650 oddQLitP36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 650 oddQLitP36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide 650 oddQLitP36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 650 oddQLitP36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 650 oddQLitP36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 650 oddQLitP36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide 650 oddQLitP36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 650 oddQLitP36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 650 oddQLitP36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 650 oddQLitP36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide 650 oddQLitP36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 650 oddQLitP36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 650 oddQLitP36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 650 oddQLitP36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide 650 oddQLitP36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 650 oddQLitP36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 650 oddQLitP36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 650 oddQLitP36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide 650 oddQLitP36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 650 oddQLitP36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 650 oddQLitP36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 650 oddQLitP36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide 650 oddQLitP36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 650 oddQLitP36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 650 oddQLitP36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 650 oddQLitP36N31 +
      zBias 256 650))

/-- The literal of panel `36` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP36 : (oddQPanelLitP36 : ℤ) = oddQPanelSum 36 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP36N0, oddQP36N1, oddQP36N2, oddQP36N3, oddQP36N4,
    oddQP36N5, oddQP36N6, oddQP36N7, oddQP36N8, oddQP36N9,
    oddQP36N10, oddQP36N11, oddQP36N12, oddQP36N13, oddQP36N14,
    oddQP36N15, oddQP36N16, oddQP36N17, oddQP36N18, oddQP36N19,
    oddQP36N20, oddQP36N21, oddQP36N22, oddQP36N23, oddQP36N24,
    oddQP36N25, oddQP36N26, oddQP36N27, oddQP36N28, oddQP36N29,
    oddQP36N30, oddQP36N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
