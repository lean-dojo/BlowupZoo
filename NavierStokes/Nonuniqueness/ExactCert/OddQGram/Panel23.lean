/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P23G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P23G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P23G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P23G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `23`

## Motivation

What do the `32` nodes of panel `23` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP23` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP23`, `oddQPanelP23` (one example): the literal is `oddQPanelSum 23` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P23G0.lean` and `P23G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `23` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP23 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 23 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP23N0, oddQFlagP23N1, oddQFlagP23N2, oddQFlagP23N3,
    oddQFlagP23N4, oddQFlagP23N5, oddQFlagP23N6, oddQFlagP23N7,
    oddQFlagP23N8, oddQFlagP23N9, oddQFlagP23N10, oddQFlagP23N11,
    oddQFlagP23N12, oddQFlagP23N13, oddQFlagP23N14, oddQFlagP23N15,
    oddQFlagP23N16, oddQFlagP23N17, oddQFlagP23N18, oddQFlagP23N19,
    oddQFlagP23N20, oddQFlagP23N21, oddQFlagP23N22, oddQFlagP23N23,
    oddQFlagP23N24, oddQFlagP23N25, oddQFlagP23N26, oddQFlagP23N27,
    oddQFlagP23N28, oddQFlagP23N29, oddQFlagP23N30, oddQFlagP23N31]

/-- The pair rows of the `32` nodes of panel `23` with the node weights, plus the bias. -/
def oddQPanelLitP23 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 23 0 : ℤ) * pairsWide 650 oddQLitP23N0 +
      (gramNodeWeight 23 1 : ℤ) * pairsWide 650 oddQLitP23N1 +
      (gramNodeWeight 23 2 : ℤ) * pairsWide 650 oddQLitP23N2 +
      (gramNodeWeight 23 3 : ℤ) * pairsWide 650 oddQLitP23N3 +
      (gramNodeWeight 23 4 : ℤ) * pairsWide 650 oddQLitP23N4 +
      (gramNodeWeight 23 5 : ℤ) * pairsWide 650 oddQLitP23N5 +
      (gramNodeWeight 23 6 : ℤ) * pairsWide 650 oddQLitP23N6 +
      (gramNodeWeight 23 7 : ℤ) * pairsWide 650 oddQLitP23N7 +
      (gramNodeWeight 23 8 : ℤ) * pairsWide 650 oddQLitP23N8 +
      (gramNodeWeight 23 9 : ℤ) * pairsWide 650 oddQLitP23N9 +
      (gramNodeWeight 23 10 : ℤ) * pairsWide 650 oddQLitP23N10 +
      (gramNodeWeight 23 11 : ℤ) * pairsWide 650 oddQLitP23N11 +
      (gramNodeWeight 23 12 : ℤ) * pairsWide 650 oddQLitP23N12 +
      (gramNodeWeight 23 13 : ℤ) * pairsWide 650 oddQLitP23N13 +
      (gramNodeWeight 23 14 : ℤ) * pairsWide 650 oddQLitP23N14 +
      (gramNodeWeight 23 15 : ℤ) * pairsWide 650 oddQLitP23N15 +
      (gramNodeWeight 23 16 : ℤ) * pairsWide 650 oddQLitP23N16 +
      (gramNodeWeight 23 17 : ℤ) * pairsWide 650 oddQLitP23N17 +
      (gramNodeWeight 23 18 : ℤ) * pairsWide 650 oddQLitP23N18 +
      (gramNodeWeight 23 19 : ℤ) * pairsWide 650 oddQLitP23N19 +
      (gramNodeWeight 23 20 : ℤ) * pairsWide 650 oddQLitP23N20 +
      (gramNodeWeight 23 21 : ℤ) * pairsWide 650 oddQLitP23N21 +
      (gramNodeWeight 23 22 : ℤ) * pairsWide 650 oddQLitP23N22 +
      (gramNodeWeight 23 23 : ℤ) * pairsWide 650 oddQLitP23N23 +
      (gramNodeWeight 23 24 : ℤ) * pairsWide 650 oddQLitP23N24 +
      (gramNodeWeight 23 25 : ℤ) * pairsWide 650 oddQLitP23N25 +
      (gramNodeWeight 23 26 : ℤ) * pairsWide 650 oddQLitP23N26 +
      (gramNodeWeight 23 27 : ℤ) * pairsWide 650 oddQLitP23N27 +
      (gramNodeWeight 23 28 : ℤ) * pairsWide 650 oddQLitP23N28 +
      (gramNodeWeight 23 29 : ℤ) * pairsWide 650 oddQLitP23N29 +
      (gramNodeWeight 23 30 : ℤ) * pairsWide 650 oddQLitP23N30 +
      (gramNodeWeight 23 31 : ℤ) * pairsWide 650 oddQLitP23N31 +
      zBias 256 650))

/-- The literal of panel `23` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP23 : (oddQPanelLitP23 : ℤ) = oddQPanelSum 23 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP23N0, oddQP23N1, oddQP23N2, oddQP23N3, oddQP23N4,
    oddQP23N5, oddQP23N6, oddQP23N7, oddQP23N8, oddQP23N9,
    oddQP23N10, oddQP23N11, oddQP23N12, oddQP23N13, oddQP23N14,
    oddQP23N15, oddQP23N16, oddQP23N17, oddQP23N18, oddQP23N19,
    oddQP23N20, oddQP23N21, oddQP23N22, oddQP23N23, oddQP23N24,
    oddQP23N25, oddQP23N26, oddQP23N27, oddQP23N28, oddQP23N29,
    oddQP23N30, oddQP23N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
