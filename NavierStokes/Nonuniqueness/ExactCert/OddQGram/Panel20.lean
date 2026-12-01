/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P20G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P20G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P20G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P20G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `20`

## Motivation

What do the `32` nodes of panel `20` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP20` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP20`, `oddQPanelP20` (one example): the literal is `oddQPanelSum 20` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P20G0.lean` and `P20G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `20` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP20 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP20N0, oddQFlagP20N1, oddQFlagP20N2, oddQFlagP20N3,
    oddQFlagP20N4, oddQFlagP20N5, oddQFlagP20N6, oddQFlagP20N7,
    oddQFlagP20N8, oddQFlagP20N9, oddQFlagP20N10, oddQFlagP20N11,
    oddQFlagP20N12, oddQFlagP20N13, oddQFlagP20N14, oddQFlagP20N15,
    oddQFlagP20N16, oddQFlagP20N17, oddQFlagP20N18, oddQFlagP20N19,
    oddQFlagP20N20, oddQFlagP20N21, oddQFlagP20N22, oddQFlagP20N23,
    oddQFlagP20N24, oddQFlagP20N25, oddQFlagP20N26, oddQFlagP20N27,
    oddQFlagP20N28, oddQFlagP20N29, oddQFlagP20N30, oddQFlagP20N31]

/-- The pair rows of the `32` nodes of panel `20` with the node weights, plus the bias. -/
def oddQPanelLitP20 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 20 0 : ℤ) * pairsWide 650 oddQLitP20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 650 oddQLitP20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 650 oddQLitP20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 650 oddQLitP20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide 650 oddQLitP20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 650 oddQLitP20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 650 oddQLitP20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 650 oddQLitP20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide 650 oddQLitP20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 650 oddQLitP20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 650 oddQLitP20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 650 oddQLitP20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide 650 oddQLitP20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 650 oddQLitP20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 650 oddQLitP20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 650 oddQLitP20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide 650 oddQLitP20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 650 oddQLitP20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 650 oddQLitP20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 650 oddQLitP20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide 650 oddQLitP20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 650 oddQLitP20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 650 oddQLitP20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 650 oddQLitP20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide 650 oddQLitP20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide 650 oddQLitP20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide 650 oddQLitP20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide 650 oddQLitP20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide 650 oddQLitP20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide 650 oddQLitP20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide 650 oddQLitP20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide 650 oddQLitP20N31 +
      zBias 256 650))

/-- The literal of panel `20` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP20 : (oddQPanelLitP20 : ℤ) = oddQPanelSum 20 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP20N0, oddQP20N1, oddQP20N2, oddQP20N3, oddQP20N4,
    oddQP20N5, oddQP20N6, oddQP20N7, oddQP20N8, oddQP20N9,
    oddQP20N10, oddQP20N11, oddQP20N12, oddQP20N13, oddQP20N14,
    oddQP20N15, oddQP20N16, oddQP20N17, oddQP20N18, oddQP20N19,
    oddQP20N20, oddQP20N21, oddQP20N22, oddQP20N23, oddQP20N24,
    oddQP20N25, oddQP20N26, oddQP20N27, oddQP20N28, oddQP20N29,
    oddQP20N30, oddQP20N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
