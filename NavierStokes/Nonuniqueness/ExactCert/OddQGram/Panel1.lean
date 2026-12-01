/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P1G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P1G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P1G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P1G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `1`

## Motivation

What do the `32` nodes of panel `1` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP1` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP1`, `oddQPanelP1` (one example): the literal is `oddQPanelSum 1` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P1G0.lean` and `P1G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `1` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP1 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP1N0, oddQFlagP1N1, oddQFlagP1N2, oddQFlagP1N3,
    oddQFlagP1N4, oddQFlagP1N5, oddQFlagP1N6, oddQFlagP1N7,
    oddQFlagP1N8, oddQFlagP1N9, oddQFlagP1N10, oddQFlagP1N11,
    oddQFlagP1N12, oddQFlagP1N13, oddQFlagP1N14, oddQFlagP1N15,
    oddQFlagP1N16, oddQFlagP1N17, oddQFlagP1N18, oddQFlagP1N19,
    oddQFlagP1N20, oddQFlagP1N21, oddQFlagP1N22, oddQFlagP1N23,
    oddQFlagP1N24, oddQFlagP1N25, oddQFlagP1N26, oddQFlagP1N27,
    oddQFlagP1N28, oddQFlagP1N29, oddQFlagP1N30, oddQFlagP1N31]

/-- The pair rows of the `32` nodes of panel `1` with the node weights, plus the bias. -/
def oddQPanelLitP1 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 1 0 : ℤ) * pairsWide 650 oddQLitP1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 650 oddQLitP1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 650 oddQLitP1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 650 oddQLitP1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide 650 oddQLitP1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 650 oddQLitP1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 650 oddQLitP1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 650 oddQLitP1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide 650 oddQLitP1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 650 oddQLitP1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 650 oddQLitP1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 650 oddQLitP1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide 650 oddQLitP1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 650 oddQLitP1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 650 oddQLitP1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 650 oddQLitP1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide 650 oddQLitP1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 650 oddQLitP1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 650 oddQLitP1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 650 oddQLitP1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide 650 oddQLitP1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 650 oddQLitP1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 650 oddQLitP1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 650 oddQLitP1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide 650 oddQLitP1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide 650 oddQLitP1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide 650 oddQLitP1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide 650 oddQLitP1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide 650 oddQLitP1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide 650 oddQLitP1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide 650 oddQLitP1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide 650 oddQLitP1N31 +
      zBias 256 650))

/-- The literal of panel `1` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP1 : (oddQPanelLitP1 : ℤ) = oddQPanelSum 1 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP1N0, oddQP1N1, oddQP1N2, oddQP1N3, oddQP1N4,
    oddQP1N5, oddQP1N6, oddQP1N7, oddQP1N8, oddQP1N9,
    oddQP1N10, oddQP1N11, oddQP1N12, oddQP1N13, oddQP1N14,
    oddQP1N15, oddQP1N16, oddQP1N17, oddQP1N18, oddQP1N19,
    oddQP1N20, oddQP1N21, oddQP1N22, oddQP1N23, oddQP1N24,
    oddQP1N25, oddQP1N26, oddQP1N27, oddQP1N28, oddQP1N29,
    oddQP1N30, oddQP1N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
