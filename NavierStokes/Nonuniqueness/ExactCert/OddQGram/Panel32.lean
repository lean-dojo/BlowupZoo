/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P32G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P32G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P32G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P32G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `32`

## Motivation

What do the `32` nodes of panel `32` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP32` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP32`, `oddQPanelP32` (one example): the literal is `oddQPanelSum 32` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P32G0.lean` and `P32G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `32` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP32 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP32N0, oddQFlagP32N1, oddQFlagP32N2, oddQFlagP32N3,
    oddQFlagP32N4, oddQFlagP32N5, oddQFlagP32N6, oddQFlagP32N7,
    oddQFlagP32N8, oddQFlagP32N9, oddQFlagP32N10, oddQFlagP32N11,
    oddQFlagP32N12, oddQFlagP32N13, oddQFlagP32N14, oddQFlagP32N15,
    oddQFlagP32N16, oddQFlagP32N17, oddQFlagP32N18, oddQFlagP32N19,
    oddQFlagP32N20, oddQFlagP32N21, oddQFlagP32N22, oddQFlagP32N23,
    oddQFlagP32N24, oddQFlagP32N25, oddQFlagP32N26, oddQFlagP32N27,
    oddQFlagP32N28, oddQFlagP32N29, oddQFlagP32N30, oddQFlagP32N31]

/-- The pair rows of the `32` nodes of panel `32` with the node weights, plus the bias. -/
def oddQPanelLitP32 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 32 0 : ℤ) * pairsWide 650 oddQLitP32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 650 oddQLitP32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 650 oddQLitP32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 650 oddQLitP32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide 650 oddQLitP32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 650 oddQLitP32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 650 oddQLitP32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 650 oddQLitP32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide 650 oddQLitP32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 650 oddQLitP32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 650 oddQLitP32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 650 oddQLitP32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide 650 oddQLitP32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 650 oddQLitP32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 650 oddQLitP32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 650 oddQLitP32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide 650 oddQLitP32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 650 oddQLitP32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 650 oddQLitP32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 650 oddQLitP32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide 650 oddQLitP32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 650 oddQLitP32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 650 oddQLitP32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 650 oddQLitP32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide 650 oddQLitP32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide 650 oddQLitP32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide 650 oddQLitP32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide 650 oddQLitP32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide 650 oddQLitP32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide 650 oddQLitP32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide 650 oddQLitP32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide 650 oddQLitP32N31 +
      zBias 256 650))

/-- The literal of panel `32` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP32 : (oddQPanelLitP32 : ℤ) = oddQPanelSum 32 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP32N0, oddQP32N1, oddQP32N2, oddQP32N3, oddQP32N4,
    oddQP32N5, oddQP32N6, oddQP32N7, oddQP32N8, oddQP32N9,
    oddQP32N10, oddQP32N11, oddQP32N12, oddQP32N13, oddQP32N14,
    oddQP32N15, oddQP32N16, oddQP32N17, oddQP32N18, oddQP32N19,
    oddQP32N20, oddQP32N21, oddQP32N22, oddQP32N23, oddQP32N24,
    oddQP32N25, oddQP32N26, oddQP32N27, oddQP32N28, oddQP32N29,
    oddQP32N30, oddQP32N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
