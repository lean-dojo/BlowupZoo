/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P5G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P5G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P5G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P5G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `5`

## Motivation

What do the `32` nodes of panel `5` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP5` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP5`, `oddQPanelP5` (one example): the literal is `oddQPanelSum 5` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P5G0.lean` and `P5G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `5` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP5 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP5N0, oddQFlagP5N1, oddQFlagP5N2, oddQFlagP5N3,
    oddQFlagP5N4, oddQFlagP5N5, oddQFlagP5N6, oddQFlagP5N7,
    oddQFlagP5N8, oddQFlagP5N9, oddQFlagP5N10, oddQFlagP5N11,
    oddQFlagP5N12, oddQFlagP5N13, oddQFlagP5N14, oddQFlagP5N15,
    oddQFlagP5N16, oddQFlagP5N17, oddQFlagP5N18, oddQFlagP5N19,
    oddQFlagP5N20, oddQFlagP5N21, oddQFlagP5N22, oddQFlagP5N23,
    oddQFlagP5N24, oddQFlagP5N25, oddQFlagP5N26, oddQFlagP5N27,
    oddQFlagP5N28, oddQFlagP5N29, oddQFlagP5N30, oddQFlagP5N31]

/-- The pair rows of the `32` nodes of panel `5` with the node weights, plus the bias. -/
def oddQPanelLitP5 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 5 0 : ℤ) * pairsWide 650 oddQLitP5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 650 oddQLitP5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 650 oddQLitP5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 650 oddQLitP5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide 650 oddQLitP5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 650 oddQLitP5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 650 oddQLitP5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 650 oddQLitP5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide 650 oddQLitP5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 650 oddQLitP5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 650 oddQLitP5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 650 oddQLitP5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide 650 oddQLitP5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 650 oddQLitP5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 650 oddQLitP5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 650 oddQLitP5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide 650 oddQLitP5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 650 oddQLitP5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 650 oddQLitP5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 650 oddQLitP5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide 650 oddQLitP5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 650 oddQLitP5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 650 oddQLitP5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 650 oddQLitP5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide 650 oddQLitP5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide 650 oddQLitP5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide 650 oddQLitP5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide 650 oddQLitP5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide 650 oddQLitP5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide 650 oddQLitP5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide 650 oddQLitP5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide 650 oddQLitP5N31 +
      zBias 256 650))

/-- The literal of panel `5` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP5 : (oddQPanelLitP5 : ℤ) = oddQPanelSum 5 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP5N0, oddQP5N1, oddQP5N2, oddQP5N3, oddQP5N4,
    oddQP5N5, oddQP5N6, oddQP5N7, oddQP5N8, oddQP5N9,
    oddQP5N10, oddQP5N11, oddQP5N12, oddQP5N13, oddQP5N14,
    oddQP5N15, oddQP5N16, oddQP5N17, oddQP5N18, oddQP5N19,
    oddQP5N20, oddQP5N21, oddQP5N22, oddQP5N23, oddQP5N24,
    oddQP5N25, oddQP5N26, oddQP5N27, oddQP5N28, oddQP5N29,
    oddQP5N30, oddQP5N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
