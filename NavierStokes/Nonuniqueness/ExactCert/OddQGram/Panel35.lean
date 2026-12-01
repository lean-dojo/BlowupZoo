/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P35G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P35G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P35G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P35G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `35`

## Motivation

What do the `32` nodes of panel `35` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP35` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP35`, `oddQPanelP35` (one example): the literal is `oddQPanelSum 35` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P35G0.lean` and `P35G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `35` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP35 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP35N0, oddQFlagP35N1, oddQFlagP35N2, oddQFlagP35N3,
    oddQFlagP35N4, oddQFlagP35N5, oddQFlagP35N6, oddQFlagP35N7,
    oddQFlagP35N8, oddQFlagP35N9, oddQFlagP35N10, oddQFlagP35N11,
    oddQFlagP35N12, oddQFlagP35N13, oddQFlagP35N14, oddQFlagP35N15,
    oddQFlagP35N16, oddQFlagP35N17, oddQFlagP35N18, oddQFlagP35N19,
    oddQFlagP35N20, oddQFlagP35N21, oddQFlagP35N22, oddQFlagP35N23,
    oddQFlagP35N24, oddQFlagP35N25, oddQFlagP35N26, oddQFlagP35N27,
    oddQFlagP35N28, oddQFlagP35N29, oddQFlagP35N30, oddQFlagP35N31]

/-- The pair rows of the `32` nodes of panel `35` with the node weights, plus the bias. -/
def oddQPanelLitP35 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 35 0 : ℤ) * pairsWide 650 oddQLitP35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 650 oddQLitP35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 650 oddQLitP35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 650 oddQLitP35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide 650 oddQLitP35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 650 oddQLitP35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 650 oddQLitP35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 650 oddQLitP35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide 650 oddQLitP35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 650 oddQLitP35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 650 oddQLitP35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 650 oddQLitP35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide 650 oddQLitP35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 650 oddQLitP35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 650 oddQLitP35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 650 oddQLitP35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide 650 oddQLitP35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 650 oddQLitP35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 650 oddQLitP35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 650 oddQLitP35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide 650 oddQLitP35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 650 oddQLitP35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 650 oddQLitP35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 650 oddQLitP35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide 650 oddQLitP35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 650 oddQLitP35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 650 oddQLitP35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 650 oddQLitP35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide 650 oddQLitP35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 650 oddQLitP35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 650 oddQLitP35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 650 oddQLitP35N31 +
      zBias 256 650))

/-- The literal of panel `35` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP35 : (oddQPanelLitP35 : ℤ) = oddQPanelSum 35 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP35N0, oddQP35N1, oddQP35N2, oddQP35N3, oddQP35N4,
    oddQP35N5, oddQP35N6, oddQP35N7, oddQP35N8, oddQP35N9,
    oddQP35N10, oddQP35N11, oddQP35N12, oddQP35N13, oddQP35N14,
    oddQP35N15, oddQP35N16, oddQP35N17, oddQP35N18, oddQP35N19,
    oddQP35N20, oddQP35N21, oddQP35N22, oddQP35N23, oddQP35N24,
    oddQP35N25, oddQP35N26, oddQP35N27, oddQP35N28, oddQP35N29,
    oddQP35N30, oddQP35N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
