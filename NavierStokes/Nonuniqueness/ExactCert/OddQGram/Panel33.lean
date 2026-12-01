/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P33G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P33G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P33G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P33G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `33`

## Motivation

What do the `32` nodes of panel `33` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP33` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP33`, `oddQPanelP33` (one example): the literal is `oddQPanelSum 33` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P33G0.lean` and `P33G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `33` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP33 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP33N0, oddQFlagP33N1, oddQFlagP33N2, oddQFlagP33N3,
    oddQFlagP33N4, oddQFlagP33N5, oddQFlagP33N6, oddQFlagP33N7,
    oddQFlagP33N8, oddQFlagP33N9, oddQFlagP33N10, oddQFlagP33N11,
    oddQFlagP33N12, oddQFlagP33N13, oddQFlagP33N14, oddQFlagP33N15,
    oddQFlagP33N16, oddQFlagP33N17, oddQFlagP33N18, oddQFlagP33N19,
    oddQFlagP33N20, oddQFlagP33N21, oddQFlagP33N22, oddQFlagP33N23,
    oddQFlagP33N24, oddQFlagP33N25, oddQFlagP33N26, oddQFlagP33N27,
    oddQFlagP33N28, oddQFlagP33N29, oddQFlagP33N30, oddQFlagP33N31]

/-- The pair rows of the `32` nodes of panel `33` with the node weights, plus the bias. -/
def oddQPanelLitP33 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 33 0 : ℤ) * pairsWide 650 oddQLitP33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 650 oddQLitP33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 650 oddQLitP33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 650 oddQLitP33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide 650 oddQLitP33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 650 oddQLitP33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 650 oddQLitP33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 650 oddQLitP33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide 650 oddQLitP33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 650 oddQLitP33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 650 oddQLitP33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 650 oddQLitP33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide 650 oddQLitP33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 650 oddQLitP33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 650 oddQLitP33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 650 oddQLitP33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide 650 oddQLitP33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 650 oddQLitP33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 650 oddQLitP33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 650 oddQLitP33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide 650 oddQLitP33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 650 oddQLitP33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 650 oddQLitP33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 650 oddQLitP33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide 650 oddQLitP33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 650 oddQLitP33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 650 oddQLitP33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 650 oddQLitP33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide 650 oddQLitP33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 650 oddQLitP33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 650 oddQLitP33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 650 oddQLitP33N31 +
      zBias 256 650))

/-- The literal of panel `33` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP33 : (oddQPanelLitP33 : ℤ) = oddQPanelSum 33 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP33N0, oddQP33N1, oddQP33N2, oddQP33N3, oddQP33N4,
    oddQP33N5, oddQP33N6, oddQP33N7, oddQP33N8, oddQP33N9,
    oddQP33N10, oddQP33N11, oddQP33N12, oddQP33N13, oddQP33N14,
    oddQP33N15, oddQP33N16, oddQP33N17, oddQP33N18, oddQP33N19,
    oddQP33N20, oddQP33N21, oddQP33N22, oddQP33N23, oddQP33N24,
    oddQP33N25, oddQP33N26, oddQP33N27, oddQP33N28, oddQP33N29,
    oddQP33N30, oddQP33N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
