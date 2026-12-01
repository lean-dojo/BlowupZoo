/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P21G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P21G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P21G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P21G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `21`

## Motivation

What do the `32` nodes of panel `21` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP21` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP21`, `oddQPanelP21` (one example): the literal is `oddQPanelSum 21` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P21G0.lean` and `P21G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `21` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP21 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 21 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP21N0, oddQFlagP21N1, oddQFlagP21N2, oddQFlagP21N3,
    oddQFlagP21N4, oddQFlagP21N5, oddQFlagP21N6, oddQFlagP21N7,
    oddQFlagP21N8, oddQFlagP21N9, oddQFlagP21N10, oddQFlagP21N11,
    oddQFlagP21N12, oddQFlagP21N13, oddQFlagP21N14, oddQFlagP21N15,
    oddQFlagP21N16, oddQFlagP21N17, oddQFlagP21N18, oddQFlagP21N19,
    oddQFlagP21N20, oddQFlagP21N21, oddQFlagP21N22, oddQFlagP21N23,
    oddQFlagP21N24, oddQFlagP21N25, oddQFlagP21N26, oddQFlagP21N27,
    oddQFlagP21N28, oddQFlagP21N29, oddQFlagP21N30, oddQFlagP21N31]

/-- The pair rows of the `32` nodes of panel `21` with the node weights, plus the bias. -/
def oddQPanelLitP21 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 21 0 : ℤ) * pairsWide 650 oddQLitP21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 650 oddQLitP21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 650 oddQLitP21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 650 oddQLitP21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide 650 oddQLitP21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 650 oddQLitP21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 650 oddQLitP21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 650 oddQLitP21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide 650 oddQLitP21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 650 oddQLitP21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 650 oddQLitP21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 650 oddQLitP21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide 650 oddQLitP21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 650 oddQLitP21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 650 oddQLitP21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 650 oddQLitP21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide 650 oddQLitP21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 650 oddQLitP21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 650 oddQLitP21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 650 oddQLitP21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide 650 oddQLitP21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 650 oddQLitP21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 650 oddQLitP21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 650 oddQLitP21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide 650 oddQLitP21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide 650 oddQLitP21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide 650 oddQLitP21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide 650 oddQLitP21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide 650 oddQLitP21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide 650 oddQLitP21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide 650 oddQLitP21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide 650 oddQLitP21N31 +
      zBias 256 650))

/-- The literal of panel `21` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP21 : (oddQPanelLitP21 : ℤ) = oddQPanelSum 21 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP21N0, oddQP21N1, oddQP21N2, oddQP21N3, oddQP21N4,
    oddQP21N5, oddQP21N6, oddQP21N7, oddQP21N8, oddQP21N9,
    oddQP21N10, oddQP21N11, oddQP21N12, oddQP21N13, oddQP21N14,
    oddQP21N15, oddQP21N16, oddQP21N17, oddQP21N18, oddQP21N19,
    oddQP21N20, oddQP21N21, oddQP21N22, oddQP21N23, oddQP21N24,
    oddQP21N25, oddQP21N26, oddQP21N27, oddQP21N28, oddQP21N29,
    oddQP21N30, oddQP21N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
