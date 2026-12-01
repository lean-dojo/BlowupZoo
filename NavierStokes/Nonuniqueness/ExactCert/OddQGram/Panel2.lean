/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P2G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P2G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P2G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P2G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `2`

## Motivation

What do the `32` nodes of panel `2` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP2` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP2`, `oddQPanelP2` (one example): the literal is `oddQPanelSum 2` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P2G0.lean` and `P2G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `2` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP2 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP2N0, oddQFlagP2N1, oddQFlagP2N2, oddQFlagP2N3,
    oddQFlagP2N4, oddQFlagP2N5, oddQFlagP2N6, oddQFlagP2N7,
    oddQFlagP2N8, oddQFlagP2N9, oddQFlagP2N10, oddQFlagP2N11,
    oddQFlagP2N12, oddQFlagP2N13, oddQFlagP2N14, oddQFlagP2N15,
    oddQFlagP2N16, oddQFlagP2N17, oddQFlagP2N18, oddQFlagP2N19,
    oddQFlagP2N20, oddQFlagP2N21, oddQFlagP2N22, oddQFlagP2N23,
    oddQFlagP2N24, oddQFlagP2N25, oddQFlagP2N26, oddQFlagP2N27,
    oddQFlagP2N28, oddQFlagP2N29, oddQFlagP2N30, oddQFlagP2N31]

/-- The pair rows of the `32` nodes of panel `2` with the node weights, plus the bias. -/
def oddQPanelLitP2 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 2 0 : ℤ) * pairsWide 650 oddQLitP2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 650 oddQLitP2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 650 oddQLitP2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 650 oddQLitP2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide 650 oddQLitP2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 650 oddQLitP2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 650 oddQLitP2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 650 oddQLitP2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide 650 oddQLitP2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 650 oddQLitP2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 650 oddQLitP2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 650 oddQLitP2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide 650 oddQLitP2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 650 oddQLitP2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 650 oddQLitP2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 650 oddQLitP2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide 650 oddQLitP2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide 650 oddQLitP2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide 650 oddQLitP2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide 650 oddQLitP2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide 650 oddQLitP2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide 650 oddQLitP2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide 650 oddQLitP2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide 650 oddQLitP2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide 650 oddQLitP2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 650 oddQLitP2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 650 oddQLitP2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 650 oddQLitP2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide 650 oddQLitP2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 650 oddQLitP2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 650 oddQLitP2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 650 oddQLitP2N31 +
      zBias 256 650))

/-- The literal of panel `2` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP2 : (oddQPanelLitP2 : ℤ) = oddQPanelSum 2 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP2N0, oddQP2N1, oddQP2N2, oddQP2N3, oddQP2N4,
    oddQP2N5, oddQP2N6, oddQP2N7, oddQP2N8, oddQP2N9,
    oddQP2N10, oddQP2N11, oddQP2N12, oddQP2N13, oddQP2N14,
    oddQP2N15, oddQP2N16, oddQP2N17, oddQP2N18, oddQP2N19,
    oddQP2N20, oddQP2N21, oddQP2N22, oddQP2N23, oddQP2N24,
    oddQP2N25, oddQP2N26, oddQP2N27, oddQP2N28, oddQP2N29,
    oddQP2N30, oddQP2N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
