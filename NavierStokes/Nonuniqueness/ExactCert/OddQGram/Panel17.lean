/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P17G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P17G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P17G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P17G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `17`

## Motivation

What do the `32` nodes of panel `17` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP17` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP17`, `oddQPanelP17` (one example): the literal is `oddQPanelSum 17` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P17G0.lean` and `P17G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `17` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP17 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP17N0, oddQFlagP17N1, oddQFlagP17N2, oddQFlagP17N3,
    oddQFlagP17N4, oddQFlagP17N5, oddQFlagP17N6, oddQFlagP17N7,
    oddQFlagP17N8, oddQFlagP17N9, oddQFlagP17N10, oddQFlagP17N11,
    oddQFlagP17N12, oddQFlagP17N13, oddQFlagP17N14, oddQFlagP17N15,
    oddQFlagP17N16, oddQFlagP17N17, oddQFlagP17N18, oddQFlagP17N19,
    oddQFlagP17N20, oddQFlagP17N21, oddQFlagP17N22, oddQFlagP17N23,
    oddQFlagP17N24, oddQFlagP17N25, oddQFlagP17N26, oddQFlagP17N27,
    oddQFlagP17N28, oddQFlagP17N29, oddQFlagP17N30, oddQFlagP17N31]

/-- The pair rows of the `32` nodes of panel `17` with the node weights, plus the bias. -/
def oddQPanelLitP17 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 17 0 : ℤ) * pairsWide 650 oddQLitP17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 650 oddQLitP17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 650 oddQLitP17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 650 oddQLitP17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 650 oddQLitP17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 650 oddQLitP17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 650 oddQLitP17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 650 oddQLitP17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 650 oddQLitP17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 650 oddQLitP17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 650 oddQLitP17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 650 oddQLitP17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 650 oddQLitP17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 650 oddQLitP17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 650 oddQLitP17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 650 oddQLitP17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 650 oddQLitP17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 650 oddQLitP17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 650 oddQLitP17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 650 oddQLitP17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 650 oddQLitP17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 650 oddQLitP17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 650 oddQLitP17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 650 oddQLitP17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 650 oddQLitP17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 650 oddQLitP17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 650 oddQLitP17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 650 oddQLitP17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 650 oddQLitP17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 650 oddQLitP17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 650 oddQLitP17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 650 oddQLitP17N31 +
      zBias 256 650))

/-- The literal of panel `17` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP17 : (oddQPanelLitP17 : ℤ) = oddQPanelSum 17 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP17N0, oddQP17N1, oddQP17N2, oddQP17N3, oddQP17N4,
    oddQP17N5, oddQP17N6, oddQP17N7, oddQP17N8, oddQP17N9,
    oddQP17N10, oddQP17N11, oddQP17N12, oddQP17N13, oddQP17N14,
    oddQP17N15, oddQP17N16, oddQP17N17, oddQP17N18, oddQP17N19,
    oddQP17N20, oddQP17N21, oddQP17N22, oddQP17N23, oddQP17N24,
    oddQP17N25, oddQP17N26, oddQP17N27, oddQP17N28, oddQP17N29,
    oddQP17N30, oddQP17N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
