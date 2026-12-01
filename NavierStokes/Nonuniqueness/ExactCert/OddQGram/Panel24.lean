/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P24G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P24G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P24G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P24G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `24`

## Motivation

What do the `32` nodes of panel `24` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP24` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP24`, `oddQPanelP24` (one example): the literal is `oddQPanelSum 24` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P24G0.lean` and `P24G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `24` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP24 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP24N0, oddQFlagP24N1, oddQFlagP24N2, oddQFlagP24N3,
    oddQFlagP24N4, oddQFlagP24N5, oddQFlagP24N6, oddQFlagP24N7,
    oddQFlagP24N8, oddQFlagP24N9, oddQFlagP24N10, oddQFlagP24N11,
    oddQFlagP24N12, oddQFlagP24N13, oddQFlagP24N14, oddQFlagP24N15,
    oddQFlagP24N16, oddQFlagP24N17, oddQFlagP24N18, oddQFlagP24N19,
    oddQFlagP24N20, oddQFlagP24N21, oddQFlagP24N22, oddQFlagP24N23,
    oddQFlagP24N24, oddQFlagP24N25, oddQFlagP24N26, oddQFlagP24N27,
    oddQFlagP24N28, oddQFlagP24N29, oddQFlagP24N30, oddQFlagP24N31]

/-- The pair rows of the `32` nodes of panel `24` with the node weights, plus the bias. -/
def oddQPanelLitP24 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 24 0 : ℤ) * pairsWide 650 oddQLitP24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 650 oddQLitP24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 650 oddQLitP24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 650 oddQLitP24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide 650 oddQLitP24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 650 oddQLitP24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 650 oddQLitP24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 650 oddQLitP24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide 650 oddQLitP24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 650 oddQLitP24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 650 oddQLitP24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 650 oddQLitP24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide 650 oddQLitP24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 650 oddQLitP24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 650 oddQLitP24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 650 oddQLitP24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide 650 oddQLitP24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 650 oddQLitP24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 650 oddQLitP24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 650 oddQLitP24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide 650 oddQLitP24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 650 oddQLitP24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 650 oddQLitP24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 650 oddQLitP24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide 650 oddQLitP24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 650 oddQLitP24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 650 oddQLitP24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 650 oddQLitP24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide 650 oddQLitP24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 650 oddQLitP24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 650 oddQLitP24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 650 oddQLitP24N31 +
      zBias 256 650))

/-- The literal of panel `24` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP24 : (oddQPanelLitP24 : ℤ) = oddQPanelSum 24 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP24N0, oddQP24N1, oddQP24N2, oddQP24N3, oddQP24N4,
    oddQP24N5, oddQP24N6, oddQP24N7, oddQP24N8, oddQP24N9,
    oddQP24N10, oddQP24N11, oddQP24N12, oddQP24N13, oddQP24N14,
    oddQP24N15, oddQP24N16, oddQP24N17, oddQP24N18, oddQP24N19,
    oddQP24N20, oddQP24N21, oddQP24N22, oddQP24N23, oddQP24N24,
    oddQP24N25, oddQP24N26, oddQP24N27, oddQP24N28, oddQP24N29,
    oddQP24N30, oddQP24N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
