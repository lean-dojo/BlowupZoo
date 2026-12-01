/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P30G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P30G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P30G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P30G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `30`

## Motivation

What do the `32` nodes of panel `30` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP30` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP30`, `oddQPanelP30` (one example): the literal is `oddQPanelSum 30` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P30G0.lean` and `P30G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `30` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP30 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP30N0, oddQFlagP30N1, oddQFlagP30N2, oddQFlagP30N3,
    oddQFlagP30N4, oddQFlagP30N5, oddQFlagP30N6, oddQFlagP30N7,
    oddQFlagP30N8, oddQFlagP30N9, oddQFlagP30N10, oddQFlagP30N11,
    oddQFlagP30N12, oddQFlagP30N13, oddQFlagP30N14, oddQFlagP30N15,
    oddQFlagP30N16, oddQFlagP30N17, oddQFlagP30N18, oddQFlagP30N19,
    oddQFlagP30N20, oddQFlagP30N21, oddQFlagP30N22, oddQFlagP30N23,
    oddQFlagP30N24, oddQFlagP30N25, oddQFlagP30N26, oddQFlagP30N27,
    oddQFlagP30N28, oddQFlagP30N29, oddQFlagP30N30, oddQFlagP30N31]

/-- The pair rows of the `32` nodes of panel `30` with the node weights, plus the bias. -/
def oddQPanelLitP30 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 30 0 : ℤ) * pairsWide 650 oddQLitP30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 650 oddQLitP30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 650 oddQLitP30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 650 oddQLitP30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide 650 oddQLitP30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 650 oddQLitP30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 650 oddQLitP30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 650 oddQLitP30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide 650 oddQLitP30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 650 oddQLitP30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 650 oddQLitP30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 650 oddQLitP30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide 650 oddQLitP30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 650 oddQLitP30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 650 oddQLitP30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 650 oddQLitP30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide 650 oddQLitP30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 650 oddQLitP30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 650 oddQLitP30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 650 oddQLitP30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide 650 oddQLitP30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 650 oddQLitP30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 650 oddQLitP30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 650 oddQLitP30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide 650 oddQLitP30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 650 oddQLitP30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 650 oddQLitP30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 650 oddQLitP30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide 650 oddQLitP30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 650 oddQLitP30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 650 oddQLitP30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 650 oddQLitP30N31 +
      zBias 256 650))

/-- The literal of panel `30` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP30 : (oddQPanelLitP30 : ℤ) = oddQPanelSum 30 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP30N0, oddQP30N1, oddQP30N2, oddQP30N3, oddQP30N4,
    oddQP30N5, oddQP30N6, oddQP30N7, oddQP30N8, oddQP30N9,
    oddQP30N10, oddQP30N11, oddQP30N12, oddQP30N13, oddQP30N14,
    oddQP30N15, oddQP30N16, oddQP30N17, oddQP30N18, oddQP30N19,
    oddQP30N20, oddQP30N21, oddQP30N22, oddQP30N23, oddQP30N24,
    oddQP30N25, oddQP30N26, oddQP30N27, oddQP30N28, oddQP30N29,
    oddQP30N30, oddQP30N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
