/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P27G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P27G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P27G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P27G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `27`

## Motivation

What do the `32` nodes of panel `27` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP27` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP27`, `oddQPanelP27` (one example): the literal is `oddQPanelSum 27` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P27G0.lean` and `P27G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `27` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP27 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP27N0, oddQFlagP27N1, oddQFlagP27N2, oddQFlagP27N3,
    oddQFlagP27N4, oddQFlagP27N5, oddQFlagP27N6, oddQFlagP27N7,
    oddQFlagP27N8, oddQFlagP27N9, oddQFlagP27N10, oddQFlagP27N11,
    oddQFlagP27N12, oddQFlagP27N13, oddQFlagP27N14, oddQFlagP27N15,
    oddQFlagP27N16, oddQFlagP27N17, oddQFlagP27N18, oddQFlagP27N19,
    oddQFlagP27N20, oddQFlagP27N21, oddQFlagP27N22, oddQFlagP27N23,
    oddQFlagP27N24, oddQFlagP27N25, oddQFlagP27N26, oddQFlagP27N27,
    oddQFlagP27N28, oddQFlagP27N29, oddQFlagP27N30, oddQFlagP27N31]

/-- The pair rows of the `32` nodes of panel `27` with the node weights, plus the bias. -/
def oddQPanelLitP27 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 27 0 : ℤ) * pairsWide 650 oddQLitP27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 650 oddQLitP27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 650 oddQLitP27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 650 oddQLitP27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide 650 oddQLitP27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 650 oddQLitP27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 650 oddQLitP27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 650 oddQLitP27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide 650 oddQLitP27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 650 oddQLitP27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 650 oddQLitP27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 650 oddQLitP27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide 650 oddQLitP27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 650 oddQLitP27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 650 oddQLitP27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 650 oddQLitP27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide 650 oddQLitP27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 650 oddQLitP27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 650 oddQLitP27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 650 oddQLitP27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide 650 oddQLitP27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 650 oddQLitP27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 650 oddQLitP27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 650 oddQLitP27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide 650 oddQLitP27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide 650 oddQLitP27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide 650 oddQLitP27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide 650 oddQLitP27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide 650 oddQLitP27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide 650 oddQLitP27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide 650 oddQLitP27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide 650 oddQLitP27N31 +
      zBias 256 650))

/-- The literal of panel `27` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP27 : (oddQPanelLitP27 : ℤ) = oddQPanelSum 27 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP27N0, oddQP27N1, oddQP27N2, oddQP27N3, oddQP27N4,
    oddQP27N5, oddQP27N6, oddQP27N7, oddQP27N8, oddQP27N9,
    oddQP27N10, oddQP27N11, oddQP27N12, oddQP27N13, oddQP27N14,
    oddQP27N15, oddQP27N16, oddQP27N17, oddQP27N18, oddQP27N19,
    oddQP27N20, oddQP27N21, oddQP27N22, oddQP27N23, oddQP27N24,
    oddQP27N25, oddQP27N26, oddQP27N27, oddQP27N28, oddQP27N29,
    oddQP27N30, oddQP27N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
