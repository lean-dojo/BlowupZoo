/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P3G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P3G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P3G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P3G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `3`

## Motivation

What do the `32` nodes of panel `3` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP3` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP3`, `oddQPanelP3` (one example): the literal is `oddQPanelSum 3` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P3G0.lean` and `P3G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `3` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP3 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 3 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP3N0, oddQFlagP3N1, oddQFlagP3N2, oddQFlagP3N3,
    oddQFlagP3N4, oddQFlagP3N5, oddQFlagP3N6, oddQFlagP3N7,
    oddQFlagP3N8, oddQFlagP3N9, oddQFlagP3N10, oddQFlagP3N11,
    oddQFlagP3N12, oddQFlagP3N13, oddQFlagP3N14, oddQFlagP3N15,
    oddQFlagP3N16, oddQFlagP3N17, oddQFlagP3N18, oddQFlagP3N19,
    oddQFlagP3N20, oddQFlagP3N21, oddQFlagP3N22, oddQFlagP3N23,
    oddQFlagP3N24, oddQFlagP3N25, oddQFlagP3N26, oddQFlagP3N27,
    oddQFlagP3N28, oddQFlagP3N29, oddQFlagP3N30, oddQFlagP3N31]

/-- The pair rows of the `32` nodes of panel `3` with the node weights, plus the bias. -/
def oddQPanelLitP3 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 3 0 : ℤ) * pairsWide 650 oddQLitP3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 650 oddQLitP3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 650 oddQLitP3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 650 oddQLitP3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide 650 oddQLitP3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 650 oddQLitP3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 650 oddQLitP3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 650 oddQLitP3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide 650 oddQLitP3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 650 oddQLitP3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 650 oddQLitP3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 650 oddQLitP3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide 650 oddQLitP3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 650 oddQLitP3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 650 oddQLitP3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 650 oddQLitP3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide 650 oddQLitP3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 650 oddQLitP3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 650 oddQLitP3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 650 oddQLitP3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide 650 oddQLitP3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 650 oddQLitP3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 650 oddQLitP3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 650 oddQLitP3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide 650 oddQLitP3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide 650 oddQLitP3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide 650 oddQLitP3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide 650 oddQLitP3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide 650 oddQLitP3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide 650 oddQLitP3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide 650 oddQLitP3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide 650 oddQLitP3N31 +
      zBias 256 650))

/-- The literal of panel `3` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP3 : (oddQPanelLitP3 : ℤ) = oddQPanelSum 3 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP3N0, oddQP3N1, oddQP3N2, oddQP3N3, oddQP3N4,
    oddQP3N5, oddQP3N6, oddQP3N7, oddQP3N8, oddQP3N9,
    oddQP3N10, oddQP3N11, oddQP3N12, oddQP3N13, oddQP3N14,
    oddQP3N15, oddQP3N16, oddQP3N17, oddQP3N18, oddQP3N19,
    oddQP3N20, oddQP3N21, oddQP3N22, oddQP3N23, oddQP3N24,
    oddQP3N25, oddQP3N26, oddQP3N27, oddQP3N28, oddQP3N29,
    oddQP3N30, oddQP3N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
