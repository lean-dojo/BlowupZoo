/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P4G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P4G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P4G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P4G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `4`

## Motivation

What do the `32` nodes of panel `4` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP4` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP4`, `oddQPanelP4` (one example): the literal is `oddQPanelSum 4` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P4G0.lean` and `P4G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `4` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP4 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 4 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP4N0, oddQFlagP4N1, oddQFlagP4N2, oddQFlagP4N3,
    oddQFlagP4N4, oddQFlagP4N5, oddQFlagP4N6, oddQFlagP4N7,
    oddQFlagP4N8, oddQFlagP4N9, oddQFlagP4N10, oddQFlagP4N11,
    oddQFlagP4N12, oddQFlagP4N13, oddQFlagP4N14, oddQFlagP4N15,
    oddQFlagP4N16, oddQFlagP4N17, oddQFlagP4N18, oddQFlagP4N19,
    oddQFlagP4N20, oddQFlagP4N21, oddQFlagP4N22, oddQFlagP4N23,
    oddQFlagP4N24, oddQFlagP4N25, oddQFlagP4N26, oddQFlagP4N27,
    oddQFlagP4N28, oddQFlagP4N29, oddQFlagP4N30, oddQFlagP4N31]

/-- The pair rows of the `32` nodes of panel `4` with the node weights, plus the bias. -/
def oddQPanelLitP4 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 4 0 : ℤ) * pairsWide 650 oddQLitP4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide 650 oddQLitP4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide 650 oddQLitP4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide 650 oddQLitP4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide 650 oddQLitP4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide 650 oddQLitP4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide 650 oddQLitP4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide 650 oddQLitP4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide 650 oddQLitP4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 650 oddQLitP4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 650 oddQLitP4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 650 oddQLitP4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide 650 oddQLitP4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 650 oddQLitP4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 650 oddQLitP4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 650 oddQLitP4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide 650 oddQLitP4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 650 oddQLitP4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 650 oddQLitP4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 650 oddQLitP4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide 650 oddQLitP4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 650 oddQLitP4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 650 oddQLitP4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 650 oddQLitP4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide 650 oddQLitP4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 650 oddQLitP4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 650 oddQLitP4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 650 oddQLitP4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide 650 oddQLitP4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 650 oddQLitP4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 650 oddQLitP4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 650 oddQLitP4N31 +
      zBias 256 650))

/-- The literal of panel `4` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP4 : (oddQPanelLitP4 : ℤ) = oddQPanelSum 4 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP4N0, oddQP4N1, oddQP4N2, oddQP4N3, oddQP4N4,
    oddQP4N5, oddQP4N6, oddQP4N7, oddQP4N8, oddQP4N9,
    oddQP4N10, oddQP4N11, oddQP4N12, oddQP4N13, oddQP4N14,
    oddQP4N15, oddQP4N16, oddQP4N17, oddQP4N18, oddQP4N19,
    oddQP4N20, oddQP4N21, oddQP4N22, oddQP4N23, oddQP4N24,
    oddQP4N25, oddQP4N26, oddQP4N27, oddQP4N28, oddQP4N29,
    oddQP4N30, oddQP4N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
