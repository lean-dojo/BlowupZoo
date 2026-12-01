/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P29G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P29G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P29G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P29G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `29`

## Motivation

What do the `32` nodes of panel `29` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP29` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP29`, `oddQPanelP29` (one example): the literal is `oddQPanelSum 29` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P29G0.lean` and `P29G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `29` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP29 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP29N0, oddQFlagP29N1, oddQFlagP29N2, oddQFlagP29N3,
    oddQFlagP29N4, oddQFlagP29N5, oddQFlagP29N6, oddQFlagP29N7,
    oddQFlagP29N8, oddQFlagP29N9, oddQFlagP29N10, oddQFlagP29N11,
    oddQFlagP29N12, oddQFlagP29N13, oddQFlagP29N14, oddQFlagP29N15,
    oddQFlagP29N16, oddQFlagP29N17, oddQFlagP29N18, oddQFlagP29N19,
    oddQFlagP29N20, oddQFlagP29N21, oddQFlagP29N22, oddQFlagP29N23,
    oddQFlagP29N24, oddQFlagP29N25, oddQFlagP29N26, oddQFlagP29N27,
    oddQFlagP29N28, oddQFlagP29N29, oddQFlagP29N30, oddQFlagP29N31]

/-- The pair rows of the `32` nodes of panel `29` with the node weights, plus the bias. -/
def oddQPanelLitP29 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 29 0 : ℤ) * pairsWide 650 oddQLitP29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 650 oddQLitP29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 650 oddQLitP29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 650 oddQLitP29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide 650 oddQLitP29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 650 oddQLitP29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 650 oddQLitP29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 650 oddQLitP29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide 650 oddQLitP29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 650 oddQLitP29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 650 oddQLitP29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 650 oddQLitP29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide 650 oddQLitP29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 650 oddQLitP29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 650 oddQLitP29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 650 oddQLitP29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide 650 oddQLitP29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 650 oddQLitP29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 650 oddQLitP29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 650 oddQLitP29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide 650 oddQLitP29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 650 oddQLitP29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 650 oddQLitP29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 650 oddQLitP29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide 650 oddQLitP29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 650 oddQLitP29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 650 oddQLitP29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 650 oddQLitP29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide 650 oddQLitP29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 650 oddQLitP29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 650 oddQLitP29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 650 oddQLitP29N31 +
      zBias 256 650))

/-- The literal of panel `29` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP29 : (oddQPanelLitP29 : ℤ) = oddQPanelSum 29 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP29N0, oddQP29N1, oddQP29N2, oddQP29N3, oddQP29N4,
    oddQP29N5, oddQP29N6, oddQP29N7, oddQP29N8, oddQP29N9,
    oddQP29N10, oddQP29N11, oddQP29N12, oddQP29N13, oddQP29N14,
    oddQP29N15, oddQP29N16, oddQP29N17, oddQP29N18, oddQP29N19,
    oddQP29N20, oddQP29N21, oddQP29N22, oddQP29N23, oddQP29N24,
    oddQP29N25, oddQP29N26, oddQP29N27, oddQP29N28, oddQP29N29,
    oddQP29N30, oddQP29N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
