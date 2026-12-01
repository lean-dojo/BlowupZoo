/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P8G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P8G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P8G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P8G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `8`

## Motivation

What do the `32` nodes of panel `8` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP8` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP8`, `oddQPanelP8` (one example): the literal is `oddQPanelSum 8` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P8G0.lean` and `P8G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `8` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP8 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP8N0, oddQFlagP8N1, oddQFlagP8N2, oddQFlagP8N3,
    oddQFlagP8N4, oddQFlagP8N5, oddQFlagP8N6, oddQFlagP8N7,
    oddQFlagP8N8, oddQFlagP8N9, oddQFlagP8N10, oddQFlagP8N11,
    oddQFlagP8N12, oddQFlagP8N13, oddQFlagP8N14, oddQFlagP8N15,
    oddQFlagP8N16, oddQFlagP8N17, oddQFlagP8N18, oddQFlagP8N19,
    oddQFlagP8N20, oddQFlagP8N21, oddQFlagP8N22, oddQFlagP8N23,
    oddQFlagP8N24, oddQFlagP8N25, oddQFlagP8N26, oddQFlagP8N27,
    oddQFlagP8N28, oddQFlagP8N29, oddQFlagP8N30, oddQFlagP8N31]

/-- The pair rows of the `32` nodes of panel `8` with the node weights, plus the bias. -/
def oddQPanelLitP8 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 8 0 : ℤ) * pairsWide 650 oddQLitP8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 650 oddQLitP8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 650 oddQLitP8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 650 oddQLitP8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 650 oddQLitP8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 650 oddQLitP8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 650 oddQLitP8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 650 oddQLitP8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 650 oddQLitP8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 650 oddQLitP8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 650 oddQLitP8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 650 oddQLitP8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 650 oddQLitP8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 650 oddQLitP8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 650 oddQLitP8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 650 oddQLitP8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 650 oddQLitP8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 650 oddQLitP8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 650 oddQLitP8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 650 oddQLitP8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 650 oddQLitP8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 650 oddQLitP8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 650 oddQLitP8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 650 oddQLitP8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 650 oddQLitP8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 650 oddQLitP8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 650 oddQLitP8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 650 oddQLitP8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 650 oddQLitP8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 650 oddQLitP8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 650 oddQLitP8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 650 oddQLitP8N31 +
      zBias 256 650))

/-- The literal of panel `8` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP8 : (oddQPanelLitP8 : ℤ) = oddQPanelSum 8 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP8N0, oddQP8N1, oddQP8N2, oddQP8N3, oddQP8N4,
    oddQP8N5, oddQP8N6, oddQP8N7, oddQP8N8, oddQP8N9,
    oddQP8N10, oddQP8N11, oddQP8N12, oddQP8N13, oddQP8N14,
    oddQP8N15, oddQP8N16, oddQP8N17, oddQP8N18, oddQP8N19,
    oddQP8N20, oddQP8N21, oddQP8N22, oddQP8N23, oddQP8N24,
    oddQP8N25, oddQP8N26, oddQP8N27, oddQP8N28, oddQP8N29,
    oddQP8N30, oddQP8N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
