/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P16G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P16G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P16G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P16G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `16`

## Motivation

What do the `32` nodes of panel `16` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP16` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP16`, `oddQPanelP16` (one example): the literal is `oddQPanelSum 16` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P16G0.lean` and `P16G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `16` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP16 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP16N0, oddQFlagP16N1, oddQFlagP16N2, oddQFlagP16N3,
    oddQFlagP16N4, oddQFlagP16N5, oddQFlagP16N6, oddQFlagP16N7,
    oddQFlagP16N8, oddQFlagP16N9, oddQFlagP16N10, oddQFlagP16N11,
    oddQFlagP16N12, oddQFlagP16N13, oddQFlagP16N14, oddQFlagP16N15,
    oddQFlagP16N16, oddQFlagP16N17, oddQFlagP16N18, oddQFlagP16N19,
    oddQFlagP16N20, oddQFlagP16N21, oddQFlagP16N22, oddQFlagP16N23,
    oddQFlagP16N24, oddQFlagP16N25, oddQFlagP16N26, oddQFlagP16N27,
    oddQFlagP16N28, oddQFlagP16N29, oddQFlagP16N30, oddQFlagP16N31]

/-- The pair rows of the `32` nodes of panel `16` with the node weights, plus the bias. -/
def oddQPanelLitP16 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 16 0 : ℤ) * pairsWide 650 oddQLitP16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 650 oddQLitP16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 650 oddQLitP16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 650 oddQLitP16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide 650 oddQLitP16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 650 oddQLitP16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 650 oddQLitP16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 650 oddQLitP16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide 650 oddQLitP16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 650 oddQLitP16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 650 oddQLitP16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 650 oddQLitP16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide 650 oddQLitP16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 650 oddQLitP16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 650 oddQLitP16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 650 oddQLitP16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide 650 oddQLitP16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 650 oddQLitP16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 650 oddQLitP16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 650 oddQLitP16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide 650 oddQLitP16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 650 oddQLitP16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 650 oddQLitP16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 650 oddQLitP16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide 650 oddQLitP16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 650 oddQLitP16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 650 oddQLitP16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 650 oddQLitP16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide 650 oddQLitP16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 650 oddQLitP16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 650 oddQLitP16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 650 oddQLitP16N31 +
      zBias 256 650))

/-- The literal of panel `16` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP16 : (oddQPanelLitP16 : ℤ) = oddQPanelSum 16 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP16N0, oddQP16N1, oddQP16N2, oddQP16N3, oddQP16N4,
    oddQP16N5, oddQP16N6, oddQP16N7, oddQP16N8, oddQP16N9,
    oddQP16N10, oddQP16N11, oddQP16N12, oddQP16N13, oddQP16N14,
    oddQP16N15, oddQP16N16, oddQP16N17, oddQP16N18, oddQP16N19,
    oddQP16N20, oddQP16N21, oddQP16N22, oddQP16N23, oddQP16N24,
    oddQP16N25, oddQP16N26, oddQP16N27, oddQP16N28, oddQP16N29,
    oddQP16N30, oddQP16N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
