/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P34G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P34G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P34G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P34G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `34`

## Motivation

What do the `32` nodes of panel `34` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP34` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP34`, `oddQPanelP34` (one example): the literal is `oddQPanelSum 34` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P34G0.lean` and `P34G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `34` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP34 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP34N0, oddQFlagP34N1, oddQFlagP34N2, oddQFlagP34N3,
    oddQFlagP34N4, oddQFlagP34N5, oddQFlagP34N6, oddQFlagP34N7,
    oddQFlagP34N8, oddQFlagP34N9, oddQFlagP34N10, oddQFlagP34N11,
    oddQFlagP34N12, oddQFlagP34N13, oddQFlagP34N14, oddQFlagP34N15,
    oddQFlagP34N16, oddQFlagP34N17, oddQFlagP34N18, oddQFlagP34N19,
    oddQFlagP34N20, oddQFlagP34N21, oddQFlagP34N22, oddQFlagP34N23,
    oddQFlagP34N24, oddQFlagP34N25, oddQFlagP34N26, oddQFlagP34N27,
    oddQFlagP34N28, oddQFlagP34N29, oddQFlagP34N30, oddQFlagP34N31]

/-- The pair rows of the `32` nodes of panel `34` with the node weights, plus the bias. -/
def oddQPanelLitP34 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 34 0 : ℤ) * pairsWide 650 oddQLitP34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 650 oddQLitP34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 650 oddQLitP34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 650 oddQLitP34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide 650 oddQLitP34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 650 oddQLitP34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 650 oddQLitP34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 650 oddQLitP34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide 650 oddQLitP34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 650 oddQLitP34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 650 oddQLitP34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 650 oddQLitP34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide 650 oddQLitP34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 650 oddQLitP34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 650 oddQLitP34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 650 oddQLitP34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide 650 oddQLitP34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 650 oddQLitP34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 650 oddQLitP34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 650 oddQLitP34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide 650 oddQLitP34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 650 oddQLitP34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 650 oddQLitP34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 650 oddQLitP34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide 650 oddQLitP34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 650 oddQLitP34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 650 oddQLitP34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 650 oddQLitP34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide 650 oddQLitP34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 650 oddQLitP34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 650 oddQLitP34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 650 oddQLitP34N31 +
      zBias 256 650))

/-- The literal of panel `34` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP34 : (oddQPanelLitP34 : ℤ) = oddQPanelSum 34 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP34N0, oddQP34N1, oddQP34N2, oddQP34N3, oddQP34N4,
    oddQP34N5, oddQP34N6, oddQP34N7, oddQP34N8, oddQP34N9,
    oddQP34N10, oddQP34N11, oddQP34N12, oddQP34N13, oddQP34N14,
    oddQP34N15, oddQP34N16, oddQP34N17, oddQP34N18, oddQP34N19,
    oddQP34N20, oddQP34N21, oddQP34N22, oddQP34N23, oddQP34N24,
    oddQP34N25, oddQP34N26, oddQP34N27, oddQP34N28, oddQP34N29,
    oddQP34N30, oddQP34N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
