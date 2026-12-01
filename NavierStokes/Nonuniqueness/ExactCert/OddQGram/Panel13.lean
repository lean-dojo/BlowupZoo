/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P13G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P13G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P13G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P13G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `13`

## Motivation

What do the `32` nodes of panel `13` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP13` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP13`, `oddQPanelP13` (one example): the literal is `oddQPanelSum 13` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P13G0.lean` and `P13G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `13` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP13 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP13N0, oddQFlagP13N1, oddQFlagP13N2, oddQFlagP13N3,
    oddQFlagP13N4, oddQFlagP13N5, oddQFlagP13N6, oddQFlagP13N7,
    oddQFlagP13N8, oddQFlagP13N9, oddQFlagP13N10, oddQFlagP13N11,
    oddQFlagP13N12, oddQFlagP13N13, oddQFlagP13N14, oddQFlagP13N15,
    oddQFlagP13N16, oddQFlagP13N17, oddQFlagP13N18, oddQFlagP13N19,
    oddQFlagP13N20, oddQFlagP13N21, oddQFlagP13N22, oddQFlagP13N23,
    oddQFlagP13N24, oddQFlagP13N25, oddQFlagP13N26, oddQFlagP13N27,
    oddQFlagP13N28, oddQFlagP13N29, oddQFlagP13N30, oddQFlagP13N31]

/-- The pair rows of the `32` nodes of panel `13` with the node weights, plus the bias. -/
def oddQPanelLitP13 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 13 0 : ℤ) * pairsWide 650 oddQLitP13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide 650 oddQLitP13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide 650 oddQLitP13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide 650 oddQLitP13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide 650 oddQLitP13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide 650 oddQLitP13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide 650 oddQLitP13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide 650 oddQLitP13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide 650 oddQLitP13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide 650 oddQLitP13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide 650 oddQLitP13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide 650 oddQLitP13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide 650 oddQLitP13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide 650 oddQLitP13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide 650 oddQLitP13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide 650 oddQLitP13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide 650 oddQLitP13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 650 oddQLitP13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 650 oddQLitP13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 650 oddQLitP13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide 650 oddQLitP13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 650 oddQLitP13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 650 oddQLitP13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 650 oddQLitP13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide 650 oddQLitP13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 650 oddQLitP13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 650 oddQLitP13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 650 oddQLitP13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide 650 oddQLitP13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 650 oddQLitP13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 650 oddQLitP13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 650 oddQLitP13N31 +
      zBias 256 650))

/-- The literal of panel `13` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP13 : (oddQPanelLitP13 : ℤ) = oddQPanelSum 13 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP13N0, oddQP13N1, oddQP13N2, oddQP13N3, oddQP13N4,
    oddQP13N5, oddQP13N6, oddQP13N7, oddQP13N8, oddQP13N9,
    oddQP13N10, oddQP13N11, oddQP13N12, oddQP13N13, oddQP13N14,
    oddQP13N15, oddQP13N16, oddQP13N17, oddQP13N18, oddQP13N19,
    oddQP13N20, oddQP13N21, oddQP13N22, oddQP13N23, oddQP13N24,
    oddQP13N25, oddQP13N26, oddQP13N27, oddQP13N28, oddQP13N29,
    oddQP13N30, oddQP13N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
