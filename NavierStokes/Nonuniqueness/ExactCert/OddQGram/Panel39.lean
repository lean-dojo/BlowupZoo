/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P39G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P39G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P39G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P39G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `39`

## Motivation

What do the `32` nodes of panel `39` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP39` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP39`, `oddQPanelP39` (one example): the literal is `oddQPanelSum 39` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P39G0.lean` and `P39G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `39` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP39 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP39N0, oddQFlagP39N1, oddQFlagP39N2, oddQFlagP39N3,
    oddQFlagP39N4, oddQFlagP39N5, oddQFlagP39N6, oddQFlagP39N7,
    oddQFlagP39N8, oddQFlagP39N9, oddQFlagP39N10, oddQFlagP39N11,
    oddQFlagP39N12, oddQFlagP39N13, oddQFlagP39N14, oddQFlagP39N15,
    oddQFlagP39N16, oddQFlagP39N17, oddQFlagP39N18, oddQFlagP39N19,
    oddQFlagP39N20, oddQFlagP39N21, oddQFlagP39N22, oddQFlagP39N23,
    oddQFlagP39N24, oddQFlagP39N25, oddQFlagP39N26, oddQFlagP39N27,
    oddQFlagP39N28, oddQFlagP39N29, oddQFlagP39N30, oddQFlagP39N31]

/-- The pair rows of the `32` nodes of panel `39` with the node weights, plus the bias. -/
def oddQPanelLitP39 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 39 0 : ℤ) * pairsWide 650 oddQLitP39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 650 oddQLitP39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 650 oddQLitP39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 650 oddQLitP39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide 650 oddQLitP39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 650 oddQLitP39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 650 oddQLitP39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 650 oddQLitP39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide 650 oddQLitP39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 650 oddQLitP39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 650 oddQLitP39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 650 oddQLitP39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide 650 oddQLitP39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 650 oddQLitP39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 650 oddQLitP39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 650 oddQLitP39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide 650 oddQLitP39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 650 oddQLitP39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 650 oddQLitP39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 650 oddQLitP39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide 650 oddQLitP39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 650 oddQLitP39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 650 oddQLitP39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 650 oddQLitP39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide 650 oddQLitP39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 650 oddQLitP39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 650 oddQLitP39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 650 oddQLitP39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide 650 oddQLitP39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 650 oddQLitP39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 650 oddQLitP39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 650 oddQLitP39N31 +
      zBias 256 650))

/-- The literal of panel `39` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP39 : (oddQPanelLitP39 : ℤ) = oddQPanelSum 39 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP39N0, oddQP39N1, oddQP39N2, oddQP39N3, oddQP39N4,
    oddQP39N5, oddQP39N6, oddQP39N7, oddQP39N8, oddQP39N9,
    oddQP39N10, oddQP39N11, oddQP39N12, oddQP39N13, oddQP39N14,
    oddQP39N15, oddQP39N16, oddQP39N17, oddQP39N18, oddQP39N19,
    oddQP39N20, oddQP39N21, oddQP39N22, oddQP39N23, oddQP39N24,
    oddQP39N25, oddQP39N26, oddQP39N27, oddQP39N28, oddQP39N29,
    oddQP39N30, oddQP39N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
