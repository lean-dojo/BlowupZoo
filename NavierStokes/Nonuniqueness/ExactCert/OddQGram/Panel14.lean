/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P14G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P14G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P14G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P14G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `14`

## Motivation

What do the `32` nodes of panel `14` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP14` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP14`, `oddQPanelP14` (one example): the literal is `oddQPanelSum 14` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P14G0.lean` and `P14G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `14` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP14 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP14N0, oddQFlagP14N1, oddQFlagP14N2, oddQFlagP14N3,
    oddQFlagP14N4, oddQFlagP14N5, oddQFlagP14N6, oddQFlagP14N7,
    oddQFlagP14N8, oddQFlagP14N9, oddQFlagP14N10, oddQFlagP14N11,
    oddQFlagP14N12, oddQFlagP14N13, oddQFlagP14N14, oddQFlagP14N15,
    oddQFlagP14N16, oddQFlagP14N17, oddQFlagP14N18, oddQFlagP14N19,
    oddQFlagP14N20, oddQFlagP14N21, oddQFlagP14N22, oddQFlagP14N23,
    oddQFlagP14N24, oddQFlagP14N25, oddQFlagP14N26, oddQFlagP14N27,
    oddQFlagP14N28, oddQFlagP14N29, oddQFlagP14N30, oddQFlagP14N31]

/-- The pair rows of the `32` nodes of panel `14` with the node weights, plus the bias. -/
def oddQPanelLitP14 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 14 0 : ℤ) * pairsWide 650 oddQLitP14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 650 oddQLitP14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 650 oddQLitP14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 650 oddQLitP14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide 650 oddQLitP14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 650 oddQLitP14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 650 oddQLitP14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 650 oddQLitP14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide 650 oddQLitP14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide 650 oddQLitP14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide 650 oddQLitP14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide 650 oddQLitP14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide 650 oddQLitP14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide 650 oddQLitP14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide 650 oddQLitP14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide 650 oddQLitP14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide 650 oddQLitP14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide 650 oddQLitP14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide 650 oddQLitP14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide 650 oddQLitP14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide 650 oddQLitP14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide 650 oddQLitP14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide 650 oddQLitP14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide 650 oddQLitP14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide 650 oddQLitP14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 650 oddQLitP14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 650 oddQLitP14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 650 oddQLitP14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide 650 oddQLitP14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 650 oddQLitP14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 650 oddQLitP14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 650 oddQLitP14N31 +
      zBias 256 650))

/-- The literal of panel `14` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP14 : (oddQPanelLitP14 : ℤ) = oddQPanelSum 14 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP14N0, oddQP14N1, oddQP14N2, oddQP14N3, oddQP14N4,
    oddQP14N5, oddQP14N6, oddQP14N7, oddQP14N8, oddQP14N9,
    oddQP14N10, oddQP14N11, oddQP14N12, oddQP14N13, oddQP14N14,
    oddQP14N15, oddQP14N16, oddQP14N17, oddQP14N18, oddQP14N19,
    oddQP14N20, oddQP14N21, oddQP14N22, oddQP14N23, oddQP14N24,
    oddQP14N25, oddQP14N26, oddQP14N27, oddQP14N28, oddQP14N29,
    oddQP14N30, oddQP14N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
