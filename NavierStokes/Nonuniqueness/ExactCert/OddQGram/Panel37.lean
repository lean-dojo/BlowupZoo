/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P37G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P37G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P37G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P37G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `37`

## Motivation

What do the `32` nodes of panel `37` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP37` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP37`, `oddQPanelP37` (one example): the literal is `oddQPanelSum 37` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P37G0.lean` and `P37G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `37` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP37 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP37N0, oddQFlagP37N1, oddQFlagP37N2, oddQFlagP37N3,
    oddQFlagP37N4, oddQFlagP37N5, oddQFlagP37N6, oddQFlagP37N7,
    oddQFlagP37N8, oddQFlagP37N9, oddQFlagP37N10, oddQFlagP37N11,
    oddQFlagP37N12, oddQFlagP37N13, oddQFlagP37N14, oddQFlagP37N15,
    oddQFlagP37N16, oddQFlagP37N17, oddQFlagP37N18, oddQFlagP37N19,
    oddQFlagP37N20, oddQFlagP37N21, oddQFlagP37N22, oddQFlagP37N23,
    oddQFlagP37N24, oddQFlagP37N25, oddQFlagP37N26, oddQFlagP37N27,
    oddQFlagP37N28, oddQFlagP37N29, oddQFlagP37N30, oddQFlagP37N31]

/-- The pair rows of the `32` nodes of panel `37` with the node weights, plus the bias. -/
def oddQPanelLitP37 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 37 0 : ℤ) * pairsWide 650 oddQLitP37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 650 oddQLitP37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 650 oddQLitP37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 650 oddQLitP37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide 650 oddQLitP37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 650 oddQLitP37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 650 oddQLitP37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 650 oddQLitP37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide 650 oddQLitP37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 650 oddQLitP37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 650 oddQLitP37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 650 oddQLitP37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide 650 oddQLitP37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 650 oddQLitP37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 650 oddQLitP37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 650 oddQLitP37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide 650 oddQLitP37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 650 oddQLitP37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 650 oddQLitP37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 650 oddQLitP37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide 650 oddQLitP37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 650 oddQLitP37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 650 oddQLitP37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 650 oddQLitP37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide 650 oddQLitP37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 650 oddQLitP37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 650 oddQLitP37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 650 oddQLitP37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide 650 oddQLitP37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 650 oddQLitP37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 650 oddQLitP37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 650 oddQLitP37N31 +
      zBias 256 650))

/-- The literal of panel `37` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP37 : (oddQPanelLitP37 : ℤ) = oddQPanelSum 37 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP37N0, oddQP37N1, oddQP37N2, oddQP37N3, oddQP37N4,
    oddQP37N5, oddQP37N6, oddQP37N7, oddQP37N8, oddQP37N9,
    oddQP37N10, oddQP37N11, oddQP37N12, oddQP37N13, oddQP37N14,
    oddQP37N15, oddQP37N16, oddQP37N17, oddQP37N18, oddQP37N19,
    oddQP37N20, oddQP37N21, oddQP37N22, oddQP37N23, oddQP37N24,
    oddQP37N25, oddQP37N26, oddQP37N27, oddQP37N28, oddQP37N29,
    oddQP37N30, oddQP37N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
