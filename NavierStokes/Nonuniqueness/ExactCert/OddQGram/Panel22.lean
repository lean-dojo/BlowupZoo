/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P22G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P22G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P22G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P22G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `22`

## Motivation

What do the `32` nodes of panel `22` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP22` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP22`, `oddQPanelP22` (one example): the literal is `oddQPanelSum 22` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P22G0.lean` and `P22G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `22` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP22 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 22 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP22N0, oddQFlagP22N1, oddQFlagP22N2, oddQFlagP22N3,
    oddQFlagP22N4, oddQFlagP22N5, oddQFlagP22N6, oddQFlagP22N7,
    oddQFlagP22N8, oddQFlagP22N9, oddQFlagP22N10, oddQFlagP22N11,
    oddQFlagP22N12, oddQFlagP22N13, oddQFlagP22N14, oddQFlagP22N15,
    oddQFlagP22N16, oddQFlagP22N17, oddQFlagP22N18, oddQFlagP22N19,
    oddQFlagP22N20, oddQFlagP22N21, oddQFlagP22N22, oddQFlagP22N23,
    oddQFlagP22N24, oddQFlagP22N25, oddQFlagP22N26, oddQFlagP22N27,
    oddQFlagP22N28, oddQFlagP22N29, oddQFlagP22N30, oddQFlagP22N31]

/-- The pair rows of the `32` nodes of panel `22` with the node weights, plus the bias. -/
def oddQPanelLitP22 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 22 0 : ℤ) * pairsWide 650 oddQLitP22N0 +
      (gramNodeWeight 22 1 : ℤ) * pairsWide 650 oddQLitP22N1 +
      (gramNodeWeight 22 2 : ℤ) * pairsWide 650 oddQLitP22N2 +
      (gramNodeWeight 22 3 : ℤ) * pairsWide 650 oddQLitP22N3 +
      (gramNodeWeight 22 4 : ℤ) * pairsWide 650 oddQLitP22N4 +
      (gramNodeWeight 22 5 : ℤ) * pairsWide 650 oddQLitP22N5 +
      (gramNodeWeight 22 6 : ℤ) * pairsWide 650 oddQLitP22N6 +
      (gramNodeWeight 22 7 : ℤ) * pairsWide 650 oddQLitP22N7 +
      (gramNodeWeight 22 8 : ℤ) * pairsWide 650 oddQLitP22N8 +
      (gramNodeWeight 22 9 : ℤ) * pairsWide 650 oddQLitP22N9 +
      (gramNodeWeight 22 10 : ℤ) * pairsWide 650 oddQLitP22N10 +
      (gramNodeWeight 22 11 : ℤ) * pairsWide 650 oddQLitP22N11 +
      (gramNodeWeight 22 12 : ℤ) * pairsWide 650 oddQLitP22N12 +
      (gramNodeWeight 22 13 : ℤ) * pairsWide 650 oddQLitP22N13 +
      (gramNodeWeight 22 14 : ℤ) * pairsWide 650 oddQLitP22N14 +
      (gramNodeWeight 22 15 : ℤ) * pairsWide 650 oddQLitP22N15 +
      (gramNodeWeight 22 16 : ℤ) * pairsWide 650 oddQLitP22N16 +
      (gramNodeWeight 22 17 : ℤ) * pairsWide 650 oddQLitP22N17 +
      (gramNodeWeight 22 18 : ℤ) * pairsWide 650 oddQLitP22N18 +
      (gramNodeWeight 22 19 : ℤ) * pairsWide 650 oddQLitP22N19 +
      (gramNodeWeight 22 20 : ℤ) * pairsWide 650 oddQLitP22N20 +
      (gramNodeWeight 22 21 : ℤ) * pairsWide 650 oddQLitP22N21 +
      (gramNodeWeight 22 22 : ℤ) * pairsWide 650 oddQLitP22N22 +
      (gramNodeWeight 22 23 : ℤ) * pairsWide 650 oddQLitP22N23 +
      (gramNodeWeight 22 24 : ℤ) * pairsWide 650 oddQLitP22N24 +
      (gramNodeWeight 22 25 : ℤ) * pairsWide 650 oddQLitP22N25 +
      (gramNodeWeight 22 26 : ℤ) * pairsWide 650 oddQLitP22N26 +
      (gramNodeWeight 22 27 : ℤ) * pairsWide 650 oddQLitP22N27 +
      (gramNodeWeight 22 28 : ℤ) * pairsWide 650 oddQLitP22N28 +
      (gramNodeWeight 22 29 : ℤ) * pairsWide 650 oddQLitP22N29 +
      (gramNodeWeight 22 30 : ℤ) * pairsWide 650 oddQLitP22N30 +
      (gramNodeWeight 22 31 : ℤ) * pairsWide 650 oddQLitP22N31 +
      zBias 256 650))

/-- The literal of panel `22` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP22 : (oddQPanelLitP22 : ℤ) = oddQPanelSum 22 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP22N0, oddQP22N1, oddQP22N2, oddQP22N3, oddQP22N4,
    oddQP22N5, oddQP22N6, oddQP22N7, oddQP22N8, oddQP22N9,
    oddQP22N10, oddQP22N11, oddQP22N12, oddQP22N13, oddQP22N14,
    oddQP22N15, oddQP22N16, oddQP22N17, oddQP22N18, oddQP22N19,
    oddQP22N20, oddQP22N21, oddQP22N22, oddQP22N23, oddQP22N24,
    oddQP22N25, oddQP22N26, oddQP22N27, oddQP22N28, oddQP22N29,
    oddQP22N30, oddQP22N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
