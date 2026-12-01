/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P10G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P10G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P10G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P10G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `10`

## Motivation

What do the `32` nodes of panel `10` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP10` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP10`, `oddQPanelP10` (one example): the literal is `oddQPanelSum 10` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P10G0.lean` and `P10G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `10` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP10 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP10N0, oddQFlagP10N1, oddQFlagP10N2, oddQFlagP10N3,
    oddQFlagP10N4, oddQFlagP10N5, oddQFlagP10N6, oddQFlagP10N7,
    oddQFlagP10N8, oddQFlagP10N9, oddQFlagP10N10, oddQFlagP10N11,
    oddQFlagP10N12, oddQFlagP10N13, oddQFlagP10N14, oddQFlagP10N15,
    oddQFlagP10N16, oddQFlagP10N17, oddQFlagP10N18, oddQFlagP10N19,
    oddQFlagP10N20, oddQFlagP10N21, oddQFlagP10N22, oddQFlagP10N23,
    oddQFlagP10N24, oddQFlagP10N25, oddQFlagP10N26, oddQFlagP10N27,
    oddQFlagP10N28, oddQFlagP10N29, oddQFlagP10N30, oddQFlagP10N31]

/-- The pair rows of the `32` nodes of panel `10` with the node weights, plus the bias. -/
def oddQPanelLitP10 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 10 0 : ℤ) * pairsWide 650 oddQLitP10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 650 oddQLitP10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 650 oddQLitP10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 650 oddQLitP10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide 650 oddQLitP10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 650 oddQLitP10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 650 oddQLitP10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 650 oddQLitP10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide 650 oddQLitP10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 650 oddQLitP10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 650 oddQLitP10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 650 oddQLitP10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide 650 oddQLitP10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 650 oddQLitP10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 650 oddQLitP10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 650 oddQLitP10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide 650 oddQLitP10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 650 oddQLitP10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 650 oddQLitP10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 650 oddQLitP10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide 650 oddQLitP10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 650 oddQLitP10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 650 oddQLitP10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 650 oddQLitP10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide 650 oddQLitP10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 650 oddQLitP10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 650 oddQLitP10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 650 oddQLitP10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide 650 oddQLitP10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 650 oddQLitP10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 650 oddQLitP10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 650 oddQLitP10N31 +
      zBias 256 650))

/-- The literal of panel `10` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP10 : (oddQPanelLitP10 : ℤ) = oddQPanelSum 10 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP10N0, oddQP10N1, oddQP10N2, oddQP10N3, oddQP10N4,
    oddQP10N5, oddQP10N6, oddQP10N7, oddQP10N8, oddQP10N9,
    oddQP10N10, oddQP10N11, oddQP10N12, oddQP10N13, oddQP10N14,
    oddQP10N15, oddQP10N16, oddQP10N17, oddQP10N18, oddQP10N19,
    oddQP10N20, oddQP10N21, oddQP10N22, oddQP10N23, oddQP10N24,
    oddQP10N25, oddQP10N26, oddQP10N27, oddQP10N28, oddQP10N29,
    oddQP10N30, oddQP10N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
