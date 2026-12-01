/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P15G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P15G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P15G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P15G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `15`

## Motivation

What do the `32` nodes of panel `15` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP15` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP15`, `oddQPanelP15` (one example): the literal is `oddQPanelSum 15` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P15G0.lean` and `P15G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `15` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP15 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP15N0, oddQFlagP15N1, oddQFlagP15N2, oddQFlagP15N3,
    oddQFlagP15N4, oddQFlagP15N5, oddQFlagP15N6, oddQFlagP15N7,
    oddQFlagP15N8, oddQFlagP15N9, oddQFlagP15N10, oddQFlagP15N11,
    oddQFlagP15N12, oddQFlagP15N13, oddQFlagP15N14, oddQFlagP15N15,
    oddQFlagP15N16, oddQFlagP15N17, oddQFlagP15N18, oddQFlagP15N19,
    oddQFlagP15N20, oddQFlagP15N21, oddQFlagP15N22, oddQFlagP15N23,
    oddQFlagP15N24, oddQFlagP15N25, oddQFlagP15N26, oddQFlagP15N27,
    oddQFlagP15N28, oddQFlagP15N29, oddQFlagP15N30, oddQFlagP15N31]

/-- The pair rows of the `32` nodes of panel `15` with the node weights, plus the bias. -/
def oddQPanelLitP15 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 15 0 : ℤ) * pairsWide 650 oddQLitP15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 650 oddQLitP15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 650 oddQLitP15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 650 oddQLitP15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide 650 oddQLitP15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 650 oddQLitP15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 650 oddQLitP15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 650 oddQLitP15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide 650 oddQLitP15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 650 oddQLitP15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 650 oddQLitP15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 650 oddQLitP15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide 650 oddQLitP15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 650 oddQLitP15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 650 oddQLitP15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 650 oddQLitP15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide 650 oddQLitP15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 650 oddQLitP15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 650 oddQLitP15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 650 oddQLitP15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide 650 oddQLitP15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 650 oddQLitP15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 650 oddQLitP15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 650 oddQLitP15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide 650 oddQLitP15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 650 oddQLitP15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 650 oddQLitP15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 650 oddQLitP15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide 650 oddQLitP15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 650 oddQLitP15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 650 oddQLitP15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 650 oddQLitP15N31 +
      zBias 256 650))

/-- The literal of panel `15` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP15 : (oddQPanelLitP15 : ℤ) = oddQPanelSum 15 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP15N0, oddQP15N1, oddQP15N2, oddQP15N3, oddQP15N4,
    oddQP15N5, oddQP15N6, oddQP15N7, oddQP15N8, oddQP15N9,
    oddQP15N10, oddQP15N11, oddQP15N12, oddQP15N13, oddQP15N14,
    oddQP15N15, oddQP15N16, oddQP15N17, oddQP15N18, oddQP15N19,
    oddQP15N20, oddQP15N21, oddQP15N22, oddQP15N23, oddQP15N24,
    oddQP15N25, oddQP15N26, oddQP15N27, oddQP15N28, oddQP15N29,
    oddQP15N30, oddQP15N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
