/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P12G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P12G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P12G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P12G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `12`

## Motivation

What do the `32` nodes of panel `12` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP12` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP12`, `oddQPanelP12` (one example): the literal is `oddQPanelSum 12` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P12G0.lean` and `P12G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `12` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP12 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP12N0, oddQFlagP12N1, oddQFlagP12N2, oddQFlagP12N3,
    oddQFlagP12N4, oddQFlagP12N5, oddQFlagP12N6, oddQFlagP12N7,
    oddQFlagP12N8, oddQFlagP12N9, oddQFlagP12N10, oddQFlagP12N11,
    oddQFlagP12N12, oddQFlagP12N13, oddQFlagP12N14, oddQFlagP12N15,
    oddQFlagP12N16, oddQFlagP12N17, oddQFlagP12N18, oddQFlagP12N19,
    oddQFlagP12N20, oddQFlagP12N21, oddQFlagP12N22, oddQFlagP12N23,
    oddQFlagP12N24, oddQFlagP12N25, oddQFlagP12N26, oddQFlagP12N27,
    oddQFlagP12N28, oddQFlagP12N29, oddQFlagP12N30, oddQFlagP12N31]

/-- The pair rows of the `32` nodes of panel `12` with the node weights, plus the bias. -/
def oddQPanelLitP12 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 12 0 : ℤ) * pairsWide 650 oddQLitP12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 650 oddQLitP12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 650 oddQLitP12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 650 oddQLitP12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide 650 oddQLitP12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 650 oddQLitP12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 650 oddQLitP12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 650 oddQLitP12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide 650 oddQLitP12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 650 oddQLitP12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 650 oddQLitP12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 650 oddQLitP12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide 650 oddQLitP12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 650 oddQLitP12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 650 oddQLitP12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 650 oddQLitP12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide 650 oddQLitP12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 650 oddQLitP12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 650 oddQLitP12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 650 oddQLitP12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide 650 oddQLitP12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 650 oddQLitP12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 650 oddQLitP12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 650 oddQLitP12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide 650 oddQLitP12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide 650 oddQLitP12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide 650 oddQLitP12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide 650 oddQLitP12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide 650 oddQLitP12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide 650 oddQLitP12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide 650 oddQLitP12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide 650 oddQLitP12N31 +
      zBias 256 650))

/-- The literal of panel `12` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP12 : (oddQPanelLitP12 : ℤ) = oddQPanelSum 12 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP12N0, oddQP12N1, oddQP12N2, oddQP12N3, oddQP12N4,
    oddQP12N5, oddQP12N6, oddQP12N7, oddQP12N8, oddQP12N9,
    oddQP12N10, oddQP12N11, oddQP12N12, oddQP12N13, oddQP12N14,
    oddQP12N15, oddQP12N16, oddQP12N17, oddQP12N18, oddQP12N19,
    oddQP12N20, oddQP12N21, oddQP12N22, oddQP12N23, oddQP12N24,
    oddQP12N25, oddQP12N26, oddQP12N27, oddQP12N28, oddQP12N29,
    oddQP12N30, oddQP12N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
