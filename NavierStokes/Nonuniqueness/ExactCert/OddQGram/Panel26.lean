/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P26G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P26G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P26G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P26G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `26`

## Motivation

What do the `32` nodes of panel `26` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP26` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP26`, `oddQPanelP26` (one example): the literal is `oddQPanelSum 26` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P26G0.lean` and `P26G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `26` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP26 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP26N0, oddQFlagP26N1, oddQFlagP26N2, oddQFlagP26N3,
    oddQFlagP26N4, oddQFlagP26N5, oddQFlagP26N6, oddQFlagP26N7,
    oddQFlagP26N8, oddQFlagP26N9, oddQFlagP26N10, oddQFlagP26N11,
    oddQFlagP26N12, oddQFlagP26N13, oddQFlagP26N14, oddQFlagP26N15,
    oddQFlagP26N16, oddQFlagP26N17, oddQFlagP26N18, oddQFlagP26N19,
    oddQFlagP26N20, oddQFlagP26N21, oddQFlagP26N22, oddQFlagP26N23,
    oddQFlagP26N24, oddQFlagP26N25, oddQFlagP26N26, oddQFlagP26N27,
    oddQFlagP26N28, oddQFlagP26N29, oddQFlagP26N30, oddQFlagP26N31]

/-- The pair rows of the `32` nodes of panel `26` with the node weights, plus the bias. -/
def oddQPanelLitP26 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 26 0 : ℤ) * pairsWide 650 oddQLitP26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 650 oddQLitP26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 650 oddQLitP26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 650 oddQLitP26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide 650 oddQLitP26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 650 oddQLitP26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 650 oddQLitP26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 650 oddQLitP26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide 650 oddQLitP26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide 650 oddQLitP26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide 650 oddQLitP26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide 650 oddQLitP26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide 650 oddQLitP26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide 650 oddQLitP26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide 650 oddQLitP26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide 650 oddQLitP26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide 650 oddQLitP26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 650 oddQLitP26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 650 oddQLitP26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 650 oddQLitP26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide 650 oddQLitP26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 650 oddQLitP26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 650 oddQLitP26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 650 oddQLitP26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide 650 oddQLitP26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 650 oddQLitP26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 650 oddQLitP26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 650 oddQLitP26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide 650 oddQLitP26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 650 oddQLitP26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 650 oddQLitP26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 650 oddQLitP26N31 +
      zBias 256 650))

/-- The literal of panel `26` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP26 : (oddQPanelLitP26 : ℤ) = oddQPanelSum 26 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP26N0, oddQP26N1, oddQP26N2, oddQP26N3, oddQP26N4,
    oddQP26N5, oddQP26N6, oddQP26N7, oddQP26N8, oddQP26N9,
    oddQP26N10, oddQP26N11, oddQP26N12, oddQP26N13, oddQP26N14,
    oddQP26N15, oddQP26N16, oddQP26N17, oddQP26N18, oddQP26N19,
    oddQP26N20, oddQP26N21, oddQP26N22, oddQP26N23, oddQP26N24,
    oddQP26N25, oddQP26N26, oddQP26N27, oddQP26N28, oddQP26N29,
    oddQP26N30, oddQP26N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
