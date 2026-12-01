/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P25G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P25G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P25G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P25G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `25`

## Motivation

What do the `32` nodes of panel `25` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP25` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP25`, `oddQPanelP25` (one example): the literal is `oddQPanelSum 25` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P25G0.lean` and `P25G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `25` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP25 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP25N0, oddQFlagP25N1, oddQFlagP25N2, oddQFlagP25N3,
    oddQFlagP25N4, oddQFlagP25N5, oddQFlagP25N6, oddQFlagP25N7,
    oddQFlagP25N8, oddQFlagP25N9, oddQFlagP25N10, oddQFlagP25N11,
    oddQFlagP25N12, oddQFlagP25N13, oddQFlagP25N14, oddQFlagP25N15,
    oddQFlagP25N16, oddQFlagP25N17, oddQFlagP25N18, oddQFlagP25N19,
    oddQFlagP25N20, oddQFlagP25N21, oddQFlagP25N22, oddQFlagP25N23,
    oddQFlagP25N24, oddQFlagP25N25, oddQFlagP25N26, oddQFlagP25N27,
    oddQFlagP25N28, oddQFlagP25N29, oddQFlagP25N30, oddQFlagP25N31]

/-- The pair rows of the `32` nodes of panel `25` with the node weights, plus the bias. -/
def oddQPanelLitP25 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 25 0 : ℤ) * pairsWide 650 oddQLitP25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 650 oddQLitP25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 650 oddQLitP25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 650 oddQLitP25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide 650 oddQLitP25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 650 oddQLitP25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 650 oddQLitP25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 650 oddQLitP25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide 650 oddQLitP25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 650 oddQLitP25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 650 oddQLitP25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 650 oddQLitP25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide 650 oddQLitP25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 650 oddQLitP25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 650 oddQLitP25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 650 oddQLitP25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide 650 oddQLitP25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 650 oddQLitP25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 650 oddQLitP25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 650 oddQLitP25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide 650 oddQLitP25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 650 oddQLitP25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 650 oddQLitP25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 650 oddQLitP25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide 650 oddQLitP25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 650 oddQLitP25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 650 oddQLitP25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 650 oddQLitP25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide 650 oddQLitP25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 650 oddQLitP25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 650 oddQLitP25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 650 oddQLitP25N31 +
      zBias 256 650))

/-- The literal of panel `25` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP25 : (oddQPanelLitP25 : ℤ) = oddQPanelSum 25 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP25N0, oddQP25N1, oddQP25N2, oddQP25N3, oddQP25N4,
    oddQP25N5, oddQP25N6, oddQP25N7, oddQP25N8, oddQP25N9,
    oddQP25N10, oddQP25N11, oddQP25N12, oddQP25N13, oddQP25N14,
    oddQP25N15, oddQP25N16, oddQP25N17, oddQP25N18, oddQP25N19,
    oddQP25N20, oddQP25N21, oddQP25N22, oddQP25N23, oddQP25N24,
    oddQP25N25, oddQP25N26, oddQP25N27, oddQP25N28, oddQP25N29,
    oddQP25N30, oddQP25N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
