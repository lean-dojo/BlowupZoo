/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P31G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P31G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P31G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P31G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `31`

## Motivation

What do the `32` nodes of panel `31` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP31` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP31`, `oddQPanelP31` (one example): the literal is `oddQPanelSum 31` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P31G0.lean` and `P31G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `31` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP31 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP31N0, oddQFlagP31N1, oddQFlagP31N2, oddQFlagP31N3,
    oddQFlagP31N4, oddQFlagP31N5, oddQFlagP31N6, oddQFlagP31N7,
    oddQFlagP31N8, oddQFlagP31N9, oddQFlagP31N10, oddQFlagP31N11,
    oddQFlagP31N12, oddQFlagP31N13, oddQFlagP31N14, oddQFlagP31N15,
    oddQFlagP31N16, oddQFlagP31N17, oddQFlagP31N18, oddQFlagP31N19,
    oddQFlagP31N20, oddQFlagP31N21, oddQFlagP31N22, oddQFlagP31N23,
    oddQFlagP31N24, oddQFlagP31N25, oddQFlagP31N26, oddQFlagP31N27,
    oddQFlagP31N28, oddQFlagP31N29, oddQFlagP31N30, oddQFlagP31N31]

/-- The pair rows of the `32` nodes of panel `31` with the node weights, plus the bias. -/
def oddQPanelLitP31 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 31 0 : ℤ) * pairsWide 650 oddQLitP31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 650 oddQLitP31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 650 oddQLitP31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 650 oddQLitP31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide 650 oddQLitP31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 650 oddQLitP31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 650 oddQLitP31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 650 oddQLitP31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide 650 oddQLitP31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 650 oddQLitP31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 650 oddQLitP31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 650 oddQLitP31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide 650 oddQLitP31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 650 oddQLitP31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 650 oddQLitP31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 650 oddQLitP31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide 650 oddQLitP31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 650 oddQLitP31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 650 oddQLitP31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 650 oddQLitP31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide 650 oddQLitP31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 650 oddQLitP31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 650 oddQLitP31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 650 oddQLitP31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide 650 oddQLitP31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 650 oddQLitP31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 650 oddQLitP31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 650 oddQLitP31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide 650 oddQLitP31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 650 oddQLitP31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 650 oddQLitP31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 650 oddQLitP31N31 +
      zBias 256 650))

/-- The literal of panel `31` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP31 : (oddQPanelLitP31 : ℤ) = oddQPanelSum 31 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP31N0, oddQP31N1, oddQP31N2, oddQP31N3, oddQP31N4,
    oddQP31N5, oddQP31N6, oddQP31N7, oddQP31N8, oddQP31N9,
    oddQP31N10, oddQP31N11, oddQP31N12, oddQP31N13, oddQP31N14,
    oddQP31N15, oddQP31N16, oddQP31N17, oddQP31N18, oddQP31N19,
    oddQP31N20, oddQP31N21, oddQP31N22, oddQP31N23, oddQP31N24,
    oddQP31N25, oddQP31N26, oddQP31N27, oddQP31N28, oddQP31N29,
    oddQP31N30, oddQP31N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
