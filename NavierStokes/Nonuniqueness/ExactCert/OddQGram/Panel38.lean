/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P38G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P38G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P38G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P38G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `38`

## Motivation

What do the `32` nodes of panel `38` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP38` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP38`, `oddQPanelP38` (one example): the literal is `oddQPanelSum 38` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P38G0.lean` and `P38G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `38` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP38 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP38N0, oddQFlagP38N1, oddQFlagP38N2, oddQFlagP38N3,
    oddQFlagP38N4, oddQFlagP38N5, oddQFlagP38N6, oddQFlagP38N7,
    oddQFlagP38N8, oddQFlagP38N9, oddQFlagP38N10, oddQFlagP38N11,
    oddQFlagP38N12, oddQFlagP38N13, oddQFlagP38N14, oddQFlagP38N15,
    oddQFlagP38N16, oddQFlagP38N17, oddQFlagP38N18, oddQFlagP38N19,
    oddQFlagP38N20, oddQFlagP38N21, oddQFlagP38N22, oddQFlagP38N23,
    oddQFlagP38N24, oddQFlagP38N25, oddQFlagP38N26, oddQFlagP38N27,
    oddQFlagP38N28, oddQFlagP38N29, oddQFlagP38N30, oddQFlagP38N31]

/-- The pair rows of the `32` nodes of panel `38` with the node weights, plus the bias. -/
def oddQPanelLitP38 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 38 0 : ℤ) * pairsWide 650 oddQLitP38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 650 oddQLitP38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 650 oddQLitP38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 650 oddQLitP38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 650 oddQLitP38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 650 oddQLitP38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 650 oddQLitP38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 650 oddQLitP38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 650 oddQLitP38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 650 oddQLitP38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 650 oddQLitP38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 650 oddQLitP38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 650 oddQLitP38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 650 oddQLitP38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 650 oddQLitP38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 650 oddQLitP38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 650 oddQLitP38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 650 oddQLitP38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 650 oddQLitP38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 650 oddQLitP38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 650 oddQLitP38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 650 oddQLitP38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 650 oddQLitP38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 650 oddQLitP38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 650 oddQLitP38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 650 oddQLitP38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 650 oddQLitP38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 650 oddQLitP38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 650 oddQLitP38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 650 oddQLitP38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 650 oddQLitP38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 650 oddQLitP38N31 +
      zBias 256 650))

/-- The literal of panel `38` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP38 : (oddQPanelLitP38 : ℤ) = oddQPanelSum 38 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP38N0, oddQP38N1, oddQP38N2, oddQP38N3, oddQP38N4,
    oddQP38N5, oddQP38N6, oddQP38N7, oddQP38N8, oddQP38N9,
    oddQP38N10, oddQP38N11, oddQP38N12, oddQP38N13, oddQP38N14,
    oddQP38N15, oddQP38N16, oddQP38N17, oddQP38N18, oddQP38N19,
    oddQP38N20, oddQP38N21, oddQP38N22, oddQP38N23, oddQP38N24,
    oddQP38N25, oddQP38N26, oddQP38N27, oddQP38N28, oddQP38N29,
    oddQP38N30, oddQP38N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
