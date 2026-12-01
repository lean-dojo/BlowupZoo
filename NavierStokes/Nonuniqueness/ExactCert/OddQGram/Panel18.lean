/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P18G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P18G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P18G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P18G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `18`

## Motivation

What do the `32` nodes of panel `18` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP18` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP18`, `oddQPanelP18` (one example): the literal is `oddQPanelSum 18` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P18G0.lean` and `P18G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `18` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP18 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP18N0, oddQFlagP18N1, oddQFlagP18N2, oddQFlagP18N3,
    oddQFlagP18N4, oddQFlagP18N5, oddQFlagP18N6, oddQFlagP18N7,
    oddQFlagP18N8, oddQFlagP18N9, oddQFlagP18N10, oddQFlagP18N11,
    oddQFlagP18N12, oddQFlagP18N13, oddQFlagP18N14, oddQFlagP18N15,
    oddQFlagP18N16, oddQFlagP18N17, oddQFlagP18N18, oddQFlagP18N19,
    oddQFlagP18N20, oddQFlagP18N21, oddQFlagP18N22, oddQFlagP18N23,
    oddQFlagP18N24, oddQFlagP18N25, oddQFlagP18N26, oddQFlagP18N27,
    oddQFlagP18N28, oddQFlagP18N29, oddQFlagP18N30, oddQFlagP18N31]

/-- The pair rows of the `32` nodes of panel `18` with the node weights, plus the bias. -/
def oddQPanelLitP18 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 18 0 : ℤ) * pairsWide 650 oddQLitP18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 650 oddQLitP18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 650 oddQLitP18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 650 oddQLitP18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide 650 oddQLitP18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 650 oddQLitP18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 650 oddQLitP18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 650 oddQLitP18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide 650 oddQLitP18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 650 oddQLitP18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 650 oddQLitP18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 650 oddQLitP18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide 650 oddQLitP18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 650 oddQLitP18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 650 oddQLitP18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 650 oddQLitP18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide 650 oddQLitP18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 650 oddQLitP18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 650 oddQLitP18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 650 oddQLitP18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide 650 oddQLitP18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 650 oddQLitP18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 650 oddQLitP18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 650 oddQLitP18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide 650 oddQLitP18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 650 oddQLitP18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 650 oddQLitP18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 650 oddQLitP18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide 650 oddQLitP18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 650 oddQLitP18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 650 oddQLitP18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 650 oddQLitP18N31 +
      zBias 256 650))

/-- The literal of panel `18` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP18 : (oddQPanelLitP18 : ℤ) = oddQPanelSum 18 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP18N0, oddQP18N1, oddQP18N2, oddQP18N3, oddQP18N4,
    oddQP18N5, oddQP18N6, oddQP18N7, oddQP18N8, oddQP18N9,
    oddQP18N10, oddQP18N11, oddQP18N12, oddQP18N13, oddQP18N14,
    oddQP18N15, oddQP18N16, oddQP18N17, oddQP18N18, oddQP18N19,
    oddQP18N20, oddQP18N21, oddQP18N22, oddQP18N23, oddQP18N24,
    oddQP18N25, oddQP18N26, oddQP18N27, oddQP18N28, oddQP18N29,
    oddQP18N30, oddQP18N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
