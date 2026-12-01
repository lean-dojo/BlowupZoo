/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P0G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P0G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P0G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P0G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `0`

## Motivation

What do the `32` nodes of panel `0` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP0` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP0`, `evenQPanelP0` (one example): the literal is `evenQPanelSum 0` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P0G0.lean` and `P0G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `0` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP0 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 0 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP0N0, evenQFlagP0N1, evenQFlagP0N2, evenQFlagP0N3,
    evenQFlagP0N4, evenQFlagP0N5, evenQFlagP0N6, evenQFlagP0N7,
    evenQFlagP0N8, evenQFlagP0N9, evenQFlagP0N10, evenQFlagP0N11,
    evenQFlagP0N12, evenQFlagP0N13, evenQFlagP0N14, evenQFlagP0N15,
    evenQFlagP0N16, evenQFlagP0N17, evenQFlagP0N18, evenQFlagP0N19,
    evenQFlagP0N20, evenQFlagP0N21, evenQFlagP0N22, evenQFlagP0N23,
    evenQFlagP0N24, evenQFlagP0N25, evenQFlagP0N26, evenQFlagP0N27,
    evenQFlagP0N28, evenQFlagP0N29, evenQFlagP0N30, evenQFlagP0N31]

/-- The pair rows of the `32` nodes of panel `0` with the node weights, plus the bias. -/
def evenQPanelLitP0 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 0 0 : ℤ) * pairsWide 342 evenQLitP0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 342 evenQLitP0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 342 evenQLitP0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 342 evenQLitP0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 342 evenQLitP0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 342 evenQLitP0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 342 evenQLitP0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 342 evenQLitP0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 342 evenQLitP0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 342 evenQLitP0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 342 evenQLitP0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 342 evenQLitP0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 342 evenQLitP0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 342 evenQLitP0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 342 evenQLitP0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 342 evenQLitP0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 342 evenQLitP0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 342 evenQLitP0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 342 evenQLitP0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 342 evenQLitP0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 342 evenQLitP0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 342 evenQLitP0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 342 evenQLitP0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 342 evenQLitP0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 342 evenQLitP0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 342 evenQLitP0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 342 evenQLitP0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 342 evenQLitP0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 342 evenQLitP0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 342 evenQLitP0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 342 evenQLitP0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 342 evenQLitP0N31 +
      zBias 256 342))

/-- The literal of panel `0` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP0 : (evenQPanelLitP0 : ℤ) = evenQPanelSum 0 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP0N0, evenQP0N1, evenQP0N2, evenQP0N3, evenQP0N4,
    evenQP0N5, evenQP0N6, evenQP0N7, evenQP0N8, evenQP0N9,
    evenQP0N10, evenQP0N11, evenQP0N12, evenQP0N13, evenQP0N14,
    evenQP0N15, evenQP0N16, evenQP0N17, evenQP0N18, evenQP0N19,
    evenQP0N20, evenQP0N21, evenQP0N22, evenQP0N23, evenQP0N24,
    evenQP0N25, evenQP0N26, evenQP0N27, evenQP0N28, evenQP0N29,
    evenQP0N30, evenQP0N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
