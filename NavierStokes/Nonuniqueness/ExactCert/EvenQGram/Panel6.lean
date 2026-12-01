/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P6G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P6G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P6G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P6G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `6`

## Motivation

What do the `32` nodes of panel `6` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP6` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP6`, `evenQPanelP6` (one example): the literal is `evenQPanelSum 6` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P6G0.lean` and `P6G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `6` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP6 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP6N0, evenQFlagP6N1, evenQFlagP6N2, evenQFlagP6N3,
    evenQFlagP6N4, evenQFlagP6N5, evenQFlagP6N6, evenQFlagP6N7,
    evenQFlagP6N8, evenQFlagP6N9, evenQFlagP6N10, evenQFlagP6N11,
    evenQFlagP6N12, evenQFlagP6N13, evenQFlagP6N14, evenQFlagP6N15,
    evenQFlagP6N16, evenQFlagP6N17, evenQFlagP6N18, evenQFlagP6N19,
    evenQFlagP6N20, evenQFlagP6N21, evenQFlagP6N22, evenQFlagP6N23,
    evenQFlagP6N24, evenQFlagP6N25, evenQFlagP6N26, evenQFlagP6N27,
    evenQFlagP6N28, evenQFlagP6N29, evenQFlagP6N30, evenQFlagP6N31]

/-- The pair rows of the `32` nodes of panel `6` with the node weights, plus the bias. -/
def evenQPanelLitP6 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 6 0 : ℤ) * pairsWide 342 evenQLitP6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 342 evenQLitP6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 342 evenQLitP6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 342 evenQLitP6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide 342 evenQLitP6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 342 evenQLitP6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 342 evenQLitP6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 342 evenQLitP6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide 342 evenQLitP6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 342 evenQLitP6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 342 evenQLitP6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 342 evenQLitP6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide 342 evenQLitP6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 342 evenQLitP6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 342 evenQLitP6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 342 evenQLitP6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide 342 evenQLitP6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 342 evenQLitP6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 342 evenQLitP6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 342 evenQLitP6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide 342 evenQLitP6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 342 evenQLitP6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 342 evenQLitP6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 342 evenQLitP6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide 342 evenQLitP6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide 342 evenQLitP6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide 342 evenQLitP6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide 342 evenQLitP6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide 342 evenQLitP6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide 342 evenQLitP6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide 342 evenQLitP6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide 342 evenQLitP6N31 +
      zBias 256 342))

/-- The literal of panel `6` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP6 : (evenQPanelLitP6 : ℤ) = evenQPanelSum 6 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP6N0, evenQP6N1, evenQP6N2, evenQP6N3, evenQP6N4,
    evenQP6N5, evenQP6N6, evenQP6N7, evenQP6N8, evenQP6N9,
    evenQP6N10, evenQP6N11, evenQP6N12, evenQP6N13, evenQP6N14,
    evenQP6N15, evenQP6N16, evenQP6N17, evenQP6N18, evenQP6N19,
    evenQP6N20, evenQP6N21, evenQP6N22, evenQP6N23, evenQP6N24,
    evenQP6N25, evenQP6N26, evenQP6N27, evenQP6N28, evenQP6N29,
    evenQP6N30, evenQP6N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
