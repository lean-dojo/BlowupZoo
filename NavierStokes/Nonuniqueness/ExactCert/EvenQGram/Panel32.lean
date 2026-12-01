/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P32G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P32G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P32G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P32G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `32`

## Motivation

What do the `32` nodes of panel `32` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP32` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP32`, `evenQPanelP32` (one example): the literal is `evenQPanelSum 32` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P32G0.lean` and `P32G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `32` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP32 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP32N0, evenQFlagP32N1, evenQFlagP32N2, evenQFlagP32N3,
    evenQFlagP32N4, evenQFlagP32N5, evenQFlagP32N6, evenQFlagP32N7,
    evenQFlagP32N8, evenQFlagP32N9, evenQFlagP32N10, evenQFlagP32N11,
    evenQFlagP32N12, evenQFlagP32N13, evenQFlagP32N14, evenQFlagP32N15,
    evenQFlagP32N16, evenQFlagP32N17, evenQFlagP32N18, evenQFlagP32N19,
    evenQFlagP32N20, evenQFlagP32N21, evenQFlagP32N22, evenQFlagP32N23,
    evenQFlagP32N24, evenQFlagP32N25, evenQFlagP32N26, evenQFlagP32N27,
    evenQFlagP32N28, evenQFlagP32N29, evenQFlagP32N30, evenQFlagP32N31]

/-- The pair rows of the `32` nodes of panel `32` with the node weights, plus the bias. -/
def evenQPanelLitP32 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 32 0 : ℤ) * pairsWide 342 evenQLitP32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 342 evenQLitP32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 342 evenQLitP32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 342 evenQLitP32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide 342 evenQLitP32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 342 evenQLitP32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 342 evenQLitP32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 342 evenQLitP32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide 342 evenQLitP32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 342 evenQLitP32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 342 evenQLitP32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 342 evenQLitP32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide 342 evenQLitP32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 342 evenQLitP32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 342 evenQLitP32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 342 evenQLitP32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide 342 evenQLitP32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 342 evenQLitP32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 342 evenQLitP32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 342 evenQLitP32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide 342 evenQLitP32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 342 evenQLitP32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 342 evenQLitP32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 342 evenQLitP32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide 342 evenQLitP32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide 342 evenQLitP32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide 342 evenQLitP32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide 342 evenQLitP32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide 342 evenQLitP32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide 342 evenQLitP32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide 342 evenQLitP32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide 342 evenQLitP32N31 +
      zBias 256 342))

/-- The literal of panel `32` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP32 : (evenQPanelLitP32 : ℤ) = evenQPanelSum 32 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP32N0, evenQP32N1, evenQP32N2, evenQP32N3, evenQP32N4,
    evenQP32N5, evenQP32N6, evenQP32N7, evenQP32N8, evenQP32N9,
    evenQP32N10, evenQP32N11, evenQP32N12, evenQP32N13, evenQP32N14,
    evenQP32N15, evenQP32N16, evenQP32N17, evenQP32N18, evenQP32N19,
    evenQP32N20, evenQP32N21, evenQP32N22, evenQP32N23, evenQP32N24,
    evenQP32N25, evenQP32N26, evenQP32N27, evenQP32N28, evenQP32N29,
    evenQP32N30, evenQP32N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
