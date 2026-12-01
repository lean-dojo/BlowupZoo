/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P19G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P19G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P19G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P19G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `19`

## Motivation

What do the `32` nodes of panel `19` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP19` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP19`, `evenQPanelP19` (one example): the literal is `evenQPanelSum 19` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P19G0.lean` and `P19G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `19` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP19 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 19 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP19N0, evenQFlagP19N1, evenQFlagP19N2, evenQFlagP19N3,
    evenQFlagP19N4, evenQFlagP19N5, evenQFlagP19N6, evenQFlagP19N7,
    evenQFlagP19N8, evenQFlagP19N9, evenQFlagP19N10, evenQFlagP19N11,
    evenQFlagP19N12, evenQFlagP19N13, evenQFlagP19N14, evenQFlagP19N15,
    evenQFlagP19N16, evenQFlagP19N17, evenQFlagP19N18, evenQFlagP19N19,
    evenQFlagP19N20, evenQFlagP19N21, evenQFlagP19N22, evenQFlagP19N23,
    evenQFlagP19N24, evenQFlagP19N25, evenQFlagP19N26, evenQFlagP19N27,
    evenQFlagP19N28, evenQFlagP19N29, evenQFlagP19N30, evenQFlagP19N31]

/-- The pair rows of the `32` nodes of panel `19` with the node weights, plus the bias. -/
def evenQPanelLitP19 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 19 0 : ℤ) * pairsWide 342 evenQLitP19N0 +
      (gramNodeWeight 19 1 : ℤ) * pairsWide 342 evenQLitP19N1 +
      (gramNodeWeight 19 2 : ℤ) * pairsWide 342 evenQLitP19N2 +
      (gramNodeWeight 19 3 : ℤ) * pairsWide 342 evenQLitP19N3 +
      (gramNodeWeight 19 4 : ℤ) * pairsWide 342 evenQLitP19N4 +
      (gramNodeWeight 19 5 : ℤ) * pairsWide 342 evenQLitP19N5 +
      (gramNodeWeight 19 6 : ℤ) * pairsWide 342 evenQLitP19N6 +
      (gramNodeWeight 19 7 : ℤ) * pairsWide 342 evenQLitP19N7 +
      (gramNodeWeight 19 8 : ℤ) * pairsWide 342 evenQLitP19N8 +
      (gramNodeWeight 19 9 : ℤ) * pairsWide 342 evenQLitP19N9 +
      (gramNodeWeight 19 10 : ℤ) * pairsWide 342 evenQLitP19N10 +
      (gramNodeWeight 19 11 : ℤ) * pairsWide 342 evenQLitP19N11 +
      (gramNodeWeight 19 12 : ℤ) * pairsWide 342 evenQLitP19N12 +
      (gramNodeWeight 19 13 : ℤ) * pairsWide 342 evenQLitP19N13 +
      (gramNodeWeight 19 14 : ℤ) * pairsWide 342 evenQLitP19N14 +
      (gramNodeWeight 19 15 : ℤ) * pairsWide 342 evenQLitP19N15 +
      (gramNodeWeight 19 16 : ℤ) * pairsWide 342 evenQLitP19N16 +
      (gramNodeWeight 19 17 : ℤ) * pairsWide 342 evenQLitP19N17 +
      (gramNodeWeight 19 18 : ℤ) * pairsWide 342 evenQLitP19N18 +
      (gramNodeWeight 19 19 : ℤ) * pairsWide 342 evenQLitP19N19 +
      (gramNodeWeight 19 20 : ℤ) * pairsWide 342 evenQLitP19N20 +
      (gramNodeWeight 19 21 : ℤ) * pairsWide 342 evenQLitP19N21 +
      (gramNodeWeight 19 22 : ℤ) * pairsWide 342 evenQLitP19N22 +
      (gramNodeWeight 19 23 : ℤ) * pairsWide 342 evenQLitP19N23 +
      (gramNodeWeight 19 24 : ℤ) * pairsWide 342 evenQLitP19N24 +
      (gramNodeWeight 19 25 : ℤ) * pairsWide 342 evenQLitP19N25 +
      (gramNodeWeight 19 26 : ℤ) * pairsWide 342 evenQLitP19N26 +
      (gramNodeWeight 19 27 : ℤ) * pairsWide 342 evenQLitP19N27 +
      (gramNodeWeight 19 28 : ℤ) * pairsWide 342 evenQLitP19N28 +
      (gramNodeWeight 19 29 : ℤ) * pairsWide 342 evenQLitP19N29 +
      (gramNodeWeight 19 30 : ℤ) * pairsWide 342 evenQLitP19N30 +
      (gramNodeWeight 19 31 : ℤ) * pairsWide 342 evenQLitP19N31 +
      zBias 256 342))

/-- The literal of panel `19` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP19 : (evenQPanelLitP19 : ℤ) = evenQPanelSum 19 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP19N0, evenQP19N1, evenQP19N2, evenQP19N3, evenQP19N4,
    evenQP19N5, evenQP19N6, evenQP19N7, evenQP19N8, evenQP19N9,
    evenQP19N10, evenQP19N11, evenQP19N12, evenQP19N13, evenQP19N14,
    evenQP19N15, evenQP19N16, evenQP19N17, evenQP19N18, evenQP19N19,
    evenQP19N20, evenQP19N21, evenQP19N22, evenQP19N23, evenQP19N24,
    evenQP19N25, evenQP19N26, evenQP19N27, evenQP19N28, evenQP19N29,
    evenQP19N30, evenQP19N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
