/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P27G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P27G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P27G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P27G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `27`

## Motivation

What do the `32` nodes of panel `27` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP27` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP27`, `evenQPanelP27` (one example): the literal is `evenQPanelSum 27` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P27G0.lean` and `P27G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `27` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP27 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP27N0, evenQFlagP27N1, evenQFlagP27N2, evenQFlagP27N3,
    evenQFlagP27N4, evenQFlagP27N5, evenQFlagP27N6, evenQFlagP27N7,
    evenQFlagP27N8, evenQFlagP27N9, evenQFlagP27N10, evenQFlagP27N11,
    evenQFlagP27N12, evenQFlagP27N13, evenQFlagP27N14, evenQFlagP27N15,
    evenQFlagP27N16, evenQFlagP27N17, evenQFlagP27N18, evenQFlagP27N19,
    evenQFlagP27N20, evenQFlagP27N21, evenQFlagP27N22, evenQFlagP27N23,
    evenQFlagP27N24, evenQFlagP27N25, evenQFlagP27N26, evenQFlagP27N27,
    evenQFlagP27N28, evenQFlagP27N29, evenQFlagP27N30, evenQFlagP27N31]

/-- The pair rows of the `32` nodes of panel `27` with the node weights, plus the bias. -/
def evenQPanelLitP27 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 27 0 : ℤ) * pairsWide 342 evenQLitP27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 342 evenQLitP27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 342 evenQLitP27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 342 evenQLitP27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide 342 evenQLitP27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 342 evenQLitP27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 342 evenQLitP27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 342 evenQLitP27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide 342 evenQLitP27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 342 evenQLitP27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 342 evenQLitP27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 342 evenQLitP27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide 342 evenQLitP27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 342 evenQLitP27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 342 evenQLitP27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 342 evenQLitP27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide 342 evenQLitP27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 342 evenQLitP27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 342 evenQLitP27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 342 evenQLitP27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide 342 evenQLitP27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 342 evenQLitP27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 342 evenQLitP27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 342 evenQLitP27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide 342 evenQLitP27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide 342 evenQLitP27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide 342 evenQLitP27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide 342 evenQLitP27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide 342 evenQLitP27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide 342 evenQLitP27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide 342 evenQLitP27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide 342 evenQLitP27N31 +
      zBias 256 342))

/-- The literal of panel `27` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP27 : (evenQPanelLitP27 : ℤ) = evenQPanelSum 27 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP27N0, evenQP27N1, evenQP27N2, evenQP27N3, evenQP27N4,
    evenQP27N5, evenQP27N6, evenQP27N7, evenQP27N8, evenQP27N9,
    evenQP27N10, evenQP27N11, evenQP27N12, evenQP27N13, evenQP27N14,
    evenQP27N15, evenQP27N16, evenQP27N17, evenQP27N18, evenQP27N19,
    evenQP27N20, evenQP27N21, evenQP27N22, evenQP27N23, evenQP27N24,
    evenQP27N25, evenQP27N26, evenQP27N27, evenQP27N28, evenQP27N29,
    evenQP27N30, evenQP27N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
