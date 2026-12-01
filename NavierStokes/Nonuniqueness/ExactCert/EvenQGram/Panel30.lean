/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P30G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P30G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P30G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P30G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `30`

## Motivation

What do the `32` nodes of panel `30` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP30` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP30`, `evenQPanelP30` (one example): the literal is `evenQPanelSum 30` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P30G0.lean` and `P30G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `30` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP30 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP30N0, evenQFlagP30N1, evenQFlagP30N2, evenQFlagP30N3,
    evenQFlagP30N4, evenQFlagP30N5, evenQFlagP30N6, evenQFlagP30N7,
    evenQFlagP30N8, evenQFlagP30N9, evenQFlagP30N10, evenQFlagP30N11,
    evenQFlagP30N12, evenQFlagP30N13, evenQFlagP30N14, evenQFlagP30N15,
    evenQFlagP30N16, evenQFlagP30N17, evenQFlagP30N18, evenQFlagP30N19,
    evenQFlagP30N20, evenQFlagP30N21, evenQFlagP30N22, evenQFlagP30N23,
    evenQFlagP30N24, evenQFlagP30N25, evenQFlagP30N26, evenQFlagP30N27,
    evenQFlagP30N28, evenQFlagP30N29, evenQFlagP30N30, evenQFlagP30N31]

/-- The pair rows of the `32` nodes of panel `30` with the node weights, plus the bias. -/
def evenQPanelLitP30 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 30 0 : ℤ) * pairsWide 342 evenQLitP30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 342 evenQLitP30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 342 evenQLitP30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 342 evenQLitP30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide 342 evenQLitP30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 342 evenQLitP30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 342 evenQLitP30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 342 evenQLitP30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide 342 evenQLitP30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 342 evenQLitP30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 342 evenQLitP30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 342 evenQLitP30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide 342 evenQLitP30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 342 evenQLitP30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 342 evenQLitP30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 342 evenQLitP30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide 342 evenQLitP30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 342 evenQLitP30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 342 evenQLitP30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 342 evenQLitP30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide 342 evenQLitP30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 342 evenQLitP30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 342 evenQLitP30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 342 evenQLitP30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide 342 evenQLitP30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 342 evenQLitP30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 342 evenQLitP30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 342 evenQLitP30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide 342 evenQLitP30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 342 evenQLitP30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 342 evenQLitP30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 342 evenQLitP30N31 +
      zBias 256 342))

/-- The literal of panel `30` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP30 : (evenQPanelLitP30 : ℤ) = evenQPanelSum 30 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP30N0, evenQP30N1, evenQP30N2, evenQP30N3, evenQP30N4,
    evenQP30N5, evenQP30N6, evenQP30N7, evenQP30N8, evenQP30N9,
    evenQP30N10, evenQP30N11, evenQP30N12, evenQP30N13, evenQP30N14,
    evenQP30N15, evenQP30N16, evenQP30N17, evenQP30N18, evenQP30N19,
    evenQP30N20, evenQP30N21, evenQP30N22, evenQP30N23, evenQP30N24,
    evenQP30N25, evenQP30N26, evenQP30N27, evenQP30N28, evenQP30N29,
    evenQP30N30, evenQP30N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
