/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P20G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P20G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P20G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P20G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `20`

## Motivation

What do the `32` nodes of panel `20` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP20` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP20`, `evenQPanelP20` (one example): the literal is `evenQPanelSum 20` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P20G0.lean` and `P20G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `20` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP20 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP20N0, evenQFlagP20N1, evenQFlagP20N2, evenQFlagP20N3,
    evenQFlagP20N4, evenQFlagP20N5, evenQFlagP20N6, evenQFlagP20N7,
    evenQFlagP20N8, evenQFlagP20N9, evenQFlagP20N10, evenQFlagP20N11,
    evenQFlagP20N12, evenQFlagP20N13, evenQFlagP20N14, evenQFlagP20N15,
    evenQFlagP20N16, evenQFlagP20N17, evenQFlagP20N18, evenQFlagP20N19,
    evenQFlagP20N20, evenQFlagP20N21, evenQFlagP20N22, evenQFlagP20N23,
    evenQFlagP20N24, evenQFlagP20N25, evenQFlagP20N26, evenQFlagP20N27,
    evenQFlagP20N28, evenQFlagP20N29, evenQFlagP20N30, evenQFlagP20N31]

/-- The pair rows of the `32` nodes of panel `20` with the node weights, plus the bias. -/
def evenQPanelLitP20 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 20 0 : ℤ) * pairsWide 342 evenQLitP20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 342 evenQLitP20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 342 evenQLitP20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 342 evenQLitP20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide 342 evenQLitP20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 342 evenQLitP20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 342 evenQLitP20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 342 evenQLitP20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide 342 evenQLitP20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 342 evenQLitP20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 342 evenQLitP20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 342 evenQLitP20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide 342 evenQLitP20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 342 evenQLitP20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 342 evenQLitP20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 342 evenQLitP20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide 342 evenQLitP20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 342 evenQLitP20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 342 evenQLitP20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 342 evenQLitP20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide 342 evenQLitP20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 342 evenQLitP20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 342 evenQLitP20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 342 evenQLitP20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide 342 evenQLitP20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide 342 evenQLitP20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide 342 evenQLitP20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide 342 evenQLitP20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide 342 evenQLitP20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide 342 evenQLitP20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide 342 evenQLitP20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide 342 evenQLitP20N31 +
      zBias 256 342))

/-- The literal of panel `20` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP20 : (evenQPanelLitP20 : ℤ) = evenQPanelSum 20 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP20N0, evenQP20N1, evenQP20N2, evenQP20N3, evenQP20N4,
    evenQP20N5, evenQP20N6, evenQP20N7, evenQP20N8, evenQP20N9,
    evenQP20N10, evenQP20N11, evenQP20N12, evenQP20N13, evenQP20N14,
    evenQP20N15, evenQP20N16, evenQP20N17, evenQP20N18, evenQP20N19,
    evenQP20N20, evenQP20N21, evenQP20N22, evenQP20N23, evenQP20N24,
    evenQP20N25, evenQP20N26, evenQP20N27, evenQP20N28, evenQP20N29,
    evenQP20N30, evenQP20N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
