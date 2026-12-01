/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P13G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P13G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P13G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P13G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `13`

## Motivation

What do the `32` nodes of panel `13` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP13` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP13`, `evenQPanelP13` (one example): the literal is `evenQPanelSum 13` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P13G0.lean` and `P13G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `13` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP13 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP13N0, evenQFlagP13N1, evenQFlagP13N2, evenQFlagP13N3,
    evenQFlagP13N4, evenQFlagP13N5, evenQFlagP13N6, evenQFlagP13N7,
    evenQFlagP13N8, evenQFlagP13N9, evenQFlagP13N10, evenQFlagP13N11,
    evenQFlagP13N12, evenQFlagP13N13, evenQFlagP13N14, evenQFlagP13N15,
    evenQFlagP13N16, evenQFlagP13N17, evenQFlagP13N18, evenQFlagP13N19,
    evenQFlagP13N20, evenQFlagP13N21, evenQFlagP13N22, evenQFlagP13N23,
    evenQFlagP13N24, evenQFlagP13N25, evenQFlagP13N26, evenQFlagP13N27,
    evenQFlagP13N28, evenQFlagP13N29, evenQFlagP13N30, evenQFlagP13N31]

/-- The pair rows of the `32` nodes of panel `13` with the node weights, plus the bias. -/
def evenQPanelLitP13 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 13 0 : ℤ) * pairsWide 342 evenQLitP13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide 342 evenQLitP13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide 342 evenQLitP13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide 342 evenQLitP13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide 342 evenQLitP13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide 342 evenQLitP13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide 342 evenQLitP13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide 342 evenQLitP13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide 342 evenQLitP13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide 342 evenQLitP13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide 342 evenQLitP13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide 342 evenQLitP13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide 342 evenQLitP13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide 342 evenQLitP13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide 342 evenQLitP13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide 342 evenQLitP13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide 342 evenQLitP13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 342 evenQLitP13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 342 evenQLitP13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 342 evenQLitP13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide 342 evenQLitP13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 342 evenQLitP13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 342 evenQLitP13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 342 evenQLitP13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide 342 evenQLitP13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 342 evenQLitP13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 342 evenQLitP13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 342 evenQLitP13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide 342 evenQLitP13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 342 evenQLitP13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 342 evenQLitP13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 342 evenQLitP13N31 +
      zBias 256 342))

/-- The literal of panel `13` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP13 : (evenQPanelLitP13 : ℤ) = evenQPanelSum 13 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP13N0, evenQP13N1, evenQP13N2, evenQP13N3, evenQP13N4,
    evenQP13N5, evenQP13N6, evenQP13N7, evenQP13N8, evenQP13N9,
    evenQP13N10, evenQP13N11, evenQP13N12, evenQP13N13, evenQP13N14,
    evenQP13N15, evenQP13N16, evenQP13N17, evenQP13N18, evenQP13N19,
    evenQP13N20, evenQP13N21, evenQP13N22, evenQP13N23, evenQP13N24,
    evenQP13N25, evenQP13N26, evenQP13N27, evenQP13N28, evenQP13N29,
    evenQP13N30, evenQP13N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
