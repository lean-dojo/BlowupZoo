/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P5G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P5G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P5G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P5G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `5`

## Motivation

What do the `32` nodes of panel `5` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP5` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP5`, `evenQPanelP5` (one example): the literal is `evenQPanelSum 5` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P5G0.lean` and `P5G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `5` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP5 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP5N0, evenQFlagP5N1, evenQFlagP5N2, evenQFlagP5N3,
    evenQFlagP5N4, evenQFlagP5N5, evenQFlagP5N6, evenQFlagP5N7,
    evenQFlagP5N8, evenQFlagP5N9, evenQFlagP5N10, evenQFlagP5N11,
    evenQFlagP5N12, evenQFlagP5N13, evenQFlagP5N14, evenQFlagP5N15,
    evenQFlagP5N16, evenQFlagP5N17, evenQFlagP5N18, evenQFlagP5N19,
    evenQFlagP5N20, evenQFlagP5N21, evenQFlagP5N22, evenQFlagP5N23,
    evenQFlagP5N24, evenQFlagP5N25, evenQFlagP5N26, evenQFlagP5N27,
    evenQFlagP5N28, evenQFlagP5N29, evenQFlagP5N30, evenQFlagP5N31]

/-- The pair rows of the `32` nodes of panel `5` with the node weights, plus the bias. -/
def evenQPanelLitP5 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 5 0 : ℤ) * pairsWide 342 evenQLitP5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 342 evenQLitP5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 342 evenQLitP5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 342 evenQLitP5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide 342 evenQLitP5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 342 evenQLitP5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 342 evenQLitP5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 342 evenQLitP5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide 342 evenQLitP5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 342 evenQLitP5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 342 evenQLitP5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 342 evenQLitP5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide 342 evenQLitP5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 342 evenQLitP5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 342 evenQLitP5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 342 evenQLitP5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide 342 evenQLitP5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 342 evenQLitP5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 342 evenQLitP5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 342 evenQLitP5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide 342 evenQLitP5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 342 evenQLitP5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 342 evenQLitP5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 342 evenQLitP5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide 342 evenQLitP5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide 342 evenQLitP5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide 342 evenQLitP5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide 342 evenQLitP5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide 342 evenQLitP5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide 342 evenQLitP5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide 342 evenQLitP5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide 342 evenQLitP5N31 +
      zBias 256 342))

/-- The literal of panel `5` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP5 : (evenQPanelLitP5 : ℤ) = evenQPanelSum 5 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP5N0, evenQP5N1, evenQP5N2, evenQP5N3, evenQP5N4,
    evenQP5N5, evenQP5N6, evenQP5N7, evenQP5N8, evenQP5N9,
    evenQP5N10, evenQP5N11, evenQP5N12, evenQP5N13, evenQP5N14,
    evenQP5N15, evenQP5N16, evenQP5N17, evenQP5N18, evenQP5N19,
    evenQP5N20, evenQP5N21, evenQP5N22, evenQP5N23, evenQP5N24,
    evenQP5N25, evenQP5N26, evenQP5N27, evenQP5N28, evenQP5N29,
    evenQP5N30, evenQP5N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
