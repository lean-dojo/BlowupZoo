/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P34G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P34G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P34G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P34G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `34`

## Motivation

What do the `32` nodes of panel `34` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP34` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP34`, `evenQPanelP34` (one example): the literal is `evenQPanelSum 34` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P34G0.lean` and `P34G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `34` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP34 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP34N0, evenQFlagP34N1, evenQFlagP34N2, evenQFlagP34N3,
    evenQFlagP34N4, evenQFlagP34N5, evenQFlagP34N6, evenQFlagP34N7,
    evenQFlagP34N8, evenQFlagP34N9, evenQFlagP34N10, evenQFlagP34N11,
    evenQFlagP34N12, evenQFlagP34N13, evenQFlagP34N14, evenQFlagP34N15,
    evenQFlagP34N16, evenQFlagP34N17, evenQFlagP34N18, evenQFlagP34N19,
    evenQFlagP34N20, evenQFlagP34N21, evenQFlagP34N22, evenQFlagP34N23,
    evenQFlagP34N24, evenQFlagP34N25, evenQFlagP34N26, evenQFlagP34N27,
    evenQFlagP34N28, evenQFlagP34N29, evenQFlagP34N30, evenQFlagP34N31]

/-- The pair rows of the `32` nodes of panel `34` with the node weights, plus the bias. -/
def evenQPanelLitP34 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 34 0 : ℤ) * pairsWide 342 evenQLitP34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 342 evenQLitP34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 342 evenQLitP34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 342 evenQLitP34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide 342 evenQLitP34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 342 evenQLitP34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 342 evenQLitP34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 342 evenQLitP34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide 342 evenQLitP34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 342 evenQLitP34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 342 evenQLitP34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 342 evenQLitP34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide 342 evenQLitP34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 342 evenQLitP34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 342 evenQLitP34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 342 evenQLitP34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide 342 evenQLitP34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 342 evenQLitP34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 342 evenQLitP34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 342 evenQLitP34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide 342 evenQLitP34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 342 evenQLitP34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 342 evenQLitP34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 342 evenQLitP34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide 342 evenQLitP34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 342 evenQLitP34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 342 evenQLitP34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 342 evenQLitP34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide 342 evenQLitP34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 342 evenQLitP34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 342 evenQLitP34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 342 evenQLitP34N31 +
      zBias 256 342))

/-- The literal of panel `34` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP34 : (evenQPanelLitP34 : ℤ) = evenQPanelSum 34 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP34N0, evenQP34N1, evenQP34N2, evenQP34N3, evenQP34N4,
    evenQP34N5, evenQP34N6, evenQP34N7, evenQP34N8, evenQP34N9,
    evenQP34N10, evenQP34N11, evenQP34N12, evenQP34N13, evenQP34N14,
    evenQP34N15, evenQP34N16, evenQP34N17, evenQP34N18, evenQP34N19,
    evenQP34N20, evenQP34N21, evenQP34N22, evenQP34N23, evenQP34N24,
    evenQP34N25, evenQP34N26, evenQP34N27, evenQP34N28, evenQP34N29,
    evenQP34N30, evenQP34N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
