/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P33G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P33G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P33G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P33G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `33`

## Motivation

What do the `32` nodes of panel `33` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP33` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP33`, `evenQPanelP33` (one example): the literal is `evenQPanelSum 33` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P33G0.lean` and `P33G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `33` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP33 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP33N0, evenQFlagP33N1, evenQFlagP33N2, evenQFlagP33N3,
    evenQFlagP33N4, evenQFlagP33N5, evenQFlagP33N6, evenQFlagP33N7,
    evenQFlagP33N8, evenQFlagP33N9, evenQFlagP33N10, evenQFlagP33N11,
    evenQFlagP33N12, evenQFlagP33N13, evenQFlagP33N14, evenQFlagP33N15,
    evenQFlagP33N16, evenQFlagP33N17, evenQFlagP33N18, evenQFlagP33N19,
    evenQFlagP33N20, evenQFlagP33N21, evenQFlagP33N22, evenQFlagP33N23,
    evenQFlagP33N24, evenQFlagP33N25, evenQFlagP33N26, evenQFlagP33N27,
    evenQFlagP33N28, evenQFlagP33N29, evenQFlagP33N30, evenQFlagP33N31]

/-- The pair rows of the `32` nodes of panel `33` with the node weights, plus the bias. -/
def evenQPanelLitP33 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 33 0 : ℤ) * pairsWide 342 evenQLitP33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 342 evenQLitP33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 342 evenQLitP33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 342 evenQLitP33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide 342 evenQLitP33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 342 evenQLitP33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 342 evenQLitP33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 342 evenQLitP33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide 342 evenQLitP33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 342 evenQLitP33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 342 evenQLitP33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 342 evenQLitP33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide 342 evenQLitP33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 342 evenQLitP33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 342 evenQLitP33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 342 evenQLitP33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide 342 evenQLitP33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 342 evenQLitP33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 342 evenQLitP33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 342 evenQLitP33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide 342 evenQLitP33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 342 evenQLitP33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 342 evenQLitP33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 342 evenQLitP33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide 342 evenQLitP33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 342 evenQLitP33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 342 evenQLitP33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 342 evenQLitP33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide 342 evenQLitP33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 342 evenQLitP33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 342 evenQLitP33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 342 evenQLitP33N31 +
      zBias 256 342))

/-- The literal of panel `33` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP33 : (evenQPanelLitP33 : ℤ) = evenQPanelSum 33 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP33N0, evenQP33N1, evenQP33N2, evenQP33N3, evenQP33N4,
    evenQP33N5, evenQP33N6, evenQP33N7, evenQP33N8, evenQP33N9,
    evenQP33N10, evenQP33N11, evenQP33N12, evenQP33N13, evenQP33N14,
    evenQP33N15, evenQP33N16, evenQP33N17, evenQP33N18, evenQP33N19,
    evenQP33N20, evenQP33N21, evenQP33N22, evenQP33N23, evenQP33N24,
    evenQP33N25, evenQP33N26, evenQP33N27, evenQP33N28, evenQP33N29,
    evenQP33N30, evenQP33N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
