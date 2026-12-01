/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P35G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P35G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P35G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P35G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `35`

## Motivation

What do the `32` nodes of panel `35` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP35` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP35`, `evenQPanelP35` (one example): the literal is `evenQPanelSum 35` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P35G0.lean` and `P35G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `35` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP35 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP35N0, evenQFlagP35N1, evenQFlagP35N2, evenQFlagP35N3,
    evenQFlagP35N4, evenQFlagP35N5, evenQFlagP35N6, evenQFlagP35N7,
    evenQFlagP35N8, evenQFlagP35N9, evenQFlagP35N10, evenQFlagP35N11,
    evenQFlagP35N12, evenQFlagP35N13, evenQFlagP35N14, evenQFlagP35N15,
    evenQFlagP35N16, evenQFlagP35N17, evenQFlagP35N18, evenQFlagP35N19,
    evenQFlagP35N20, evenQFlagP35N21, evenQFlagP35N22, evenQFlagP35N23,
    evenQFlagP35N24, evenQFlagP35N25, evenQFlagP35N26, evenQFlagP35N27,
    evenQFlagP35N28, evenQFlagP35N29, evenQFlagP35N30, evenQFlagP35N31]

/-- The pair rows of the `32` nodes of panel `35` with the node weights, plus the bias. -/
def evenQPanelLitP35 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 35 0 : ℤ) * pairsWide 342 evenQLitP35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 342 evenQLitP35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 342 evenQLitP35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 342 evenQLitP35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide 342 evenQLitP35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 342 evenQLitP35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 342 evenQLitP35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 342 evenQLitP35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide 342 evenQLitP35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 342 evenQLitP35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 342 evenQLitP35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 342 evenQLitP35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide 342 evenQLitP35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 342 evenQLitP35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 342 evenQLitP35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 342 evenQLitP35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide 342 evenQLitP35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 342 evenQLitP35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 342 evenQLitP35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 342 evenQLitP35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide 342 evenQLitP35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 342 evenQLitP35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 342 evenQLitP35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 342 evenQLitP35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide 342 evenQLitP35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 342 evenQLitP35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 342 evenQLitP35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 342 evenQLitP35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide 342 evenQLitP35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 342 evenQLitP35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 342 evenQLitP35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 342 evenQLitP35N31 +
      zBias 256 342))

/-- The literal of panel `35` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP35 : (evenQPanelLitP35 : ℤ) = evenQPanelSum 35 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP35N0, evenQP35N1, evenQP35N2, evenQP35N3, evenQP35N4,
    evenQP35N5, evenQP35N6, evenQP35N7, evenQP35N8, evenQP35N9,
    evenQP35N10, evenQP35N11, evenQP35N12, evenQP35N13, evenQP35N14,
    evenQP35N15, evenQP35N16, evenQP35N17, evenQP35N18, evenQP35N19,
    evenQP35N20, evenQP35N21, evenQP35N22, evenQP35N23, evenQP35N24,
    evenQP35N25, evenQP35N26, evenQP35N27, evenQP35N28, evenQP35N29,
    evenQP35N30, evenQP35N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
