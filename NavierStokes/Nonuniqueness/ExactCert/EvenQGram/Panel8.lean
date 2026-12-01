/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P8G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P8G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P8G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P8G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `8`

## Motivation

What do the `32` nodes of panel `8` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP8` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP8`, `evenQPanelP8` (one example): the literal is `evenQPanelSum 8` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P8G0.lean` and `P8G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `8` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP8 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP8N0, evenQFlagP8N1, evenQFlagP8N2, evenQFlagP8N3,
    evenQFlagP8N4, evenQFlagP8N5, evenQFlagP8N6, evenQFlagP8N7,
    evenQFlagP8N8, evenQFlagP8N9, evenQFlagP8N10, evenQFlagP8N11,
    evenQFlagP8N12, evenQFlagP8N13, evenQFlagP8N14, evenQFlagP8N15,
    evenQFlagP8N16, evenQFlagP8N17, evenQFlagP8N18, evenQFlagP8N19,
    evenQFlagP8N20, evenQFlagP8N21, evenQFlagP8N22, evenQFlagP8N23,
    evenQFlagP8N24, evenQFlagP8N25, evenQFlagP8N26, evenQFlagP8N27,
    evenQFlagP8N28, evenQFlagP8N29, evenQFlagP8N30, evenQFlagP8N31]

/-- The pair rows of the `32` nodes of panel `8` with the node weights, plus the bias. -/
def evenQPanelLitP8 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 8 0 : ℤ) * pairsWide 342 evenQLitP8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 342 evenQLitP8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 342 evenQLitP8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 342 evenQLitP8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 342 evenQLitP8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 342 evenQLitP8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 342 evenQLitP8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 342 evenQLitP8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 342 evenQLitP8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 342 evenQLitP8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 342 evenQLitP8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 342 evenQLitP8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 342 evenQLitP8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 342 evenQLitP8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 342 evenQLitP8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 342 evenQLitP8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 342 evenQLitP8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 342 evenQLitP8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 342 evenQLitP8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 342 evenQLitP8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 342 evenQLitP8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 342 evenQLitP8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 342 evenQLitP8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 342 evenQLitP8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 342 evenQLitP8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 342 evenQLitP8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 342 evenQLitP8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 342 evenQLitP8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 342 evenQLitP8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 342 evenQLitP8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 342 evenQLitP8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 342 evenQLitP8N31 +
      zBias 256 342))

/-- The literal of panel `8` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP8 : (evenQPanelLitP8 : ℤ) = evenQPanelSum 8 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP8N0, evenQP8N1, evenQP8N2, evenQP8N3, evenQP8N4,
    evenQP8N5, evenQP8N6, evenQP8N7, evenQP8N8, evenQP8N9,
    evenQP8N10, evenQP8N11, evenQP8N12, evenQP8N13, evenQP8N14,
    evenQP8N15, evenQP8N16, evenQP8N17, evenQP8N18, evenQP8N19,
    evenQP8N20, evenQP8N21, evenQP8N22, evenQP8N23, evenQP8N24,
    evenQP8N25, evenQP8N26, evenQP8N27, evenQP8N28, evenQP8N29,
    evenQP8N30, evenQP8N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
