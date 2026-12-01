/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P16G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P16G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P16G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P16G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `16`

## Motivation

What do the `32` nodes of panel `16` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP16` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP16`, `evenQPanelP16` (one example): the literal is `evenQPanelSum 16` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P16G0.lean` and `P16G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `16` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP16 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP16N0, evenQFlagP16N1, evenQFlagP16N2, evenQFlagP16N3,
    evenQFlagP16N4, evenQFlagP16N5, evenQFlagP16N6, evenQFlagP16N7,
    evenQFlagP16N8, evenQFlagP16N9, evenQFlagP16N10, evenQFlagP16N11,
    evenQFlagP16N12, evenQFlagP16N13, evenQFlagP16N14, evenQFlagP16N15,
    evenQFlagP16N16, evenQFlagP16N17, evenQFlagP16N18, evenQFlagP16N19,
    evenQFlagP16N20, evenQFlagP16N21, evenQFlagP16N22, evenQFlagP16N23,
    evenQFlagP16N24, evenQFlagP16N25, evenQFlagP16N26, evenQFlagP16N27,
    evenQFlagP16N28, evenQFlagP16N29, evenQFlagP16N30, evenQFlagP16N31]

/-- The pair rows of the `32` nodes of panel `16` with the node weights, plus the bias. -/
def evenQPanelLitP16 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 16 0 : ℤ) * pairsWide 342 evenQLitP16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 342 evenQLitP16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 342 evenQLitP16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 342 evenQLitP16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide 342 evenQLitP16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 342 evenQLitP16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 342 evenQLitP16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 342 evenQLitP16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide 342 evenQLitP16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 342 evenQLitP16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 342 evenQLitP16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 342 evenQLitP16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide 342 evenQLitP16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 342 evenQLitP16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 342 evenQLitP16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 342 evenQLitP16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide 342 evenQLitP16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 342 evenQLitP16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 342 evenQLitP16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 342 evenQLitP16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide 342 evenQLitP16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 342 evenQLitP16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 342 evenQLitP16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 342 evenQLitP16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide 342 evenQLitP16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 342 evenQLitP16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 342 evenQLitP16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 342 evenQLitP16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide 342 evenQLitP16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 342 evenQLitP16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 342 evenQLitP16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 342 evenQLitP16N31 +
      zBias 256 342))

/-- The literal of panel `16` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP16 : (evenQPanelLitP16 : ℤ) = evenQPanelSum 16 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP16N0, evenQP16N1, evenQP16N2, evenQP16N3, evenQP16N4,
    evenQP16N5, evenQP16N6, evenQP16N7, evenQP16N8, evenQP16N9,
    evenQP16N10, evenQP16N11, evenQP16N12, evenQP16N13, evenQP16N14,
    evenQP16N15, evenQP16N16, evenQP16N17, evenQP16N18, evenQP16N19,
    evenQP16N20, evenQP16N21, evenQP16N22, evenQP16N23, evenQP16N24,
    evenQP16N25, evenQP16N26, evenQP16N27, evenQP16N28, evenQP16N29,
    evenQP16N30, evenQP16N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
