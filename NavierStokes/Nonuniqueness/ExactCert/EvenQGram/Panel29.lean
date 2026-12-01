/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P29G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P29G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P29G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P29G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `29`

## Motivation

What do the `32` nodes of panel `29` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP29` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP29`, `evenQPanelP29` (one example): the literal is `evenQPanelSum 29` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P29G0.lean` and `P29G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `29` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP29 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP29N0, evenQFlagP29N1, evenQFlagP29N2, evenQFlagP29N3,
    evenQFlagP29N4, evenQFlagP29N5, evenQFlagP29N6, evenQFlagP29N7,
    evenQFlagP29N8, evenQFlagP29N9, evenQFlagP29N10, evenQFlagP29N11,
    evenQFlagP29N12, evenQFlagP29N13, evenQFlagP29N14, evenQFlagP29N15,
    evenQFlagP29N16, evenQFlagP29N17, evenQFlagP29N18, evenQFlagP29N19,
    evenQFlagP29N20, evenQFlagP29N21, evenQFlagP29N22, evenQFlagP29N23,
    evenQFlagP29N24, evenQFlagP29N25, evenQFlagP29N26, evenQFlagP29N27,
    evenQFlagP29N28, evenQFlagP29N29, evenQFlagP29N30, evenQFlagP29N31]

/-- The pair rows of the `32` nodes of panel `29` with the node weights, plus the bias. -/
def evenQPanelLitP29 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 29 0 : ℤ) * pairsWide 342 evenQLitP29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 342 evenQLitP29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 342 evenQLitP29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 342 evenQLitP29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide 342 evenQLitP29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 342 evenQLitP29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 342 evenQLitP29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 342 evenQLitP29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide 342 evenQLitP29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 342 evenQLitP29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 342 evenQLitP29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 342 evenQLitP29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide 342 evenQLitP29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 342 evenQLitP29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 342 evenQLitP29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 342 evenQLitP29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide 342 evenQLitP29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 342 evenQLitP29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 342 evenQLitP29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 342 evenQLitP29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide 342 evenQLitP29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 342 evenQLitP29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 342 evenQLitP29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 342 evenQLitP29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide 342 evenQLitP29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 342 evenQLitP29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 342 evenQLitP29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 342 evenQLitP29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide 342 evenQLitP29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 342 evenQLitP29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 342 evenQLitP29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 342 evenQLitP29N31 +
      zBias 256 342))

/-- The literal of panel `29` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP29 : (evenQPanelLitP29 : ℤ) = evenQPanelSum 29 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP29N0, evenQP29N1, evenQP29N2, evenQP29N3, evenQP29N4,
    evenQP29N5, evenQP29N6, evenQP29N7, evenQP29N8, evenQP29N9,
    evenQP29N10, evenQP29N11, evenQP29N12, evenQP29N13, evenQP29N14,
    evenQP29N15, evenQP29N16, evenQP29N17, evenQP29N18, evenQP29N19,
    evenQP29N20, evenQP29N21, evenQP29N22, evenQP29N23, evenQP29N24,
    evenQP29N25, evenQP29N26, evenQP29N27, evenQP29N28, evenQP29N29,
    evenQP29N30, evenQP29N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
