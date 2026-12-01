/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P24G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P24G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P24G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P24G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `24`

## Motivation

What do the `32` nodes of panel `24` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP24` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP24`, `evenQPanelP24` (one example): the literal is `evenQPanelSum 24` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P24G0.lean` and `P24G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `24` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP24 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP24N0, evenQFlagP24N1, evenQFlagP24N2, evenQFlagP24N3,
    evenQFlagP24N4, evenQFlagP24N5, evenQFlagP24N6, evenQFlagP24N7,
    evenQFlagP24N8, evenQFlagP24N9, evenQFlagP24N10, evenQFlagP24N11,
    evenQFlagP24N12, evenQFlagP24N13, evenQFlagP24N14, evenQFlagP24N15,
    evenQFlagP24N16, evenQFlagP24N17, evenQFlagP24N18, evenQFlagP24N19,
    evenQFlagP24N20, evenQFlagP24N21, evenQFlagP24N22, evenQFlagP24N23,
    evenQFlagP24N24, evenQFlagP24N25, evenQFlagP24N26, evenQFlagP24N27,
    evenQFlagP24N28, evenQFlagP24N29, evenQFlagP24N30, evenQFlagP24N31]

/-- The pair rows of the `32` nodes of panel `24` with the node weights, plus the bias. -/
def evenQPanelLitP24 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 24 0 : ℤ) * pairsWide 342 evenQLitP24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 342 evenQLitP24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 342 evenQLitP24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 342 evenQLitP24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide 342 evenQLitP24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 342 evenQLitP24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 342 evenQLitP24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 342 evenQLitP24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide 342 evenQLitP24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 342 evenQLitP24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 342 evenQLitP24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 342 evenQLitP24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide 342 evenQLitP24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 342 evenQLitP24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 342 evenQLitP24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 342 evenQLitP24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide 342 evenQLitP24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 342 evenQLitP24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 342 evenQLitP24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 342 evenQLitP24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide 342 evenQLitP24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 342 evenQLitP24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 342 evenQLitP24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 342 evenQLitP24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide 342 evenQLitP24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 342 evenQLitP24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 342 evenQLitP24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 342 evenQLitP24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide 342 evenQLitP24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 342 evenQLitP24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 342 evenQLitP24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 342 evenQLitP24N31 +
      zBias 256 342))

/-- The literal of panel `24` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP24 : (evenQPanelLitP24 : ℤ) = evenQPanelSum 24 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP24N0, evenQP24N1, evenQP24N2, evenQP24N3, evenQP24N4,
    evenQP24N5, evenQP24N6, evenQP24N7, evenQP24N8, evenQP24N9,
    evenQP24N10, evenQP24N11, evenQP24N12, evenQP24N13, evenQP24N14,
    evenQP24N15, evenQP24N16, evenQP24N17, evenQP24N18, evenQP24N19,
    evenQP24N20, evenQP24N21, evenQP24N22, evenQP24N23, evenQP24N24,
    evenQP24N25, evenQP24N26, evenQP24N27, evenQP24N28, evenQP24N29,
    evenQP24N30, evenQP24N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
