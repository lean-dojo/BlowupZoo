/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P3G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P3G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P3G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P3G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `3`

## Motivation

What do the `32` nodes of panel `3` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP3` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP3`, `evenQPanelP3` (one example): the literal is `evenQPanelSum 3` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P3G0.lean` and `P3G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `3` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP3 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 3 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP3N0, evenQFlagP3N1, evenQFlagP3N2, evenQFlagP3N3,
    evenQFlagP3N4, evenQFlagP3N5, evenQFlagP3N6, evenQFlagP3N7,
    evenQFlagP3N8, evenQFlagP3N9, evenQFlagP3N10, evenQFlagP3N11,
    evenQFlagP3N12, evenQFlagP3N13, evenQFlagP3N14, evenQFlagP3N15,
    evenQFlagP3N16, evenQFlagP3N17, evenQFlagP3N18, evenQFlagP3N19,
    evenQFlagP3N20, evenQFlagP3N21, evenQFlagP3N22, evenQFlagP3N23,
    evenQFlagP3N24, evenQFlagP3N25, evenQFlagP3N26, evenQFlagP3N27,
    evenQFlagP3N28, evenQFlagP3N29, evenQFlagP3N30, evenQFlagP3N31]

/-- The pair rows of the `32` nodes of panel `3` with the node weights, plus the bias. -/
def evenQPanelLitP3 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 3 0 : ℤ) * pairsWide 342 evenQLitP3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 342 evenQLitP3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 342 evenQLitP3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 342 evenQLitP3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide 342 evenQLitP3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 342 evenQLitP3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 342 evenQLitP3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 342 evenQLitP3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide 342 evenQLitP3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 342 evenQLitP3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 342 evenQLitP3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 342 evenQLitP3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide 342 evenQLitP3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 342 evenQLitP3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 342 evenQLitP3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 342 evenQLitP3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide 342 evenQLitP3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 342 evenQLitP3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 342 evenQLitP3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 342 evenQLitP3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide 342 evenQLitP3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 342 evenQLitP3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 342 evenQLitP3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 342 evenQLitP3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide 342 evenQLitP3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide 342 evenQLitP3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide 342 evenQLitP3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide 342 evenQLitP3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide 342 evenQLitP3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide 342 evenQLitP3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide 342 evenQLitP3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide 342 evenQLitP3N31 +
      zBias 256 342))

/-- The literal of panel `3` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP3 : (evenQPanelLitP3 : ℤ) = evenQPanelSum 3 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP3N0, evenQP3N1, evenQP3N2, evenQP3N3, evenQP3N4,
    evenQP3N5, evenQP3N6, evenQP3N7, evenQP3N8, evenQP3N9,
    evenQP3N10, evenQP3N11, evenQP3N12, evenQP3N13, evenQP3N14,
    evenQP3N15, evenQP3N16, evenQP3N17, evenQP3N18, evenQP3N19,
    evenQP3N20, evenQP3N21, evenQP3N22, evenQP3N23, evenQP3N24,
    evenQP3N25, evenQP3N26, evenQP3N27, evenQP3N28, evenQP3N29,
    evenQP3N30, evenQP3N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
