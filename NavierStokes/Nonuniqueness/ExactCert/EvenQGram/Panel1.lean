/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P1G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P1G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P1G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P1G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `1`

## Motivation

What do the `32` nodes of panel `1` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP1` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP1`, `evenQPanelP1` (one example): the literal is `evenQPanelSum 1` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P1G0.lean` and `P1G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `1` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP1 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP1N0, evenQFlagP1N1, evenQFlagP1N2, evenQFlagP1N3,
    evenQFlagP1N4, evenQFlagP1N5, evenQFlagP1N6, evenQFlagP1N7,
    evenQFlagP1N8, evenQFlagP1N9, evenQFlagP1N10, evenQFlagP1N11,
    evenQFlagP1N12, evenQFlagP1N13, evenQFlagP1N14, evenQFlagP1N15,
    evenQFlagP1N16, evenQFlagP1N17, evenQFlagP1N18, evenQFlagP1N19,
    evenQFlagP1N20, evenQFlagP1N21, evenQFlagP1N22, evenQFlagP1N23,
    evenQFlagP1N24, evenQFlagP1N25, evenQFlagP1N26, evenQFlagP1N27,
    evenQFlagP1N28, evenQFlagP1N29, evenQFlagP1N30, evenQFlagP1N31]

/-- The pair rows of the `32` nodes of panel `1` with the node weights, plus the bias. -/
def evenQPanelLitP1 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 1 0 : ℤ) * pairsWide 342 evenQLitP1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 342 evenQLitP1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 342 evenQLitP1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 342 evenQLitP1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide 342 evenQLitP1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 342 evenQLitP1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 342 evenQLitP1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 342 evenQLitP1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide 342 evenQLitP1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 342 evenQLitP1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 342 evenQLitP1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 342 evenQLitP1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide 342 evenQLitP1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 342 evenQLitP1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 342 evenQLitP1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 342 evenQLitP1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide 342 evenQLitP1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 342 evenQLitP1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 342 evenQLitP1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 342 evenQLitP1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide 342 evenQLitP1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 342 evenQLitP1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 342 evenQLitP1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 342 evenQLitP1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide 342 evenQLitP1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide 342 evenQLitP1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide 342 evenQLitP1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide 342 evenQLitP1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide 342 evenQLitP1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide 342 evenQLitP1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide 342 evenQLitP1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide 342 evenQLitP1N31 +
      zBias 256 342))

/-- The literal of panel `1` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP1 : (evenQPanelLitP1 : ℤ) = evenQPanelSum 1 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP1N0, evenQP1N1, evenQP1N2, evenQP1N3, evenQP1N4,
    evenQP1N5, evenQP1N6, evenQP1N7, evenQP1N8, evenQP1N9,
    evenQP1N10, evenQP1N11, evenQP1N12, evenQP1N13, evenQP1N14,
    evenQP1N15, evenQP1N16, evenQP1N17, evenQP1N18, evenQP1N19,
    evenQP1N20, evenQP1N21, evenQP1N22, evenQP1N23, evenQP1N24,
    evenQP1N25, evenQP1N26, evenQP1N27, evenQP1N28, evenQP1N29,
    evenQP1N30, evenQP1N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
