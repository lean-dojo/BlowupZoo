/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P21G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P21G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P21G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P21G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `21`

## Motivation

What do the `32` nodes of panel `21` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP21` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP21`, `evenQPanelP21` (one example): the literal is `evenQPanelSum 21` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P21G0.lean` and `P21G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `21` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP21 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 21 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP21N0, evenQFlagP21N1, evenQFlagP21N2, evenQFlagP21N3,
    evenQFlagP21N4, evenQFlagP21N5, evenQFlagP21N6, evenQFlagP21N7,
    evenQFlagP21N8, evenQFlagP21N9, evenQFlagP21N10, evenQFlagP21N11,
    evenQFlagP21N12, evenQFlagP21N13, evenQFlagP21N14, evenQFlagP21N15,
    evenQFlagP21N16, evenQFlagP21N17, evenQFlagP21N18, evenQFlagP21N19,
    evenQFlagP21N20, evenQFlagP21N21, evenQFlagP21N22, evenQFlagP21N23,
    evenQFlagP21N24, evenQFlagP21N25, evenQFlagP21N26, evenQFlagP21N27,
    evenQFlagP21N28, evenQFlagP21N29, evenQFlagP21N30, evenQFlagP21N31]

/-- The pair rows of the `32` nodes of panel `21` with the node weights, plus the bias. -/
def evenQPanelLitP21 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 21 0 : ℤ) * pairsWide 342 evenQLitP21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 342 evenQLitP21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 342 evenQLitP21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 342 evenQLitP21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide 342 evenQLitP21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 342 evenQLitP21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 342 evenQLitP21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 342 evenQLitP21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide 342 evenQLitP21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 342 evenQLitP21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 342 evenQLitP21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 342 evenQLitP21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide 342 evenQLitP21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 342 evenQLitP21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 342 evenQLitP21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 342 evenQLitP21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide 342 evenQLitP21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 342 evenQLitP21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 342 evenQLitP21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 342 evenQLitP21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide 342 evenQLitP21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 342 evenQLitP21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 342 evenQLitP21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 342 evenQLitP21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide 342 evenQLitP21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide 342 evenQLitP21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide 342 evenQLitP21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide 342 evenQLitP21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide 342 evenQLitP21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide 342 evenQLitP21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide 342 evenQLitP21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide 342 evenQLitP21N31 +
      zBias 256 342))

/-- The literal of panel `21` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP21 : (evenQPanelLitP21 : ℤ) = evenQPanelSum 21 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP21N0, evenQP21N1, evenQP21N2, evenQP21N3, evenQP21N4,
    evenQP21N5, evenQP21N6, evenQP21N7, evenQP21N8, evenQP21N9,
    evenQP21N10, evenQP21N11, evenQP21N12, evenQP21N13, evenQP21N14,
    evenQP21N15, evenQP21N16, evenQP21N17, evenQP21N18, evenQP21N19,
    evenQP21N20, evenQP21N21, evenQP21N22, evenQP21N23, evenQP21N24,
    evenQP21N25, evenQP21N26, evenQP21N27, evenQP21N28, evenQP21N29,
    evenQP21N30, evenQP21N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
