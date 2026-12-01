/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P7G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P7G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P7G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P7G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `7`

## Motivation

What do the `32` nodes of panel `7` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP7` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP7`, `evenQPanelP7` (one example): the literal is `evenQPanelSum 7` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P7G0.lean` and `P7G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `7` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP7 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 7 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP7N0, evenQFlagP7N1, evenQFlagP7N2, evenQFlagP7N3,
    evenQFlagP7N4, evenQFlagP7N5, evenQFlagP7N6, evenQFlagP7N7,
    evenQFlagP7N8, evenQFlagP7N9, evenQFlagP7N10, evenQFlagP7N11,
    evenQFlagP7N12, evenQFlagP7N13, evenQFlagP7N14, evenQFlagP7N15,
    evenQFlagP7N16, evenQFlagP7N17, evenQFlagP7N18, evenQFlagP7N19,
    evenQFlagP7N20, evenQFlagP7N21, evenQFlagP7N22, evenQFlagP7N23,
    evenQFlagP7N24, evenQFlagP7N25, evenQFlagP7N26, evenQFlagP7N27,
    evenQFlagP7N28, evenQFlagP7N29, evenQFlagP7N30, evenQFlagP7N31]

/-- The pair rows of the `32` nodes of panel `7` with the node weights, plus the bias. -/
def evenQPanelLitP7 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 7 0 : ℤ) * pairsWide 342 evenQLitP7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 342 evenQLitP7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 342 evenQLitP7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 342 evenQLitP7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide 342 evenQLitP7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 342 evenQLitP7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 342 evenQLitP7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 342 evenQLitP7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide 342 evenQLitP7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide 342 evenQLitP7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide 342 evenQLitP7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide 342 evenQLitP7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide 342 evenQLitP7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide 342 evenQLitP7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide 342 evenQLitP7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide 342 evenQLitP7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide 342 evenQLitP7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 342 evenQLitP7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 342 evenQLitP7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 342 evenQLitP7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide 342 evenQLitP7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 342 evenQLitP7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 342 evenQLitP7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 342 evenQLitP7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide 342 evenQLitP7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 342 evenQLitP7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 342 evenQLitP7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 342 evenQLitP7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide 342 evenQLitP7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 342 evenQLitP7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 342 evenQLitP7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 342 evenQLitP7N31 +
      zBias 256 342))

/-- The literal of panel `7` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP7 : (evenQPanelLitP7 : ℤ) = evenQPanelSum 7 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP7N0, evenQP7N1, evenQP7N2, evenQP7N3, evenQP7N4,
    evenQP7N5, evenQP7N6, evenQP7N7, evenQP7N8, evenQP7N9,
    evenQP7N10, evenQP7N11, evenQP7N12, evenQP7N13, evenQP7N14,
    evenQP7N15, evenQP7N16, evenQP7N17, evenQP7N18, evenQP7N19,
    evenQP7N20, evenQP7N21, evenQP7N22, evenQP7N23, evenQP7N24,
    evenQP7N25, evenQP7N26, evenQP7N27, evenQP7N28, evenQP7N29,
    evenQP7N30, evenQP7N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
