/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P39G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P39G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P39G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P39G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `39`

## Motivation

What do the `32` nodes of panel `39` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP39` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP39`, `evenQPanelP39` (one example): the literal is `evenQPanelSum 39` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P39G0.lean` and `P39G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `39` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP39 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP39N0, evenQFlagP39N1, evenQFlagP39N2, evenQFlagP39N3,
    evenQFlagP39N4, evenQFlagP39N5, evenQFlagP39N6, evenQFlagP39N7,
    evenQFlagP39N8, evenQFlagP39N9, evenQFlagP39N10, evenQFlagP39N11,
    evenQFlagP39N12, evenQFlagP39N13, evenQFlagP39N14, evenQFlagP39N15,
    evenQFlagP39N16, evenQFlagP39N17, evenQFlagP39N18, evenQFlagP39N19,
    evenQFlagP39N20, evenQFlagP39N21, evenQFlagP39N22, evenQFlagP39N23,
    evenQFlagP39N24, evenQFlagP39N25, evenQFlagP39N26, evenQFlagP39N27,
    evenQFlagP39N28, evenQFlagP39N29, evenQFlagP39N30, evenQFlagP39N31]

/-- The pair rows of the `32` nodes of panel `39` with the node weights, plus the bias. -/
def evenQPanelLitP39 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 39 0 : ℤ) * pairsWide 342 evenQLitP39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 342 evenQLitP39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 342 evenQLitP39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 342 evenQLitP39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide 342 evenQLitP39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 342 evenQLitP39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 342 evenQLitP39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 342 evenQLitP39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide 342 evenQLitP39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 342 evenQLitP39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 342 evenQLitP39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 342 evenQLitP39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide 342 evenQLitP39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 342 evenQLitP39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 342 evenQLitP39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 342 evenQLitP39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide 342 evenQLitP39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 342 evenQLitP39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 342 evenQLitP39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 342 evenQLitP39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide 342 evenQLitP39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 342 evenQLitP39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 342 evenQLitP39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 342 evenQLitP39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide 342 evenQLitP39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 342 evenQLitP39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 342 evenQLitP39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 342 evenQLitP39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide 342 evenQLitP39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 342 evenQLitP39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 342 evenQLitP39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 342 evenQLitP39N31 +
      zBias 256 342))

/-- The literal of panel `39` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP39 : (evenQPanelLitP39 : ℤ) = evenQPanelSum 39 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP39N0, evenQP39N1, evenQP39N2, evenQP39N3, evenQP39N4,
    evenQP39N5, evenQP39N6, evenQP39N7, evenQP39N8, evenQP39N9,
    evenQP39N10, evenQP39N11, evenQP39N12, evenQP39N13, evenQP39N14,
    evenQP39N15, evenQP39N16, evenQP39N17, evenQP39N18, evenQP39N19,
    evenQP39N20, evenQP39N21, evenQP39N22, evenQP39N23, evenQP39N24,
    evenQP39N25, evenQP39N26, evenQP39N27, evenQP39N28, evenQP39N29,
    evenQP39N30, evenQP39N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
