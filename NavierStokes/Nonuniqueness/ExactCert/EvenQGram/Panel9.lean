/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P9G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P9G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P9G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P9G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `9`

## Motivation

What do the `32` nodes of panel `9` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP9` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP9`, `evenQPanelP9` (one example): the literal is `evenQPanelSum 9` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P9G0.lean` and `P9G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `9` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP9 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 9 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP9N0, evenQFlagP9N1, evenQFlagP9N2, evenQFlagP9N3,
    evenQFlagP9N4, evenQFlagP9N5, evenQFlagP9N6, evenQFlagP9N7,
    evenQFlagP9N8, evenQFlagP9N9, evenQFlagP9N10, evenQFlagP9N11,
    evenQFlagP9N12, evenQFlagP9N13, evenQFlagP9N14, evenQFlagP9N15,
    evenQFlagP9N16, evenQFlagP9N17, evenQFlagP9N18, evenQFlagP9N19,
    evenQFlagP9N20, evenQFlagP9N21, evenQFlagP9N22, evenQFlagP9N23,
    evenQFlagP9N24, evenQFlagP9N25, evenQFlagP9N26, evenQFlagP9N27,
    evenQFlagP9N28, evenQFlagP9N29, evenQFlagP9N30, evenQFlagP9N31]

/-- The pair rows of the `32` nodes of panel `9` with the node weights, plus the bias. -/
def evenQPanelLitP9 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 9 0 : ℤ) * pairsWide 342 evenQLitP9N0 +
      (gramNodeWeight 9 1 : ℤ) * pairsWide 342 evenQLitP9N1 +
      (gramNodeWeight 9 2 : ℤ) * pairsWide 342 evenQLitP9N2 +
      (gramNodeWeight 9 3 : ℤ) * pairsWide 342 evenQLitP9N3 +
      (gramNodeWeight 9 4 : ℤ) * pairsWide 342 evenQLitP9N4 +
      (gramNodeWeight 9 5 : ℤ) * pairsWide 342 evenQLitP9N5 +
      (gramNodeWeight 9 6 : ℤ) * pairsWide 342 evenQLitP9N6 +
      (gramNodeWeight 9 7 : ℤ) * pairsWide 342 evenQLitP9N7 +
      (gramNodeWeight 9 8 : ℤ) * pairsWide 342 evenQLitP9N8 +
      (gramNodeWeight 9 9 : ℤ) * pairsWide 342 evenQLitP9N9 +
      (gramNodeWeight 9 10 : ℤ) * pairsWide 342 evenQLitP9N10 +
      (gramNodeWeight 9 11 : ℤ) * pairsWide 342 evenQLitP9N11 +
      (gramNodeWeight 9 12 : ℤ) * pairsWide 342 evenQLitP9N12 +
      (gramNodeWeight 9 13 : ℤ) * pairsWide 342 evenQLitP9N13 +
      (gramNodeWeight 9 14 : ℤ) * pairsWide 342 evenQLitP9N14 +
      (gramNodeWeight 9 15 : ℤ) * pairsWide 342 evenQLitP9N15 +
      (gramNodeWeight 9 16 : ℤ) * pairsWide 342 evenQLitP9N16 +
      (gramNodeWeight 9 17 : ℤ) * pairsWide 342 evenQLitP9N17 +
      (gramNodeWeight 9 18 : ℤ) * pairsWide 342 evenQLitP9N18 +
      (gramNodeWeight 9 19 : ℤ) * pairsWide 342 evenQLitP9N19 +
      (gramNodeWeight 9 20 : ℤ) * pairsWide 342 evenQLitP9N20 +
      (gramNodeWeight 9 21 : ℤ) * pairsWide 342 evenQLitP9N21 +
      (gramNodeWeight 9 22 : ℤ) * pairsWide 342 evenQLitP9N22 +
      (gramNodeWeight 9 23 : ℤ) * pairsWide 342 evenQLitP9N23 +
      (gramNodeWeight 9 24 : ℤ) * pairsWide 342 evenQLitP9N24 +
      (gramNodeWeight 9 25 : ℤ) * pairsWide 342 evenQLitP9N25 +
      (gramNodeWeight 9 26 : ℤ) * pairsWide 342 evenQLitP9N26 +
      (gramNodeWeight 9 27 : ℤ) * pairsWide 342 evenQLitP9N27 +
      (gramNodeWeight 9 28 : ℤ) * pairsWide 342 evenQLitP9N28 +
      (gramNodeWeight 9 29 : ℤ) * pairsWide 342 evenQLitP9N29 +
      (gramNodeWeight 9 30 : ℤ) * pairsWide 342 evenQLitP9N30 +
      (gramNodeWeight 9 31 : ℤ) * pairsWide 342 evenQLitP9N31 +
      zBias 256 342))

/-- The literal of panel `9` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP9 : (evenQPanelLitP9 : ℤ) = evenQPanelSum 9 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP9N0, evenQP9N1, evenQP9N2, evenQP9N3, evenQP9N4,
    evenQP9N5, evenQP9N6, evenQP9N7, evenQP9N8, evenQP9N9,
    evenQP9N10, evenQP9N11, evenQP9N12, evenQP9N13, evenQP9N14,
    evenQP9N15, evenQP9N16, evenQP9N17, evenQP9N18, evenQP9N19,
    evenQP9N20, evenQP9N21, evenQP9N22, evenQP9N23, evenQP9N24,
    evenQP9N25, evenQP9N26, evenQP9N27, evenQP9N28, evenQP9N29,
    evenQP9N30, evenQP9N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
