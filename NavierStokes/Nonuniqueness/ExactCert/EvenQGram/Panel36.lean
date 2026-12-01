/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P36G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P36G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P36G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P36G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `36`

## Motivation

What do the `32` nodes of panel `36` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP36` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP36`, `evenQPanelP36` (one example): the literal is `evenQPanelSum 36` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P36G0.lean` and `P36G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `36` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP36 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP36N0, evenQFlagP36N1, evenQFlagP36N2, evenQFlagP36N3,
    evenQFlagP36N4, evenQFlagP36N5, evenQFlagP36N6, evenQFlagP36N7,
    evenQFlagP36N8, evenQFlagP36N9, evenQFlagP36N10, evenQFlagP36N11,
    evenQFlagP36N12, evenQFlagP36N13, evenQFlagP36N14, evenQFlagP36N15,
    evenQFlagP36N16, evenQFlagP36N17, evenQFlagP36N18, evenQFlagP36N19,
    evenQFlagP36N20, evenQFlagP36N21, evenQFlagP36N22, evenQFlagP36N23,
    evenQFlagP36N24, evenQFlagP36N25, evenQFlagP36N26, evenQFlagP36N27,
    evenQFlagP36N28, evenQFlagP36N29, evenQFlagP36N30, evenQFlagP36N31]

/-- The pair rows of the `32` nodes of panel `36` with the node weights, plus the bias. -/
def evenQPanelLitP36 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 36 0 : ℤ) * pairsWide 342 evenQLitP36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 342 evenQLitP36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 342 evenQLitP36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 342 evenQLitP36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide 342 evenQLitP36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 342 evenQLitP36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 342 evenQLitP36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 342 evenQLitP36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide 342 evenQLitP36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 342 evenQLitP36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 342 evenQLitP36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 342 evenQLitP36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide 342 evenQLitP36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 342 evenQLitP36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 342 evenQLitP36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 342 evenQLitP36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide 342 evenQLitP36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 342 evenQLitP36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 342 evenQLitP36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 342 evenQLitP36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide 342 evenQLitP36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 342 evenQLitP36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 342 evenQLitP36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 342 evenQLitP36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide 342 evenQLitP36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 342 evenQLitP36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 342 evenQLitP36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 342 evenQLitP36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide 342 evenQLitP36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 342 evenQLitP36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 342 evenQLitP36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 342 evenQLitP36N31 +
      zBias 256 342))

/-- The literal of panel `36` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP36 : (evenQPanelLitP36 : ℤ) = evenQPanelSum 36 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP36N0, evenQP36N1, evenQP36N2, evenQP36N3, evenQP36N4,
    evenQP36N5, evenQP36N6, evenQP36N7, evenQP36N8, evenQP36N9,
    evenQP36N10, evenQP36N11, evenQP36N12, evenQP36N13, evenQP36N14,
    evenQP36N15, evenQP36N16, evenQP36N17, evenQP36N18, evenQP36N19,
    evenQP36N20, evenQP36N21, evenQP36N22, evenQP36N23, evenQP36N24,
    evenQP36N25, evenQP36N26, evenQP36N27, evenQP36N28, evenQP36N29,
    evenQP36N30, evenQP36N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
