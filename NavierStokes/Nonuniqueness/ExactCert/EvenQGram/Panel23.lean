/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P23G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P23G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P23G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P23G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `23`

## Motivation

What do the `32` nodes of panel `23` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP23` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP23`, `evenQPanelP23` (one example): the literal is `evenQPanelSum 23` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P23G0.lean` and `P23G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `23` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP23 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 23 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP23N0, evenQFlagP23N1, evenQFlagP23N2, evenQFlagP23N3,
    evenQFlagP23N4, evenQFlagP23N5, evenQFlagP23N6, evenQFlagP23N7,
    evenQFlagP23N8, evenQFlagP23N9, evenQFlagP23N10, evenQFlagP23N11,
    evenQFlagP23N12, evenQFlagP23N13, evenQFlagP23N14, evenQFlagP23N15,
    evenQFlagP23N16, evenQFlagP23N17, evenQFlagP23N18, evenQFlagP23N19,
    evenQFlagP23N20, evenQFlagP23N21, evenQFlagP23N22, evenQFlagP23N23,
    evenQFlagP23N24, evenQFlagP23N25, evenQFlagP23N26, evenQFlagP23N27,
    evenQFlagP23N28, evenQFlagP23N29, evenQFlagP23N30, evenQFlagP23N31]

/-- The pair rows of the `32` nodes of panel `23` with the node weights, plus the bias. -/
def evenQPanelLitP23 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 23 0 : ℤ) * pairsWide 342 evenQLitP23N0 +
      (gramNodeWeight 23 1 : ℤ) * pairsWide 342 evenQLitP23N1 +
      (gramNodeWeight 23 2 : ℤ) * pairsWide 342 evenQLitP23N2 +
      (gramNodeWeight 23 3 : ℤ) * pairsWide 342 evenQLitP23N3 +
      (gramNodeWeight 23 4 : ℤ) * pairsWide 342 evenQLitP23N4 +
      (gramNodeWeight 23 5 : ℤ) * pairsWide 342 evenQLitP23N5 +
      (gramNodeWeight 23 6 : ℤ) * pairsWide 342 evenQLitP23N6 +
      (gramNodeWeight 23 7 : ℤ) * pairsWide 342 evenQLitP23N7 +
      (gramNodeWeight 23 8 : ℤ) * pairsWide 342 evenQLitP23N8 +
      (gramNodeWeight 23 9 : ℤ) * pairsWide 342 evenQLitP23N9 +
      (gramNodeWeight 23 10 : ℤ) * pairsWide 342 evenQLitP23N10 +
      (gramNodeWeight 23 11 : ℤ) * pairsWide 342 evenQLitP23N11 +
      (gramNodeWeight 23 12 : ℤ) * pairsWide 342 evenQLitP23N12 +
      (gramNodeWeight 23 13 : ℤ) * pairsWide 342 evenQLitP23N13 +
      (gramNodeWeight 23 14 : ℤ) * pairsWide 342 evenQLitP23N14 +
      (gramNodeWeight 23 15 : ℤ) * pairsWide 342 evenQLitP23N15 +
      (gramNodeWeight 23 16 : ℤ) * pairsWide 342 evenQLitP23N16 +
      (gramNodeWeight 23 17 : ℤ) * pairsWide 342 evenQLitP23N17 +
      (gramNodeWeight 23 18 : ℤ) * pairsWide 342 evenQLitP23N18 +
      (gramNodeWeight 23 19 : ℤ) * pairsWide 342 evenQLitP23N19 +
      (gramNodeWeight 23 20 : ℤ) * pairsWide 342 evenQLitP23N20 +
      (gramNodeWeight 23 21 : ℤ) * pairsWide 342 evenQLitP23N21 +
      (gramNodeWeight 23 22 : ℤ) * pairsWide 342 evenQLitP23N22 +
      (gramNodeWeight 23 23 : ℤ) * pairsWide 342 evenQLitP23N23 +
      (gramNodeWeight 23 24 : ℤ) * pairsWide 342 evenQLitP23N24 +
      (gramNodeWeight 23 25 : ℤ) * pairsWide 342 evenQLitP23N25 +
      (gramNodeWeight 23 26 : ℤ) * pairsWide 342 evenQLitP23N26 +
      (gramNodeWeight 23 27 : ℤ) * pairsWide 342 evenQLitP23N27 +
      (gramNodeWeight 23 28 : ℤ) * pairsWide 342 evenQLitP23N28 +
      (gramNodeWeight 23 29 : ℤ) * pairsWide 342 evenQLitP23N29 +
      (gramNodeWeight 23 30 : ℤ) * pairsWide 342 evenQLitP23N30 +
      (gramNodeWeight 23 31 : ℤ) * pairsWide 342 evenQLitP23N31 +
      zBias 256 342))

/-- The literal of panel `23` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP23 : (evenQPanelLitP23 : ℤ) = evenQPanelSum 23 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP23N0, evenQP23N1, evenQP23N2, evenQP23N3, evenQP23N4,
    evenQP23N5, evenQP23N6, evenQP23N7, evenQP23N8, evenQP23N9,
    evenQP23N10, evenQP23N11, evenQP23N12, evenQP23N13, evenQP23N14,
    evenQP23N15, evenQP23N16, evenQP23N17, evenQP23N18, evenQP23N19,
    evenQP23N20, evenQP23N21, evenQP23N22, evenQP23N23, evenQP23N24,
    evenQP23N25, evenQP23N26, evenQP23N27, evenQP23N28, evenQP23N29,
    evenQP23N30, evenQP23N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
