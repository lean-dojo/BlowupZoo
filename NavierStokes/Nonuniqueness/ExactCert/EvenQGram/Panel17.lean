/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P17G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P17G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P17G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P17G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `17`

## Motivation

What do the `32` nodes of panel `17` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP17` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP17`, `evenQPanelP17` (one example): the literal is `evenQPanelSum 17` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P17G0.lean` and `P17G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `17` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP17 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP17N0, evenQFlagP17N1, evenQFlagP17N2, evenQFlagP17N3,
    evenQFlagP17N4, evenQFlagP17N5, evenQFlagP17N6, evenQFlagP17N7,
    evenQFlagP17N8, evenQFlagP17N9, evenQFlagP17N10, evenQFlagP17N11,
    evenQFlagP17N12, evenQFlagP17N13, evenQFlagP17N14, evenQFlagP17N15,
    evenQFlagP17N16, evenQFlagP17N17, evenQFlagP17N18, evenQFlagP17N19,
    evenQFlagP17N20, evenQFlagP17N21, evenQFlagP17N22, evenQFlagP17N23,
    evenQFlagP17N24, evenQFlagP17N25, evenQFlagP17N26, evenQFlagP17N27,
    evenQFlagP17N28, evenQFlagP17N29, evenQFlagP17N30, evenQFlagP17N31]

/-- The pair rows of the `32` nodes of panel `17` with the node weights, plus the bias. -/
def evenQPanelLitP17 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 17 0 : ℤ) * pairsWide 342 evenQLitP17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 342 evenQLitP17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 342 evenQLitP17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 342 evenQLitP17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 342 evenQLitP17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 342 evenQLitP17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 342 evenQLitP17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 342 evenQLitP17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 342 evenQLitP17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 342 evenQLitP17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 342 evenQLitP17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 342 evenQLitP17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 342 evenQLitP17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 342 evenQLitP17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 342 evenQLitP17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 342 evenQLitP17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 342 evenQLitP17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 342 evenQLitP17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 342 evenQLitP17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 342 evenQLitP17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 342 evenQLitP17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 342 evenQLitP17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 342 evenQLitP17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 342 evenQLitP17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 342 evenQLitP17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 342 evenQLitP17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 342 evenQLitP17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 342 evenQLitP17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 342 evenQLitP17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 342 evenQLitP17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 342 evenQLitP17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 342 evenQLitP17N31 +
      zBias 256 342))

/-- The literal of panel `17` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP17 : (evenQPanelLitP17 : ℤ) = evenQPanelSum 17 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP17N0, evenQP17N1, evenQP17N2, evenQP17N3, evenQP17N4,
    evenQP17N5, evenQP17N6, evenQP17N7, evenQP17N8, evenQP17N9,
    evenQP17N10, evenQP17N11, evenQP17N12, evenQP17N13, evenQP17N14,
    evenQP17N15, evenQP17N16, evenQP17N17, evenQP17N18, evenQP17N19,
    evenQP17N20, evenQP17N21, evenQP17N22, evenQP17N23, evenQP17N24,
    evenQP17N25, evenQP17N26, evenQP17N27, evenQP17N28, evenQP17N29,
    evenQP17N30, evenQP17N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
