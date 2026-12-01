/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P2G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P2G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P2G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P2G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `2`

## Motivation

What do the `32` nodes of panel `2` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP2` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP2`, `evenQPanelP2` (one example): the literal is `evenQPanelSum 2` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P2G0.lean` and `P2G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `2` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP2 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP2N0, evenQFlagP2N1, evenQFlagP2N2, evenQFlagP2N3,
    evenQFlagP2N4, evenQFlagP2N5, evenQFlagP2N6, evenQFlagP2N7,
    evenQFlagP2N8, evenQFlagP2N9, evenQFlagP2N10, evenQFlagP2N11,
    evenQFlagP2N12, evenQFlagP2N13, evenQFlagP2N14, evenQFlagP2N15,
    evenQFlagP2N16, evenQFlagP2N17, evenQFlagP2N18, evenQFlagP2N19,
    evenQFlagP2N20, evenQFlagP2N21, evenQFlagP2N22, evenQFlagP2N23,
    evenQFlagP2N24, evenQFlagP2N25, evenQFlagP2N26, evenQFlagP2N27,
    evenQFlagP2N28, evenQFlagP2N29, evenQFlagP2N30, evenQFlagP2N31]

/-- The pair rows of the `32` nodes of panel `2` with the node weights, plus the bias. -/
def evenQPanelLitP2 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 2 0 : ℤ) * pairsWide 342 evenQLitP2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 342 evenQLitP2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 342 evenQLitP2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 342 evenQLitP2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide 342 evenQLitP2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 342 evenQLitP2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 342 evenQLitP2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 342 evenQLitP2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide 342 evenQLitP2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 342 evenQLitP2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 342 evenQLitP2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 342 evenQLitP2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide 342 evenQLitP2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 342 evenQLitP2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 342 evenQLitP2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 342 evenQLitP2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide 342 evenQLitP2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide 342 evenQLitP2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide 342 evenQLitP2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide 342 evenQLitP2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide 342 evenQLitP2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide 342 evenQLitP2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide 342 evenQLitP2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide 342 evenQLitP2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide 342 evenQLitP2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 342 evenQLitP2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 342 evenQLitP2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 342 evenQLitP2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide 342 evenQLitP2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 342 evenQLitP2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 342 evenQLitP2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 342 evenQLitP2N31 +
      zBias 256 342))

/-- The literal of panel `2` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP2 : (evenQPanelLitP2 : ℤ) = evenQPanelSum 2 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP2N0, evenQP2N1, evenQP2N2, evenQP2N3, evenQP2N4,
    evenQP2N5, evenQP2N6, evenQP2N7, evenQP2N8, evenQP2N9,
    evenQP2N10, evenQP2N11, evenQP2N12, evenQP2N13, evenQP2N14,
    evenQP2N15, evenQP2N16, evenQP2N17, evenQP2N18, evenQP2N19,
    evenQP2N20, evenQP2N21, evenQP2N22, evenQP2N23, evenQP2N24,
    evenQP2N25, evenQP2N26, evenQP2N27, evenQP2N28, evenQP2N29,
    evenQP2N30, evenQP2N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
