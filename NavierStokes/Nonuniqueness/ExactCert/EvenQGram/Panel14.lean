/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P14G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P14G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P14G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P14G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `14`

## Motivation

What do the `32` nodes of panel `14` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP14` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP14`, `evenQPanelP14` (one example): the literal is `evenQPanelSum 14` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P14G0.lean` and `P14G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `14` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP14 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP14N0, evenQFlagP14N1, evenQFlagP14N2, evenQFlagP14N3,
    evenQFlagP14N4, evenQFlagP14N5, evenQFlagP14N6, evenQFlagP14N7,
    evenQFlagP14N8, evenQFlagP14N9, evenQFlagP14N10, evenQFlagP14N11,
    evenQFlagP14N12, evenQFlagP14N13, evenQFlagP14N14, evenQFlagP14N15,
    evenQFlagP14N16, evenQFlagP14N17, evenQFlagP14N18, evenQFlagP14N19,
    evenQFlagP14N20, evenQFlagP14N21, evenQFlagP14N22, evenQFlagP14N23,
    evenQFlagP14N24, evenQFlagP14N25, evenQFlagP14N26, evenQFlagP14N27,
    evenQFlagP14N28, evenQFlagP14N29, evenQFlagP14N30, evenQFlagP14N31]

/-- The pair rows of the `32` nodes of panel `14` with the node weights, plus the bias. -/
def evenQPanelLitP14 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 14 0 : ℤ) * pairsWide 342 evenQLitP14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 342 evenQLitP14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 342 evenQLitP14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 342 evenQLitP14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide 342 evenQLitP14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 342 evenQLitP14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 342 evenQLitP14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 342 evenQLitP14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide 342 evenQLitP14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide 342 evenQLitP14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide 342 evenQLitP14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide 342 evenQLitP14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide 342 evenQLitP14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide 342 evenQLitP14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide 342 evenQLitP14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide 342 evenQLitP14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide 342 evenQLitP14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide 342 evenQLitP14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide 342 evenQLitP14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide 342 evenQLitP14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide 342 evenQLitP14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide 342 evenQLitP14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide 342 evenQLitP14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide 342 evenQLitP14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide 342 evenQLitP14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 342 evenQLitP14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 342 evenQLitP14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 342 evenQLitP14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide 342 evenQLitP14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 342 evenQLitP14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 342 evenQLitP14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 342 evenQLitP14N31 +
      zBias 256 342))

/-- The literal of panel `14` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP14 : (evenQPanelLitP14 : ℤ) = evenQPanelSum 14 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP14N0, evenQP14N1, evenQP14N2, evenQP14N3, evenQP14N4,
    evenQP14N5, evenQP14N6, evenQP14N7, evenQP14N8, evenQP14N9,
    evenQP14N10, evenQP14N11, evenQP14N12, evenQP14N13, evenQP14N14,
    evenQP14N15, evenQP14N16, evenQP14N17, evenQP14N18, evenQP14N19,
    evenQP14N20, evenQP14N21, evenQP14N22, evenQP14N23, evenQP14N24,
    evenQP14N25, evenQP14N26, evenQP14N27, evenQP14N28, evenQP14N29,
    evenQP14N30, evenQP14N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
