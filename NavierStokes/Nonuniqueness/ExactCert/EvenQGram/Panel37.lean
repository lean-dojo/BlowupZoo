/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P37G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P37G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P37G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P37G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `37`

## Motivation

What do the `32` nodes of panel `37` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP37` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP37`, `evenQPanelP37` (one example): the literal is `evenQPanelSum 37` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P37G0.lean` and `P37G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `37` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP37 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP37N0, evenQFlagP37N1, evenQFlagP37N2, evenQFlagP37N3,
    evenQFlagP37N4, evenQFlagP37N5, evenQFlagP37N6, evenQFlagP37N7,
    evenQFlagP37N8, evenQFlagP37N9, evenQFlagP37N10, evenQFlagP37N11,
    evenQFlagP37N12, evenQFlagP37N13, evenQFlagP37N14, evenQFlagP37N15,
    evenQFlagP37N16, evenQFlagP37N17, evenQFlagP37N18, evenQFlagP37N19,
    evenQFlagP37N20, evenQFlagP37N21, evenQFlagP37N22, evenQFlagP37N23,
    evenQFlagP37N24, evenQFlagP37N25, evenQFlagP37N26, evenQFlagP37N27,
    evenQFlagP37N28, evenQFlagP37N29, evenQFlagP37N30, evenQFlagP37N31]

/-- The pair rows of the `32` nodes of panel `37` with the node weights, plus the bias. -/
def evenQPanelLitP37 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 37 0 : ℤ) * pairsWide 342 evenQLitP37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 342 evenQLitP37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 342 evenQLitP37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 342 evenQLitP37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide 342 evenQLitP37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 342 evenQLitP37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 342 evenQLitP37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 342 evenQLitP37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide 342 evenQLitP37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 342 evenQLitP37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 342 evenQLitP37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 342 evenQLitP37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide 342 evenQLitP37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 342 evenQLitP37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 342 evenQLitP37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 342 evenQLitP37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide 342 evenQLitP37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 342 evenQLitP37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 342 evenQLitP37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 342 evenQLitP37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide 342 evenQLitP37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 342 evenQLitP37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 342 evenQLitP37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 342 evenQLitP37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide 342 evenQLitP37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 342 evenQLitP37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 342 evenQLitP37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 342 evenQLitP37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide 342 evenQLitP37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 342 evenQLitP37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 342 evenQLitP37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 342 evenQLitP37N31 +
      zBias 256 342))

/-- The literal of panel `37` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP37 : (evenQPanelLitP37 : ℤ) = evenQPanelSum 37 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP37N0, evenQP37N1, evenQP37N2, evenQP37N3, evenQP37N4,
    evenQP37N5, evenQP37N6, evenQP37N7, evenQP37N8, evenQP37N9,
    evenQP37N10, evenQP37N11, evenQP37N12, evenQP37N13, evenQP37N14,
    evenQP37N15, evenQP37N16, evenQP37N17, evenQP37N18, evenQP37N19,
    evenQP37N20, evenQP37N21, evenQP37N22, evenQP37N23, evenQP37N24,
    evenQP37N25, evenQP37N26, evenQP37N27, evenQP37N28, evenQP37N29,
    evenQP37N30, evenQP37N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
