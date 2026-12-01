/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P4G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P4G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P4G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P4G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `4`

## Motivation

What do the `32` nodes of panel `4` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP4` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP4`, `evenQPanelP4` (one example): the literal is `evenQPanelSum 4` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P4G0.lean` and `P4G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `4` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP4 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 4 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP4N0, evenQFlagP4N1, evenQFlagP4N2, evenQFlagP4N3,
    evenQFlagP4N4, evenQFlagP4N5, evenQFlagP4N6, evenQFlagP4N7,
    evenQFlagP4N8, evenQFlagP4N9, evenQFlagP4N10, evenQFlagP4N11,
    evenQFlagP4N12, evenQFlagP4N13, evenQFlagP4N14, evenQFlagP4N15,
    evenQFlagP4N16, evenQFlagP4N17, evenQFlagP4N18, evenQFlagP4N19,
    evenQFlagP4N20, evenQFlagP4N21, evenQFlagP4N22, evenQFlagP4N23,
    evenQFlagP4N24, evenQFlagP4N25, evenQFlagP4N26, evenQFlagP4N27,
    evenQFlagP4N28, evenQFlagP4N29, evenQFlagP4N30, evenQFlagP4N31]

/-- The pair rows of the `32` nodes of panel `4` with the node weights, plus the bias. -/
def evenQPanelLitP4 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 4 0 : ℤ) * pairsWide 342 evenQLitP4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide 342 evenQLitP4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide 342 evenQLitP4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide 342 evenQLitP4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide 342 evenQLitP4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide 342 evenQLitP4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide 342 evenQLitP4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide 342 evenQLitP4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide 342 evenQLitP4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 342 evenQLitP4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 342 evenQLitP4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 342 evenQLitP4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide 342 evenQLitP4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 342 evenQLitP4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 342 evenQLitP4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 342 evenQLitP4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide 342 evenQLitP4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 342 evenQLitP4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 342 evenQLitP4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 342 evenQLitP4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide 342 evenQLitP4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 342 evenQLitP4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 342 evenQLitP4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 342 evenQLitP4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide 342 evenQLitP4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 342 evenQLitP4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 342 evenQLitP4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 342 evenQLitP4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide 342 evenQLitP4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 342 evenQLitP4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 342 evenQLitP4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 342 evenQLitP4N31 +
      zBias 256 342))

/-- The literal of panel `4` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP4 : (evenQPanelLitP4 : ℤ) = evenQPanelSum 4 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP4N0, evenQP4N1, evenQP4N2, evenQP4N3, evenQP4N4,
    evenQP4N5, evenQP4N6, evenQP4N7, evenQP4N8, evenQP4N9,
    evenQP4N10, evenQP4N11, evenQP4N12, evenQP4N13, evenQP4N14,
    evenQP4N15, evenQP4N16, evenQP4N17, evenQP4N18, evenQP4N19,
    evenQP4N20, evenQP4N21, evenQP4N22, evenQP4N23, evenQP4N24,
    evenQP4N25, evenQP4N26, evenQP4N27, evenQP4N28, evenQP4N29,
    evenQP4N30, evenQP4N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
