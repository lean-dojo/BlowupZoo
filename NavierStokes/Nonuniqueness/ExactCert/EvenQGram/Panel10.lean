/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P10G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P10G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P10G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P10G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `10`

## Motivation

What do the `32` nodes of panel `10` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP10` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP10`, `evenQPanelP10` (one example): the literal is `evenQPanelSum 10` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P10G0.lean` and `P10G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `10` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP10 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP10N0, evenQFlagP10N1, evenQFlagP10N2, evenQFlagP10N3,
    evenQFlagP10N4, evenQFlagP10N5, evenQFlagP10N6, evenQFlagP10N7,
    evenQFlagP10N8, evenQFlagP10N9, evenQFlagP10N10, evenQFlagP10N11,
    evenQFlagP10N12, evenQFlagP10N13, evenQFlagP10N14, evenQFlagP10N15,
    evenQFlagP10N16, evenQFlagP10N17, evenQFlagP10N18, evenQFlagP10N19,
    evenQFlagP10N20, evenQFlagP10N21, evenQFlagP10N22, evenQFlagP10N23,
    evenQFlagP10N24, evenQFlagP10N25, evenQFlagP10N26, evenQFlagP10N27,
    evenQFlagP10N28, evenQFlagP10N29, evenQFlagP10N30, evenQFlagP10N31]

/-- The pair rows of the `32` nodes of panel `10` with the node weights, plus the bias. -/
def evenQPanelLitP10 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 10 0 : ℤ) * pairsWide 342 evenQLitP10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 342 evenQLitP10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 342 evenQLitP10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 342 evenQLitP10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide 342 evenQLitP10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 342 evenQLitP10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 342 evenQLitP10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 342 evenQLitP10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide 342 evenQLitP10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 342 evenQLitP10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 342 evenQLitP10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 342 evenQLitP10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide 342 evenQLitP10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 342 evenQLitP10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 342 evenQLitP10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 342 evenQLitP10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide 342 evenQLitP10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 342 evenQLitP10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 342 evenQLitP10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 342 evenQLitP10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide 342 evenQLitP10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 342 evenQLitP10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 342 evenQLitP10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 342 evenQLitP10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide 342 evenQLitP10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 342 evenQLitP10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 342 evenQLitP10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 342 evenQLitP10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide 342 evenQLitP10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 342 evenQLitP10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 342 evenQLitP10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 342 evenQLitP10N31 +
      zBias 256 342))

/-- The literal of panel `10` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP10 : (evenQPanelLitP10 : ℤ) = evenQPanelSum 10 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP10N0, evenQP10N1, evenQP10N2, evenQP10N3, evenQP10N4,
    evenQP10N5, evenQP10N6, evenQP10N7, evenQP10N8, evenQP10N9,
    evenQP10N10, evenQP10N11, evenQP10N12, evenQP10N13, evenQP10N14,
    evenQP10N15, evenQP10N16, evenQP10N17, evenQP10N18, evenQP10N19,
    evenQP10N20, evenQP10N21, evenQP10N22, evenQP10N23, evenQP10N24,
    evenQP10N25, evenQP10N26, evenQP10N27, evenQP10N28, evenQP10N29,
    evenQP10N30, evenQP10N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
