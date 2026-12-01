/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P15G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P15G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P15G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P15G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `15`

## Motivation

What do the `32` nodes of panel `15` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP15` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP15`, `evenQPanelP15` (one example): the literal is `evenQPanelSum 15` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P15G0.lean` and `P15G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `15` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP15 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP15N0, evenQFlagP15N1, evenQFlagP15N2, evenQFlagP15N3,
    evenQFlagP15N4, evenQFlagP15N5, evenQFlagP15N6, evenQFlagP15N7,
    evenQFlagP15N8, evenQFlagP15N9, evenQFlagP15N10, evenQFlagP15N11,
    evenQFlagP15N12, evenQFlagP15N13, evenQFlagP15N14, evenQFlagP15N15,
    evenQFlagP15N16, evenQFlagP15N17, evenQFlagP15N18, evenQFlagP15N19,
    evenQFlagP15N20, evenQFlagP15N21, evenQFlagP15N22, evenQFlagP15N23,
    evenQFlagP15N24, evenQFlagP15N25, evenQFlagP15N26, evenQFlagP15N27,
    evenQFlagP15N28, evenQFlagP15N29, evenQFlagP15N30, evenQFlagP15N31]

/-- The pair rows of the `32` nodes of panel `15` with the node weights, plus the bias. -/
def evenQPanelLitP15 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 15 0 : ℤ) * pairsWide 342 evenQLitP15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 342 evenQLitP15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 342 evenQLitP15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 342 evenQLitP15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide 342 evenQLitP15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 342 evenQLitP15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 342 evenQLitP15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 342 evenQLitP15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide 342 evenQLitP15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 342 evenQLitP15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 342 evenQLitP15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 342 evenQLitP15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide 342 evenQLitP15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 342 evenQLitP15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 342 evenQLitP15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 342 evenQLitP15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide 342 evenQLitP15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 342 evenQLitP15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 342 evenQLitP15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 342 evenQLitP15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide 342 evenQLitP15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 342 evenQLitP15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 342 evenQLitP15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 342 evenQLitP15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide 342 evenQLitP15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 342 evenQLitP15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 342 evenQLitP15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 342 evenQLitP15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide 342 evenQLitP15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 342 evenQLitP15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 342 evenQLitP15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 342 evenQLitP15N31 +
      zBias 256 342))

/-- The literal of panel `15` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP15 : (evenQPanelLitP15 : ℤ) = evenQPanelSum 15 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP15N0, evenQP15N1, evenQP15N2, evenQP15N3, evenQP15N4,
    evenQP15N5, evenQP15N6, evenQP15N7, evenQP15N8, evenQP15N9,
    evenQP15N10, evenQP15N11, evenQP15N12, evenQP15N13, evenQP15N14,
    evenQP15N15, evenQP15N16, evenQP15N17, evenQP15N18, evenQP15N19,
    evenQP15N20, evenQP15N21, evenQP15N22, evenQP15N23, evenQP15N24,
    evenQP15N25, evenQP15N26, evenQP15N27, evenQP15N28, evenQP15N29,
    evenQP15N30, evenQP15N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
