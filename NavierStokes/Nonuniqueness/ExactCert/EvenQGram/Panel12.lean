/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P12G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P12G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P12G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P12G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `12`

## Motivation

What do the `32` nodes of panel `12` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP12` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP12`, `evenQPanelP12` (one example): the literal is `evenQPanelSum 12` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P12G0.lean` and `P12G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `12` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP12 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP12N0, evenQFlagP12N1, evenQFlagP12N2, evenQFlagP12N3,
    evenQFlagP12N4, evenQFlagP12N5, evenQFlagP12N6, evenQFlagP12N7,
    evenQFlagP12N8, evenQFlagP12N9, evenQFlagP12N10, evenQFlagP12N11,
    evenQFlagP12N12, evenQFlagP12N13, evenQFlagP12N14, evenQFlagP12N15,
    evenQFlagP12N16, evenQFlagP12N17, evenQFlagP12N18, evenQFlagP12N19,
    evenQFlagP12N20, evenQFlagP12N21, evenQFlagP12N22, evenQFlagP12N23,
    evenQFlagP12N24, evenQFlagP12N25, evenQFlagP12N26, evenQFlagP12N27,
    evenQFlagP12N28, evenQFlagP12N29, evenQFlagP12N30, evenQFlagP12N31]

/-- The pair rows of the `32` nodes of panel `12` with the node weights, plus the bias. -/
def evenQPanelLitP12 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 12 0 : ℤ) * pairsWide 342 evenQLitP12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 342 evenQLitP12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 342 evenQLitP12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 342 evenQLitP12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide 342 evenQLitP12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 342 evenQLitP12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 342 evenQLitP12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 342 evenQLitP12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide 342 evenQLitP12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 342 evenQLitP12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 342 evenQLitP12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 342 evenQLitP12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide 342 evenQLitP12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 342 evenQLitP12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 342 evenQLitP12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 342 evenQLitP12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide 342 evenQLitP12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 342 evenQLitP12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 342 evenQLitP12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 342 evenQLitP12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide 342 evenQLitP12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 342 evenQLitP12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 342 evenQLitP12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 342 evenQLitP12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide 342 evenQLitP12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide 342 evenQLitP12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide 342 evenQLitP12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide 342 evenQLitP12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide 342 evenQLitP12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide 342 evenQLitP12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide 342 evenQLitP12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide 342 evenQLitP12N31 +
      zBias 256 342))

/-- The literal of panel `12` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP12 : (evenQPanelLitP12 : ℤ) = evenQPanelSum 12 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP12N0, evenQP12N1, evenQP12N2, evenQP12N3, evenQP12N4,
    evenQP12N5, evenQP12N6, evenQP12N7, evenQP12N8, evenQP12N9,
    evenQP12N10, evenQP12N11, evenQP12N12, evenQP12N13, evenQP12N14,
    evenQP12N15, evenQP12N16, evenQP12N17, evenQP12N18, evenQP12N19,
    evenQP12N20, evenQP12N21, evenQP12N22, evenQP12N23, evenQP12N24,
    evenQP12N25, evenQP12N26, evenQP12N27, evenQP12N28, evenQP12N29,
    evenQP12N30, evenQP12N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
