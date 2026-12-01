/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P26G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P26G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P26G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P26G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `26`

## Motivation

What do the `32` nodes of panel `26` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP26` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP26`, `evenQPanelP26` (one example): the literal is `evenQPanelSum 26` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P26G0.lean` and `P26G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `26` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP26 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP26N0, evenQFlagP26N1, evenQFlagP26N2, evenQFlagP26N3,
    evenQFlagP26N4, evenQFlagP26N5, evenQFlagP26N6, evenQFlagP26N7,
    evenQFlagP26N8, evenQFlagP26N9, evenQFlagP26N10, evenQFlagP26N11,
    evenQFlagP26N12, evenQFlagP26N13, evenQFlagP26N14, evenQFlagP26N15,
    evenQFlagP26N16, evenQFlagP26N17, evenQFlagP26N18, evenQFlagP26N19,
    evenQFlagP26N20, evenQFlagP26N21, evenQFlagP26N22, evenQFlagP26N23,
    evenQFlagP26N24, evenQFlagP26N25, evenQFlagP26N26, evenQFlagP26N27,
    evenQFlagP26N28, evenQFlagP26N29, evenQFlagP26N30, evenQFlagP26N31]

/-- The pair rows of the `32` nodes of panel `26` with the node weights, plus the bias. -/
def evenQPanelLitP26 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 26 0 : ℤ) * pairsWide 342 evenQLitP26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 342 evenQLitP26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 342 evenQLitP26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 342 evenQLitP26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide 342 evenQLitP26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 342 evenQLitP26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 342 evenQLitP26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 342 evenQLitP26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide 342 evenQLitP26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide 342 evenQLitP26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide 342 evenQLitP26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide 342 evenQLitP26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide 342 evenQLitP26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide 342 evenQLitP26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide 342 evenQLitP26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide 342 evenQLitP26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide 342 evenQLitP26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 342 evenQLitP26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 342 evenQLitP26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 342 evenQLitP26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide 342 evenQLitP26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 342 evenQLitP26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 342 evenQLitP26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 342 evenQLitP26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide 342 evenQLitP26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 342 evenQLitP26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 342 evenQLitP26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 342 evenQLitP26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide 342 evenQLitP26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 342 evenQLitP26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 342 evenQLitP26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 342 evenQLitP26N31 +
      zBias 256 342))

/-- The literal of panel `26` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP26 : (evenQPanelLitP26 : ℤ) = evenQPanelSum 26 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP26N0, evenQP26N1, evenQP26N2, evenQP26N3, evenQP26N4,
    evenQP26N5, evenQP26N6, evenQP26N7, evenQP26N8, evenQP26N9,
    evenQP26N10, evenQP26N11, evenQP26N12, evenQP26N13, evenQP26N14,
    evenQP26N15, evenQP26N16, evenQP26N17, evenQP26N18, evenQP26N19,
    evenQP26N20, evenQP26N21, evenQP26N22, evenQP26N23, evenQP26N24,
    evenQP26N25, evenQP26N26, evenQP26N27, evenQP26N28, evenQP26N29,
    evenQP26N30, evenQP26N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
