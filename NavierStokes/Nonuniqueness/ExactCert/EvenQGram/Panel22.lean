/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P22G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P22G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P22G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P22G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `22`

## Motivation

What do the `32` nodes of panel `22` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP22` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP22`, `evenQPanelP22` (one example): the literal is `evenQPanelSum 22` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P22G0.lean` and `P22G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `22` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP22 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 22 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP22N0, evenQFlagP22N1, evenQFlagP22N2, evenQFlagP22N3,
    evenQFlagP22N4, evenQFlagP22N5, evenQFlagP22N6, evenQFlagP22N7,
    evenQFlagP22N8, evenQFlagP22N9, evenQFlagP22N10, evenQFlagP22N11,
    evenQFlagP22N12, evenQFlagP22N13, evenQFlagP22N14, evenQFlagP22N15,
    evenQFlagP22N16, evenQFlagP22N17, evenQFlagP22N18, evenQFlagP22N19,
    evenQFlagP22N20, evenQFlagP22N21, evenQFlagP22N22, evenQFlagP22N23,
    evenQFlagP22N24, evenQFlagP22N25, evenQFlagP22N26, evenQFlagP22N27,
    evenQFlagP22N28, evenQFlagP22N29, evenQFlagP22N30, evenQFlagP22N31]

/-- The pair rows of the `32` nodes of panel `22` with the node weights, plus the bias. -/
def evenQPanelLitP22 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 22 0 : ℤ) * pairsWide 342 evenQLitP22N0 +
      (gramNodeWeight 22 1 : ℤ) * pairsWide 342 evenQLitP22N1 +
      (gramNodeWeight 22 2 : ℤ) * pairsWide 342 evenQLitP22N2 +
      (gramNodeWeight 22 3 : ℤ) * pairsWide 342 evenQLitP22N3 +
      (gramNodeWeight 22 4 : ℤ) * pairsWide 342 evenQLitP22N4 +
      (gramNodeWeight 22 5 : ℤ) * pairsWide 342 evenQLitP22N5 +
      (gramNodeWeight 22 6 : ℤ) * pairsWide 342 evenQLitP22N6 +
      (gramNodeWeight 22 7 : ℤ) * pairsWide 342 evenQLitP22N7 +
      (gramNodeWeight 22 8 : ℤ) * pairsWide 342 evenQLitP22N8 +
      (gramNodeWeight 22 9 : ℤ) * pairsWide 342 evenQLitP22N9 +
      (gramNodeWeight 22 10 : ℤ) * pairsWide 342 evenQLitP22N10 +
      (gramNodeWeight 22 11 : ℤ) * pairsWide 342 evenQLitP22N11 +
      (gramNodeWeight 22 12 : ℤ) * pairsWide 342 evenQLitP22N12 +
      (gramNodeWeight 22 13 : ℤ) * pairsWide 342 evenQLitP22N13 +
      (gramNodeWeight 22 14 : ℤ) * pairsWide 342 evenQLitP22N14 +
      (gramNodeWeight 22 15 : ℤ) * pairsWide 342 evenQLitP22N15 +
      (gramNodeWeight 22 16 : ℤ) * pairsWide 342 evenQLitP22N16 +
      (gramNodeWeight 22 17 : ℤ) * pairsWide 342 evenQLitP22N17 +
      (gramNodeWeight 22 18 : ℤ) * pairsWide 342 evenQLitP22N18 +
      (gramNodeWeight 22 19 : ℤ) * pairsWide 342 evenQLitP22N19 +
      (gramNodeWeight 22 20 : ℤ) * pairsWide 342 evenQLitP22N20 +
      (gramNodeWeight 22 21 : ℤ) * pairsWide 342 evenQLitP22N21 +
      (gramNodeWeight 22 22 : ℤ) * pairsWide 342 evenQLitP22N22 +
      (gramNodeWeight 22 23 : ℤ) * pairsWide 342 evenQLitP22N23 +
      (gramNodeWeight 22 24 : ℤ) * pairsWide 342 evenQLitP22N24 +
      (gramNodeWeight 22 25 : ℤ) * pairsWide 342 evenQLitP22N25 +
      (gramNodeWeight 22 26 : ℤ) * pairsWide 342 evenQLitP22N26 +
      (gramNodeWeight 22 27 : ℤ) * pairsWide 342 evenQLitP22N27 +
      (gramNodeWeight 22 28 : ℤ) * pairsWide 342 evenQLitP22N28 +
      (gramNodeWeight 22 29 : ℤ) * pairsWide 342 evenQLitP22N29 +
      (gramNodeWeight 22 30 : ℤ) * pairsWide 342 evenQLitP22N30 +
      (gramNodeWeight 22 31 : ℤ) * pairsWide 342 evenQLitP22N31 +
      zBias 256 342))

/-- The literal of panel `22` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP22 : (evenQPanelLitP22 : ℤ) = evenQPanelSum 22 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP22N0, evenQP22N1, evenQP22N2, evenQP22N3, evenQP22N4,
    evenQP22N5, evenQP22N6, evenQP22N7, evenQP22N8, evenQP22N9,
    evenQP22N10, evenQP22N11, evenQP22N12, evenQP22N13, evenQP22N14,
    evenQP22N15, evenQP22N16, evenQP22N17, evenQP22N18, evenQP22N19,
    evenQP22N20, evenQP22N21, evenQP22N22, evenQP22N23, evenQP22N24,
    evenQP22N25, evenQP22N26, evenQP22N27, evenQP22N28, evenQP22N29,
    evenQP22N30, evenQP22N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
