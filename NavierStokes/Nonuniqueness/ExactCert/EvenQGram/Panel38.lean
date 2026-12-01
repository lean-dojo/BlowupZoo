/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P38G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P38G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P38G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P38G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `38`

## Motivation

What do the `32` nodes of panel `38` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP38` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP38`, `evenQPanelP38` (one example): the literal is `evenQPanelSum 38` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P38G0.lean` and `P38G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `38` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP38 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP38N0, evenQFlagP38N1, evenQFlagP38N2, evenQFlagP38N3,
    evenQFlagP38N4, evenQFlagP38N5, evenQFlagP38N6, evenQFlagP38N7,
    evenQFlagP38N8, evenQFlagP38N9, evenQFlagP38N10, evenQFlagP38N11,
    evenQFlagP38N12, evenQFlagP38N13, evenQFlagP38N14, evenQFlagP38N15,
    evenQFlagP38N16, evenQFlagP38N17, evenQFlagP38N18, evenQFlagP38N19,
    evenQFlagP38N20, evenQFlagP38N21, evenQFlagP38N22, evenQFlagP38N23,
    evenQFlagP38N24, evenQFlagP38N25, evenQFlagP38N26, evenQFlagP38N27,
    evenQFlagP38N28, evenQFlagP38N29, evenQFlagP38N30, evenQFlagP38N31]

/-- The pair rows of the `32` nodes of panel `38` with the node weights, plus the bias. -/
def evenQPanelLitP38 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 38 0 : ℤ) * pairsWide 342 evenQLitP38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 342 evenQLitP38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 342 evenQLitP38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 342 evenQLitP38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 342 evenQLitP38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 342 evenQLitP38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 342 evenQLitP38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 342 evenQLitP38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 342 evenQLitP38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 342 evenQLitP38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 342 evenQLitP38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 342 evenQLitP38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 342 evenQLitP38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 342 evenQLitP38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 342 evenQLitP38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 342 evenQLitP38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 342 evenQLitP38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 342 evenQLitP38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 342 evenQLitP38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 342 evenQLitP38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 342 evenQLitP38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 342 evenQLitP38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 342 evenQLitP38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 342 evenQLitP38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 342 evenQLitP38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 342 evenQLitP38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 342 evenQLitP38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 342 evenQLitP38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 342 evenQLitP38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 342 evenQLitP38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 342 evenQLitP38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 342 evenQLitP38N31 +
      zBias 256 342))

/-- The literal of panel `38` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP38 : (evenQPanelLitP38 : ℤ) = evenQPanelSum 38 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP38N0, evenQP38N1, evenQP38N2, evenQP38N3, evenQP38N4,
    evenQP38N5, evenQP38N6, evenQP38N7, evenQP38N8, evenQP38N9,
    evenQP38N10, evenQP38N11, evenQP38N12, evenQP38N13, evenQP38N14,
    evenQP38N15, evenQP38N16, evenQP38N17, evenQP38N18, evenQP38N19,
    evenQP38N20, evenQP38N21, evenQP38N22, evenQP38N23, evenQP38N24,
    evenQP38N25, evenQP38N26, evenQP38N27, evenQP38N28, evenQP38N29,
    evenQP38N30, evenQP38N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
