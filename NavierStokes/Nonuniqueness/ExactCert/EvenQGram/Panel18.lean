/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P18G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P18G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P18G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P18G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `18`

## Motivation

What do the `32` nodes of panel `18` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP18` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP18`, `evenQPanelP18` (one example): the literal is `evenQPanelSum 18` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P18G0.lean` and `P18G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `18` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP18 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP18N0, evenQFlagP18N1, evenQFlagP18N2, evenQFlagP18N3,
    evenQFlagP18N4, evenQFlagP18N5, evenQFlagP18N6, evenQFlagP18N7,
    evenQFlagP18N8, evenQFlagP18N9, evenQFlagP18N10, evenQFlagP18N11,
    evenQFlagP18N12, evenQFlagP18N13, evenQFlagP18N14, evenQFlagP18N15,
    evenQFlagP18N16, evenQFlagP18N17, evenQFlagP18N18, evenQFlagP18N19,
    evenQFlagP18N20, evenQFlagP18N21, evenQFlagP18N22, evenQFlagP18N23,
    evenQFlagP18N24, evenQFlagP18N25, evenQFlagP18N26, evenQFlagP18N27,
    evenQFlagP18N28, evenQFlagP18N29, evenQFlagP18N30, evenQFlagP18N31]

/-- The pair rows of the `32` nodes of panel `18` with the node weights, plus the bias. -/
def evenQPanelLitP18 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 18 0 : ℤ) * pairsWide 342 evenQLitP18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 342 evenQLitP18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 342 evenQLitP18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 342 evenQLitP18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide 342 evenQLitP18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 342 evenQLitP18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 342 evenQLitP18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 342 evenQLitP18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide 342 evenQLitP18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 342 evenQLitP18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 342 evenQLitP18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 342 evenQLitP18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide 342 evenQLitP18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 342 evenQLitP18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 342 evenQLitP18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 342 evenQLitP18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide 342 evenQLitP18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 342 evenQLitP18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 342 evenQLitP18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 342 evenQLitP18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide 342 evenQLitP18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 342 evenQLitP18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 342 evenQLitP18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 342 evenQLitP18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide 342 evenQLitP18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 342 evenQLitP18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 342 evenQLitP18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 342 evenQLitP18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide 342 evenQLitP18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 342 evenQLitP18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 342 evenQLitP18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 342 evenQLitP18N31 +
      zBias 256 342))

/-- The literal of panel `18` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP18 : (evenQPanelLitP18 : ℤ) = evenQPanelSum 18 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP18N0, evenQP18N1, evenQP18N2, evenQP18N3, evenQP18N4,
    evenQP18N5, evenQP18N6, evenQP18N7, evenQP18N8, evenQP18N9,
    evenQP18N10, evenQP18N11, evenQP18N12, evenQP18N13, evenQP18N14,
    evenQP18N15, evenQP18N16, evenQP18N17, evenQP18N18, evenQP18N19,
    evenQP18N20, evenQP18N21, evenQP18N22, evenQP18N23, evenQP18N24,
    evenQP18N25, evenQP18N26, evenQP18N27, evenQP18N28, evenQP18N29,
    evenQP18N30, evenQP18N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
