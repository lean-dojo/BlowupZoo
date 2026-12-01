/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P25G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P25G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P25G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P25G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `25`

## Motivation

What do the `32` nodes of panel `25` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP25` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP25`, `evenQPanelP25` (one example): the literal is `evenQPanelSum 25` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P25G0.lean` and `P25G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `25` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP25 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP25N0, evenQFlagP25N1, evenQFlagP25N2, evenQFlagP25N3,
    evenQFlagP25N4, evenQFlagP25N5, evenQFlagP25N6, evenQFlagP25N7,
    evenQFlagP25N8, evenQFlagP25N9, evenQFlagP25N10, evenQFlagP25N11,
    evenQFlagP25N12, evenQFlagP25N13, evenQFlagP25N14, evenQFlagP25N15,
    evenQFlagP25N16, evenQFlagP25N17, evenQFlagP25N18, evenQFlagP25N19,
    evenQFlagP25N20, evenQFlagP25N21, evenQFlagP25N22, evenQFlagP25N23,
    evenQFlagP25N24, evenQFlagP25N25, evenQFlagP25N26, evenQFlagP25N27,
    evenQFlagP25N28, evenQFlagP25N29, evenQFlagP25N30, evenQFlagP25N31]

/-- The pair rows of the `32` nodes of panel `25` with the node weights, plus the bias. -/
def evenQPanelLitP25 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 25 0 : ℤ) * pairsWide 342 evenQLitP25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 342 evenQLitP25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 342 evenQLitP25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 342 evenQLitP25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide 342 evenQLitP25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 342 evenQLitP25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 342 evenQLitP25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 342 evenQLitP25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide 342 evenQLitP25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 342 evenQLitP25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 342 evenQLitP25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 342 evenQLitP25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide 342 evenQLitP25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 342 evenQLitP25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 342 evenQLitP25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 342 evenQLitP25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide 342 evenQLitP25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 342 evenQLitP25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 342 evenQLitP25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 342 evenQLitP25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide 342 evenQLitP25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 342 evenQLitP25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 342 evenQLitP25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 342 evenQLitP25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide 342 evenQLitP25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 342 evenQLitP25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 342 evenQLitP25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 342 evenQLitP25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide 342 evenQLitP25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 342 evenQLitP25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 342 evenQLitP25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 342 evenQLitP25N31 +
      zBias 256 342))

/-- The literal of panel `25` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP25 : (evenQPanelLitP25 : ℤ) = evenQPanelSum 25 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP25N0, evenQP25N1, evenQP25N2, evenQP25N3, evenQP25N4,
    evenQP25N5, evenQP25N6, evenQP25N7, evenQP25N8, evenQP25N9,
    evenQP25N10, evenQP25N11, evenQP25N12, evenQP25N13, evenQP25N14,
    evenQP25N15, evenQP25N16, evenQP25N17, evenQP25N18, evenQP25N19,
    evenQP25N20, evenQP25N21, evenQP25N22, evenQP25N23, evenQP25N24,
    evenQP25N25, evenQP25N26, evenQP25N27, evenQP25N28, evenQP25N29,
    evenQP25N30, evenQP25N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
