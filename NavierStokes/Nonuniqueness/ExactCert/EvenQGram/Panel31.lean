/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P31G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P31G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P31G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P31G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `31`

## Motivation

What do the `32` nodes of panel `31` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP31` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP31`, `evenQPanelP31` (one example): the literal is `evenQPanelSum 31` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P31G0.lean` and `P31G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `31` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP31 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP31N0, evenQFlagP31N1, evenQFlagP31N2, evenQFlagP31N3,
    evenQFlagP31N4, evenQFlagP31N5, evenQFlagP31N6, evenQFlagP31N7,
    evenQFlagP31N8, evenQFlagP31N9, evenQFlagP31N10, evenQFlagP31N11,
    evenQFlagP31N12, evenQFlagP31N13, evenQFlagP31N14, evenQFlagP31N15,
    evenQFlagP31N16, evenQFlagP31N17, evenQFlagP31N18, evenQFlagP31N19,
    evenQFlagP31N20, evenQFlagP31N21, evenQFlagP31N22, evenQFlagP31N23,
    evenQFlagP31N24, evenQFlagP31N25, evenQFlagP31N26, evenQFlagP31N27,
    evenQFlagP31N28, evenQFlagP31N29, evenQFlagP31N30, evenQFlagP31N31]

/-- The pair rows of the `32` nodes of panel `31` with the node weights, plus the bias. -/
def evenQPanelLitP31 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 31 0 : ℤ) * pairsWide 342 evenQLitP31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 342 evenQLitP31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 342 evenQLitP31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 342 evenQLitP31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide 342 evenQLitP31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 342 evenQLitP31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 342 evenQLitP31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 342 evenQLitP31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide 342 evenQLitP31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 342 evenQLitP31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 342 evenQLitP31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 342 evenQLitP31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide 342 evenQLitP31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 342 evenQLitP31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 342 evenQLitP31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 342 evenQLitP31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide 342 evenQLitP31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 342 evenQLitP31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 342 evenQLitP31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 342 evenQLitP31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide 342 evenQLitP31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 342 evenQLitP31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 342 evenQLitP31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 342 evenQLitP31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide 342 evenQLitP31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 342 evenQLitP31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 342 evenQLitP31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 342 evenQLitP31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide 342 evenQLitP31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 342 evenQLitP31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 342 evenQLitP31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 342 evenQLitP31N31 +
      zBias 256 342))

/-- The literal of panel `31` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP31 : (evenQPanelLitP31 : ℤ) = evenQPanelSum 31 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP31N0, evenQP31N1, evenQP31N2, evenQP31N3, evenQP31N4,
    evenQP31N5, evenQP31N6, evenQP31N7, evenQP31N8, evenQP31N9,
    evenQP31N10, evenQP31N11, evenQP31N12, evenQP31N13, evenQP31N14,
    evenQP31N15, evenQP31N16, evenQP31N17, evenQP31N18, evenQP31N19,
    evenQP31N20, evenQP31N21, evenQP31N22, evenQP31N23, evenQP31N24,
    evenQP31N25, evenQP31N26, evenQP31N27, evenQP31N28, evenQP31N29,
    evenQP31N30, evenQP31N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
