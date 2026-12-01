/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P11G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P11G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P11G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P11G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `11`

## Motivation

What do the `32` nodes of panel `11` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP11` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP11`, `evenQPanelP11` (one example): the literal is `evenQPanelSum 11` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P11G0.lean` and `P11G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `11` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP11 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP11N0, evenQFlagP11N1, evenQFlagP11N2, evenQFlagP11N3,
    evenQFlagP11N4, evenQFlagP11N5, evenQFlagP11N6, evenQFlagP11N7,
    evenQFlagP11N8, evenQFlagP11N9, evenQFlagP11N10, evenQFlagP11N11,
    evenQFlagP11N12, evenQFlagP11N13, evenQFlagP11N14, evenQFlagP11N15,
    evenQFlagP11N16, evenQFlagP11N17, evenQFlagP11N18, evenQFlagP11N19,
    evenQFlagP11N20, evenQFlagP11N21, evenQFlagP11N22, evenQFlagP11N23,
    evenQFlagP11N24, evenQFlagP11N25, evenQFlagP11N26, evenQFlagP11N27,
    evenQFlagP11N28, evenQFlagP11N29, evenQFlagP11N30, evenQFlagP11N31]

/-- The pair rows of the `32` nodes of panel `11` with the node weights, plus the bias. -/
def evenQPanelLitP11 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 11 0 : ℤ) * pairsWide 342 evenQLitP11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 342 evenQLitP11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 342 evenQLitP11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 342 evenQLitP11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide 342 evenQLitP11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 342 evenQLitP11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 342 evenQLitP11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 342 evenQLitP11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide 342 evenQLitP11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 342 evenQLitP11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 342 evenQLitP11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 342 evenQLitP11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide 342 evenQLitP11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 342 evenQLitP11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 342 evenQLitP11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 342 evenQLitP11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide 342 evenQLitP11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 342 evenQLitP11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 342 evenQLitP11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 342 evenQLitP11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide 342 evenQLitP11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 342 evenQLitP11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 342 evenQLitP11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 342 evenQLitP11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide 342 evenQLitP11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 342 evenQLitP11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 342 evenQLitP11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 342 evenQLitP11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide 342 evenQLitP11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 342 evenQLitP11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 342 evenQLitP11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 342 evenQLitP11N31 +
      zBias 256 342))

/-- The literal of panel `11` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP11 : (evenQPanelLitP11 : ℤ) = evenQPanelSum 11 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP11N0, evenQP11N1, evenQP11N2, evenQP11N3, evenQP11N4,
    evenQP11N5, evenQP11N6, evenQP11N7, evenQP11N8, evenQP11N9,
    evenQP11N10, evenQP11N11, evenQP11N12, evenQP11N13, evenQP11N14,
    evenQP11N15, evenQP11N16, evenQP11N17, evenQP11N18, evenQP11N19,
    evenQP11N20, evenQP11N21, evenQP11N22, evenQP11N23, evenQP11N24,
    evenQP11N25, evenQP11N26, evenQP11N27, evenQP11N28, evenQP11N29,
    evenQP11N30, evenQP11N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
