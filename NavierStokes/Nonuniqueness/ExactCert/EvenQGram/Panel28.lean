/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P28G0
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P28G1
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P28G0
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.P28G1

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector on panel `28`

## Motivation

What do the `32` nodes of panel `28` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the even sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `evenQFlagsP28` (one example): the flag of every node of the panel is `1`.
* `evenQPanelLitP28`, `evenQPanelP28` (one example): the literal is `evenQPanelSum 28` plus
  the bias.

## Relations

`evenQPanelSum`, `evenQOut` (`Exact/Forcing/EvenQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P28G0.lean` and `P28G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `28` the output of `evenQOut` has `1` in its flag slot `342`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem evenQFlagsP28 : ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenQFlagP28N0, evenQFlagP28N1, evenQFlagP28N2, evenQFlagP28N3,
    evenQFlagP28N4, evenQFlagP28N5, evenQFlagP28N6, evenQFlagP28N7,
    evenQFlagP28N8, evenQFlagP28N9, evenQFlagP28N10, evenQFlagP28N11,
    evenQFlagP28N12, evenQFlagP28N13, evenQFlagP28N14, evenQFlagP28N15,
    evenQFlagP28N16, evenQFlagP28N17, evenQFlagP28N18, evenQFlagP28N19,
    evenQFlagP28N20, evenQFlagP28N21, evenQFlagP28N22, evenQFlagP28N23,
    evenQFlagP28N24, evenQFlagP28N25, evenQFlagP28N26, evenQFlagP28N27,
    evenQFlagP28N28, evenQFlagP28N29, evenQFlagP28N30, evenQFlagP28N31]

/-- The pair rows of the `32` nodes of panel `28` with the node weights, plus the bias. -/
def evenQPanelLitP28 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 28 0 : ℤ) * pairsWide 342 evenQLitP28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 342 evenQLitP28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 342 evenQLitP28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 342 evenQLitP28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide 342 evenQLitP28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 342 evenQLitP28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 342 evenQLitP28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 342 evenQLitP28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide 342 evenQLitP28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 342 evenQLitP28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 342 evenQLitP28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 342 evenQLitP28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide 342 evenQLitP28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 342 evenQLitP28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 342 evenQLitP28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 342 evenQLitP28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide 342 evenQLitP28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 342 evenQLitP28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 342 evenQLitP28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 342 evenQLitP28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide 342 evenQLitP28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 342 evenQLitP28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 342 evenQLitP28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 342 evenQLitP28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide 342 evenQLitP28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 342 evenQLitP28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 342 evenQLitP28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 342 evenQLitP28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide 342 evenQLitP28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 342 evenQLitP28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 342 evenQLitP28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 342 evenQLitP28N31 +
      zBias 256 342))

/-- The literal of panel `28` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem evenQPanelP28 : (evenQPanelLitP28 : ℤ) = evenQPanelSum 28 + zBias 256 342 := by
  unfold evenQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [evenQP28N0, evenQP28N1, evenQP28N2, evenQP28N3, evenQP28N4,
    evenQP28N5, evenQP28N6, evenQP28N7, evenQP28N8, evenQP28N9,
    evenQP28N10, evenQP28N11, evenQP28N12, evenQP28N13, evenQP28N14,
    evenQP28N15, evenQP28N16, evenQP28N17, evenQP28N18, evenQP28N19,
    evenQP28N20, evenQP28N21, evenQP28N22, evenQP28N23, evenQP28N24,
    evenQP28N25, evenQP28N26, evenQP28N27, evenQP28N28, evenQP28N29,
    evenQP28N30, evenQP28N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
