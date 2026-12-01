/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P28G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P28G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P28G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P28G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `28`

## Motivation

What do the `32` nodes of panel `28` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP28` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP28`, `oddQPanelP28` (one example): the literal is `oddQPanelSum 28` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P28G0.lean` and `P28G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `28` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP28 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP28N0, oddQFlagP28N1, oddQFlagP28N2, oddQFlagP28N3,
    oddQFlagP28N4, oddQFlagP28N5, oddQFlagP28N6, oddQFlagP28N7,
    oddQFlagP28N8, oddQFlagP28N9, oddQFlagP28N10, oddQFlagP28N11,
    oddQFlagP28N12, oddQFlagP28N13, oddQFlagP28N14, oddQFlagP28N15,
    oddQFlagP28N16, oddQFlagP28N17, oddQFlagP28N18, oddQFlagP28N19,
    oddQFlagP28N20, oddQFlagP28N21, oddQFlagP28N22, oddQFlagP28N23,
    oddQFlagP28N24, oddQFlagP28N25, oddQFlagP28N26, oddQFlagP28N27,
    oddQFlagP28N28, oddQFlagP28N29, oddQFlagP28N30, oddQFlagP28N31]

/-- The pair rows of the `32` nodes of panel `28` with the node weights, plus the bias. -/
def oddQPanelLitP28 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 28 0 : ℤ) * pairsWide 650 oddQLitP28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 650 oddQLitP28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 650 oddQLitP28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 650 oddQLitP28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide 650 oddQLitP28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 650 oddQLitP28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 650 oddQLitP28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 650 oddQLitP28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide 650 oddQLitP28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 650 oddQLitP28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 650 oddQLitP28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 650 oddQLitP28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide 650 oddQLitP28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 650 oddQLitP28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 650 oddQLitP28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 650 oddQLitP28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide 650 oddQLitP28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 650 oddQLitP28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 650 oddQLitP28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 650 oddQLitP28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide 650 oddQLitP28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 650 oddQLitP28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 650 oddQLitP28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 650 oddQLitP28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide 650 oddQLitP28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 650 oddQLitP28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 650 oddQLitP28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 650 oddQLitP28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide 650 oddQLitP28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 650 oddQLitP28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 650 oddQLitP28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 650 oddQLitP28N31 +
      zBias 256 650))

/-- The literal of panel `28` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP28 : (oddQPanelLitP28 : ℤ) = oddQPanelSum 28 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP28N0, oddQP28N1, oddQP28N2, oddQP28N3, oddQP28N4,
    oddQP28N5, oddQP28N6, oddQP28N7, oddQP28N8, oddQP28N9,
    oddQP28N10, oddQP28N11, oddQP28N12, oddQP28N13, oddQP28N14,
    oddQP28N15, oddQP28N16, oddQP28N17, oddQP28N18, oddQP28N19,
    oddQP28N20, oddQP28N21, oddQP28N22, oddQP28N23, oddQP28N24,
    oddQP28N25, oddQP28N26, oddQP28N27, oddQP28N28, oddQP28N29,
    oddQP28N30, oddQP28N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
