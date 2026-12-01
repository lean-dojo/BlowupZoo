/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P11G0
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P11G1
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P11G0
public meta import NavierStokes.Nonuniqueness.ExactCert.OddQGram.P11G1

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector on panel `11`

## Motivation

What do the `32` nodes of panel `11` of the radial rule add to the Gram matrix of the fields
`Q ψ̄_a` of the odd sector?

## The idea

Every node has passed its guards. The pair rows of the nodes, widened to slots of `256` bits and
multiplied by the integer weights of the nodes, are added by compiled code, and the kernel
checks the sum against the stored outputs of the nodes.

## Main results

* `oddQFlagsP11` (one example): the flag of every node of the panel is `1`.
* `oddQPanelLitP11`, `oddQPanelP11` (one example): the literal is `oddQPanelSum 11` plus
  the bias.

## Relations

`oddQPanelSum`, `oddQOut` (`Exact/Forcing/OddQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `P11G0.lean` and `P11G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `11` the output of `oddQOut` has `1` in its flag slot `650`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddQFlagsP11 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddQOut 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddQFlagP11N0, oddQFlagP11N1, oddQFlagP11N2, oddQFlagP11N3,
    oddQFlagP11N4, oddQFlagP11N5, oddQFlagP11N6, oddQFlagP11N7,
    oddQFlagP11N8, oddQFlagP11N9, oddQFlagP11N10, oddQFlagP11N11,
    oddQFlagP11N12, oddQFlagP11N13, oddQFlagP11N14, oddQFlagP11N15,
    oddQFlagP11N16, oddQFlagP11N17, oddQFlagP11N18, oddQFlagP11N19,
    oddQFlagP11N20, oddQFlagP11N21, oddQFlagP11N22, oddQFlagP11N23,
    oddQFlagP11N24, oddQFlagP11N25, oddQFlagP11N26, oddQFlagP11N27,
    oddQFlagP11N28, oddQFlagP11N29, oddQFlagP11N30, oddQFlagP11N31]

/-- The pair rows of the `32` nodes of panel `11` with the node weights, plus the bias. -/
def oddQPanelLitP11 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 11 0 : ℤ) * pairsWide 650 oddQLitP11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 650 oddQLitP11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 650 oddQLitP11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 650 oddQLitP11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide 650 oddQLitP11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 650 oddQLitP11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 650 oddQLitP11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 650 oddQLitP11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide 650 oddQLitP11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 650 oddQLitP11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 650 oddQLitP11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 650 oddQLitP11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide 650 oddQLitP11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 650 oddQLitP11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 650 oddQLitP11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 650 oddQLitP11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide 650 oddQLitP11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 650 oddQLitP11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 650 oddQLitP11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 650 oddQLitP11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide 650 oddQLitP11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 650 oddQLitP11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 650 oddQLitP11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 650 oddQLitP11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide 650 oddQLitP11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 650 oddQLitP11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 650 oddQLitP11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 650 oddQLitP11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide 650 oddQLitP11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 650 oddQLitP11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 650 oddQLitP11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 650 oddQLitP11N31 +
      zBias 256 650))

/-- The literal of panel `11` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 650`. -/
theorem oddQPanelP11 : (oddQPanelLitP11 : ℤ) = oddQPanelSum 11 + zBias 256 650 := by
  unfold oddQPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddQP11N0, oddQP11N1, oddQP11N2, oddQP11N3, oddQP11N4,
    oddQP11N5, oddQP11N6, oddQP11N7, oddQP11N8, oddQP11N9,
    oddQP11N10, oddQP11N11, oddQP11N12, oddQP11N13, oddQP11N14,
    oddQP11N15, oddQP11N16, oddQP11N17, oddQP11N18, oddQP11N19,
    oddQP11N20, oddQP11N21, oddQP11N22, oddQP11N23, oddQP11N24,
    oddQP11N25, oddQP11N26, oddQP11N27, oddQP11N28, oddQP11N29,
    oddQP11N30, oddQP11N31]
  cega

end NavierStokes.Nonuniqueness.Exact.November
