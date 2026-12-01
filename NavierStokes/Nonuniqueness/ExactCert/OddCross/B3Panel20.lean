/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P20A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P20B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P20A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P20B

/-!
# The kernel of the cross pairs of the block `3` on panel `20`

## Motivation

What do the `32` nodes of panel `20` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P20`, `oddCrossAbsB3P20` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P20`, `oddCrossPanelB3P20` (one example): the literal is
  `oddCrossPanelSum 3 20` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P20A.lean` and `B3P20B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `20` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P20 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P20N0, oddCrossFlagB3P20N1, oddCrossFlagB3P20N2,
    oddCrossFlagB3P20N3, oddCrossFlagB3P20N4, oddCrossFlagB3P20N5,
    oddCrossFlagB3P20N6, oddCrossFlagB3P20N7, oddCrossFlagB3P20N8,
    oddCrossFlagB3P20N9, oddCrossFlagB3P20N10, oddCrossFlagB3P20N11,
    oddCrossFlagB3P20N12, oddCrossFlagB3P20N13, oddCrossFlagB3P20N14,
    oddCrossFlagB3P20N15, oddCrossFlagB3P20N16, oddCrossFlagB3P20N17,
    oddCrossFlagB3P20N18, oddCrossFlagB3P20N19, oddCrossFlagB3P20N20,
    oddCrossFlagB3P20N21, oddCrossFlagB3P20N22, oddCrossFlagB3P20N23,
    oddCrossFlagB3P20N24, oddCrossFlagB3P20N25, oddCrossFlagB3P20N26,
    oddCrossFlagB3P20N27, oddCrossFlagB3P20N28, oddCrossFlagB3P20N29,
    oddCrossFlagB3P20N30, oddCrossFlagB3P20N31]

/-- At all `32` nodes of panel `20` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P20 : ∀ i < 32, oddCrossAbsOk 3 20 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P20N0.2, oddCrossB3P20N1.2, oddCrossB3P20N2.2,
    oddCrossB3P20N3.2, oddCrossB3P20N4.2, oddCrossB3P20N5.2,
    oddCrossB3P20N6.2, oddCrossB3P20N7.2, oddCrossB3P20N8.2,
    oddCrossB3P20N9.2, oddCrossB3P20N10.2, oddCrossB3P20N11.2,
    oddCrossB3P20N12.2, oddCrossB3P20N13.2, oddCrossB3P20N14.2,
    oddCrossB3P20N15.2, oddCrossB3P20N16.2, oddCrossB3P20N17.2,
    oddCrossB3P20N18.2, oddCrossB3P20N19.2, oddCrossB3P20N20.2,
    oddCrossB3P20N21.2, oddCrossB3P20N22.2, oddCrossB3P20N23.2,
    oddCrossB3P20N24.2, oddCrossB3P20N25.2, oddCrossB3P20N26.2,
    oddCrossB3P20N27.2, oddCrossB3P20N28.2, oddCrossB3P20N29.2,
    oddCrossB3P20N30.2, oddCrossB3P20N31.2]

/-- The pair rows of the `32` nodes of panel `20` of the block `3` with the node weights, plus
the bias. -/
def oddCrossPanelLitB3P20 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 20 0 : ℤ) * pairsWide 930 oddCrossLitB3P20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 930 oddCrossLitB3P20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 930 oddCrossLitB3P20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 930 oddCrossLitB3P20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide 930 oddCrossLitB3P20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 930 oddCrossLitB3P20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 930 oddCrossLitB3P20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 930 oddCrossLitB3P20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide 930 oddCrossLitB3P20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 930 oddCrossLitB3P20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 930 oddCrossLitB3P20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 930 oddCrossLitB3P20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide 930 oddCrossLitB3P20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 930 oddCrossLitB3P20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 930 oddCrossLitB3P20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 930 oddCrossLitB3P20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide 930 oddCrossLitB3P20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 930 oddCrossLitB3P20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 930 oddCrossLitB3P20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 930 oddCrossLitB3P20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide 930 oddCrossLitB3P20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 930 oddCrossLitB3P20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 930 oddCrossLitB3P20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 930 oddCrossLitB3P20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide 930 oddCrossLitB3P20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide 930 oddCrossLitB3P20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide 930 oddCrossLitB3P20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide 930 oddCrossLitB3P20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide 930 oddCrossLitB3P20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide 930 oddCrossLitB3P20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide 930 oddCrossLitB3P20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide 930 oddCrossLitB3P20N31 +
      zBias 256 930))

/-- The literal of panel `20` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P20 :
    (oddCrossPanelLitB3P20 : ℤ) = oddCrossPanelSum 3 20 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P20 : ℤ) =
      (gramNodeWeight 20 0 : ℤ) * pairsWide 930 oddCrossLitB3P20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 930 oddCrossLitB3P20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 930 oddCrossLitB3P20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 930 oddCrossLitB3P20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide 930 oddCrossLitB3P20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 930 oddCrossLitB3P20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 930 oddCrossLitB3P20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 930 oddCrossLitB3P20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide 930 oddCrossLitB3P20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 930 oddCrossLitB3P20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 930 oddCrossLitB3P20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 930 oddCrossLitB3P20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide 930 oddCrossLitB3P20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 930 oddCrossLitB3P20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 930 oddCrossLitB3P20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 930 oddCrossLitB3P20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide 930 oddCrossLitB3P20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 930 oddCrossLitB3P20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 930 oddCrossLitB3P20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 930 oddCrossLitB3P20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide 930 oddCrossLitB3P20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 930 oddCrossLitB3P20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 930 oddCrossLitB3P20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 930 oddCrossLitB3P20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide 930 oddCrossLitB3P20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide 930 oddCrossLitB3P20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide 930 oddCrossLitB3P20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide 930 oddCrossLitB3P20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide 930 oddCrossLitB3P20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide 930 oddCrossLitB3P20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide 930 oddCrossLitB3P20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide 930 oddCrossLitB3P20N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P20 : ℤ) =
          (gramNodeWeight 20 0 : ℤ) * pairsWide 930 oddCrossLitB3P20N0 +
          (gramNodeWeight 20 1 : ℤ) * pairsWide 930 oddCrossLitB3P20N1 +
          (gramNodeWeight 20 2 : ℤ) * pairsWide 930 oddCrossLitB3P20N2 +
          (gramNodeWeight 20 3 : ℤ) * pairsWide 930 oddCrossLitB3P20N3 +
          (gramNodeWeight 20 4 : ℤ) * pairsWide 930 oddCrossLitB3P20N4 +
          (gramNodeWeight 20 5 : ℤ) * pairsWide 930 oddCrossLitB3P20N5 +
          (gramNodeWeight 20 6 : ℤ) * pairsWide 930 oddCrossLitB3P20N6 +
          (gramNodeWeight 20 7 : ℤ) * pairsWide 930 oddCrossLitB3P20N7 +
          (gramNodeWeight 20 8 : ℤ) * pairsWide 930 oddCrossLitB3P20N8 +
          (gramNodeWeight 20 9 : ℤ) * pairsWide 930 oddCrossLitB3P20N9 +
          (gramNodeWeight 20 10 : ℤ) * pairsWide 930 oddCrossLitB3P20N10 +
          (gramNodeWeight 20 11 : ℤ) * pairsWide 930 oddCrossLitB3P20N11 +
          (gramNodeWeight 20 12 : ℤ) * pairsWide 930 oddCrossLitB3P20N12 +
          (gramNodeWeight 20 13 : ℤ) * pairsWide 930 oddCrossLitB3P20N13 +
          (gramNodeWeight 20 14 : ℤ) * pairsWide 930 oddCrossLitB3P20N14 +
          (gramNodeWeight 20 15 : ℤ) * pairsWide 930 oddCrossLitB3P20N15 +
          (gramNodeWeight 20 16 : ℤ) * pairsWide 930 oddCrossLitB3P20N16 +
          (gramNodeWeight 20 17 : ℤ) * pairsWide 930 oddCrossLitB3P20N17 +
          (gramNodeWeight 20 18 : ℤ) * pairsWide 930 oddCrossLitB3P20N18 +
          (gramNodeWeight 20 19 : ℤ) * pairsWide 930 oddCrossLitB3P20N19 +
          (gramNodeWeight 20 20 : ℤ) * pairsWide 930 oddCrossLitB3P20N20 +
          (gramNodeWeight 20 21 : ℤ) * pairsWide 930 oddCrossLitB3P20N21 +
          (gramNodeWeight 20 22 : ℤ) * pairsWide 930 oddCrossLitB3P20N22 +
          (gramNodeWeight 20 23 : ℤ) * pairsWide 930 oddCrossLitB3P20N23 +
          (gramNodeWeight 20 24 : ℤ) * pairsWide 930 oddCrossLitB3P20N24 +
          (gramNodeWeight 20 25 : ℤ) * pairsWide 930 oddCrossLitB3P20N25 +
          (gramNodeWeight 20 26 : ℤ) * pairsWide 930 oddCrossLitB3P20N26 +
          (gramNodeWeight 20 27 : ℤ) * pairsWide 930 oddCrossLitB3P20N27 +
          (gramNodeWeight 20 28 : ℤ) * pairsWide 930 oddCrossLitB3P20N28 +
          (gramNodeWeight 20 29 : ℤ) * pairsWide 930 oddCrossLitB3P20N29 +
          (gramNodeWeight 20 30 : ℤ) * pairsWide 930 oddCrossLitB3P20N30 +
          (gramNodeWeight 20 31 : ℤ) * pairsWide 930 oddCrossLitB3P20N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P20N0.1, oddCrossB3P20N1.1, oddCrossB3P20N2.1,
    oddCrossB3P20N3.1, oddCrossB3P20N4.1, oddCrossB3P20N5.1,
    oddCrossB3P20N6.1, oddCrossB3P20N7.1, oddCrossB3P20N8.1,
    oddCrossB3P20N9.1, oddCrossB3P20N10.1, oddCrossB3P20N11.1,
    oddCrossB3P20N12.1, oddCrossB3P20N13.1, oddCrossB3P20N14.1,
    oddCrossB3P20N15.1, oddCrossB3P20N16.1, oddCrossB3P20N17.1,
    oddCrossB3P20N18.1, oddCrossB3P20N19.1, oddCrossB3P20N20.1,
    oddCrossB3P20N21.1, oddCrossB3P20N22.1, oddCrossB3P20N23.1,
    oddCrossB3P20N24.1, oddCrossB3P20N25.1, oddCrossB3P20N26.1,
    oddCrossB3P20N27.1, oddCrossB3P20N28.1, oddCrossB3P20N29.1,
    oddCrossB3P20N30.1, oddCrossB3P20N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
