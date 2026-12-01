/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P27A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P27B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P27A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P27B

/-!
# The kernel of the cross pairs of the block `3` on panel `27`

## Motivation

What do the `32` nodes of panel `27` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P27`, `oddCrossAbsB3P27` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P27`, `oddCrossPanelB3P27` (one example): the literal is
  `oddCrossPanelSum 3 27` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P27A.lean` and `B3P27B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `27` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P27 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P27N0, oddCrossFlagB3P27N1, oddCrossFlagB3P27N2,
    oddCrossFlagB3P27N3, oddCrossFlagB3P27N4, oddCrossFlagB3P27N5,
    oddCrossFlagB3P27N6, oddCrossFlagB3P27N7, oddCrossFlagB3P27N8,
    oddCrossFlagB3P27N9, oddCrossFlagB3P27N10, oddCrossFlagB3P27N11,
    oddCrossFlagB3P27N12, oddCrossFlagB3P27N13, oddCrossFlagB3P27N14,
    oddCrossFlagB3P27N15, oddCrossFlagB3P27N16, oddCrossFlagB3P27N17,
    oddCrossFlagB3P27N18, oddCrossFlagB3P27N19, oddCrossFlagB3P27N20,
    oddCrossFlagB3P27N21, oddCrossFlagB3P27N22, oddCrossFlagB3P27N23,
    oddCrossFlagB3P27N24, oddCrossFlagB3P27N25, oddCrossFlagB3P27N26,
    oddCrossFlagB3P27N27, oddCrossFlagB3P27N28, oddCrossFlagB3P27N29,
    oddCrossFlagB3P27N30, oddCrossFlagB3P27N31]

/-- At all `32` nodes of panel `27` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P27 : ∀ i < 32, oddCrossAbsOk 3 27 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P27N0.2, oddCrossB3P27N1.2, oddCrossB3P27N2.2,
    oddCrossB3P27N3.2, oddCrossB3P27N4.2, oddCrossB3P27N5.2,
    oddCrossB3P27N6.2, oddCrossB3P27N7.2, oddCrossB3P27N8.2,
    oddCrossB3P27N9.2, oddCrossB3P27N10.2, oddCrossB3P27N11.2,
    oddCrossB3P27N12.2, oddCrossB3P27N13.2, oddCrossB3P27N14.2,
    oddCrossB3P27N15.2, oddCrossB3P27N16.2, oddCrossB3P27N17.2,
    oddCrossB3P27N18.2, oddCrossB3P27N19.2, oddCrossB3P27N20.2,
    oddCrossB3P27N21.2, oddCrossB3P27N22.2, oddCrossB3P27N23.2,
    oddCrossB3P27N24.2, oddCrossB3P27N25.2, oddCrossB3P27N26.2,
    oddCrossB3P27N27.2, oddCrossB3P27N28.2, oddCrossB3P27N29.2,
    oddCrossB3P27N30.2, oddCrossB3P27N31.2]

/-- The pair rows of the `32` nodes of panel `27` of the block `3` with the node weights, plus
the bias. -/
def oddCrossPanelLitB3P27 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 27 0 : ℤ) * pairsWide 930 oddCrossLitB3P27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 930 oddCrossLitB3P27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 930 oddCrossLitB3P27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 930 oddCrossLitB3P27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide 930 oddCrossLitB3P27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 930 oddCrossLitB3P27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 930 oddCrossLitB3P27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 930 oddCrossLitB3P27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide 930 oddCrossLitB3P27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 930 oddCrossLitB3P27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 930 oddCrossLitB3P27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 930 oddCrossLitB3P27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide 930 oddCrossLitB3P27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 930 oddCrossLitB3P27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 930 oddCrossLitB3P27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 930 oddCrossLitB3P27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide 930 oddCrossLitB3P27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 930 oddCrossLitB3P27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 930 oddCrossLitB3P27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 930 oddCrossLitB3P27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide 930 oddCrossLitB3P27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 930 oddCrossLitB3P27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 930 oddCrossLitB3P27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 930 oddCrossLitB3P27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide 930 oddCrossLitB3P27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide 930 oddCrossLitB3P27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide 930 oddCrossLitB3P27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide 930 oddCrossLitB3P27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide 930 oddCrossLitB3P27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide 930 oddCrossLitB3P27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide 930 oddCrossLitB3P27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide 930 oddCrossLitB3P27N31 +
      zBias 256 930))

/-- The literal of panel `27` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P27 :
    (oddCrossPanelLitB3P27 : ℤ) = oddCrossPanelSum 3 27 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P27 : ℤ) =
      (gramNodeWeight 27 0 : ℤ) * pairsWide 930 oddCrossLitB3P27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 930 oddCrossLitB3P27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 930 oddCrossLitB3P27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 930 oddCrossLitB3P27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide 930 oddCrossLitB3P27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 930 oddCrossLitB3P27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 930 oddCrossLitB3P27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 930 oddCrossLitB3P27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide 930 oddCrossLitB3P27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 930 oddCrossLitB3P27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 930 oddCrossLitB3P27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 930 oddCrossLitB3P27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide 930 oddCrossLitB3P27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 930 oddCrossLitB3P27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 930 oddCrossLitB3P27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 930 oddCrossLitB3P27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide 930 oddCrossLitB3P27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 930 oddCrossLitB3P27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 930 oddCrossLitB3P27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 930 oddCrossLitB3P27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide 930 oddCrossLitB3P27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 930 oddCrossLitB3P27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 930 oddCrossLitB3P27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 930 oddCrossLitB3P27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide 930 oddCrossLitB3P27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide 930 oddCrossLitB3P27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide 930 oddCrossLitB3P27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide 930 oddCrossLitB3P27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide 930 oddCrossLitB3P27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide 930 oddCrossLitB3P27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide 930 oddCrossLitB3P27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide 930 oddCrossLitB3P27N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P27 : ℤ) =
          (gramNodeWeight 27 0 : ℤ) * pairsWide 930 oddCrossLitB3P27N0 +
          (gramNodeWeight 27 1 : ℤ) * pairsWide 930 oddCrossLitB3P27N1 +
          (gramNodeWeight 27 2 : ℤ) * pairsWide 930 oddCrossLitB3P27N2 +
          (gramNodeWeight 27 3 : ℤ) * pairsWide 930 oddCrossLitB3P27N3 +
          (gramNodeWeight 27 4 : ℤ) * pairsWide 930 oddCrossLitB3P27N4 +
          (gramNodeWeight 27 5 : ℤ) * pairsWide 930 oddCrossLitB3P27N5 +
          (gramNodeWeight 27 6 : ℤ) * pairsWide 930 oddCrossLitB3P27N6 +
          (gramNodeWeight 27 7 : ℤ) * pairsWide 930 oddCrossLitB3P27N7 +
          (gramNodeWeight 27 8 : ℤ) * pairsWide 930 oddCrossLitB3P27N8 +
          (gramNodeWeight 27 9 : ℤ) * pairsWide 930 oddCrossLitB3P27N9 +
          (gramNodeWeight 27 10 : ℤ) * pairsWide 930 oddCrossLitB3P27N10 +
          (gramNodeWeight 27 11 : ℤ) * pairsWide 930 oddCrossLitB3P27N11 +
          (gramNodeWeight 27 12 : ℤ) * pairsWide 930 oddCrossLitB3P27N12 +
          (gramNodeWeight 27 13 : ℤ) * pairsWide 930 oddCrossLitB3P27N13 +
          (gramNodeWeight 27 14 : ℤ) * pairsWide 930 oddCrossLitB3P27N14 +
          (gramNodeWeight 27 15 : ℤ) * pairsWide 930 oddCrossLitB3P27N15 +
          (gramNodeWeight 27 16 : ℤ) * pairsWide 930 oddCrossLitB3P27N16 +
          (gramNodeWeight 27 17 : ℤ) * pairsWide 930 oddCrossLitB3P27N17 +
          (gramNodeWeight 27 18 : ℤ) * pairsWide 930 oddCrossLitB3P27N18 +
          (gramNodeWeight 27 19 : ℤ) * pairsWide 930 oddCrossLitB3P27N19 +
          (gramNodeWeight 27 20 : ℤ) * pairsWide 930 oddCrossLitB3P27N20 +
          (gramNodeWeight 27 21 : ℤ) * pairsWide 930 oddCrossLitB3P27N21 +
          (gramNodeWeight 27 22 : ℤ) * pairsWide 930 oddCrossLitB3P27N22 +
          (gramNodeWeight 27 23 : ℤ) * pairsWide 930 oddCrossLitB3P27N23 +
          (gramNodeWeight 27 24 : ℤ) * pairsWide 930 oddCrossLitB3P27N24 +
          (gramNodeWeight 27 25 : ℤ) * pairsWide 930 oddCrossLitB3P27N25 +
          (gramNodeWeight 27 26 : ℤ) * pairsWide 930 oddCrossLitB3P27N26 +
          (gramNodeWeight 27 27 : ℤ) * pairsWide 930 oddCrossLitB3P27N27 +
          (gramNodeWeight 27 28 : ℤ) * pairsWide 930 oddCrossLitB3P27N28 +
          (gramNodeWeight 27 29 : ℤ) * pairsWide 930 oddCrossLitB3P27N29 +
          (gramNodeWeight 27 30 : ℤ) * pairsWide 930 oddCrossLitB3P27N30 +
          (gramNodeWeight 27 31 : ℤ) * pairsWide 930 oddCrossLitB3P27N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P27N0.1, oddCrossB3P27N1.1, oddCrossB3P27N2.1,
    oddCrossB3P27N3.1, oddCrossB3P27N4.1, oddCrossB3P27N5.1,
    oddCrossB3P27N6.1, oddCrossB3P27N7.1, oddCrossB3P27N8.1,
    oddCrossB3P27N9.1, oddCrossB3P27N10.1, oddCrossB3P27N11.1,
    oddCrossB3P27N12.1, oddCrossB3P27N13.1, oddCrossB3P27N14.1,
    oddCrossB3P27N15.1, oddCrossB3P27N16.1, oddCrossB3P27N17.1,
    oddCrossB3P27N18.1, oddCrossB3P27N19.1, oddCrossB3P27N20.1,
    oddCrossB3P27N21.1, oddCrossB3P27N22.1, oddCrossB3P27N23.1,
    oddCrossB3P27N24.1, oddCrossB3P27N25.1, oddCrossB3P27N26.1,
    oddCrossB3P27N27.1, oddCrossB3P27N28.1, oddCrossB3P27N29.1,
    oddCrossB3P27N30.1, oddCrossB3P27N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
