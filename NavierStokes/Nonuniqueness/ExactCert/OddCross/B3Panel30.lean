/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P30A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P30B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P30A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P30B

/-!
# The kernel of the cross pairs of the block `3` on panel `30`

## Motivation

What do the `32` nodes of panel `30` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P30`, `oddCrossAbsB3P30` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P30`, `oddCrossPanelB3P30` (one example): the literal is
  `oddCrossPanelSum 3 30` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P30A.lean` and `B3P30B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `30` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P30 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P30N0, oddCrossFlagB3P30N1, oddCrossFlagB3P30N2,
    oddCrossFlagB3P30N3, oddCrossFlagB3P30N4, oddCrossFlagB3P30N5,
    oddCrossFlagB3P30N6, oddCrossFlagB3P30N7, oddCrossFlagB3P30N8,
    oddCrossFlagB3P30N9, oddCrossFlagB3P30N10, oddCrossFlagB3P30N11,
    oddCrossFlagB3P30N12, oddCrossFlagB3P30N13, oddCrossFlagB3P30N14,
    oddCrossFlagB3P30N15, oddCrossFlagB3P30N16, oddCrossFlagB3P30N17,
    oddCrossFlagB3P30N18, oddCrossFlagB3P30N19, oddCrossFlagB3P30N20,
    oddCrossFlagB3P30N21, oddCrossFlagB3P30N22, oddCrossFlagB3P30N23,
    oddCrossFlagB3P30N24, oddCrossFlagB3P30N25, oddCrossFlagB3P30N26,
    oddCrossFlagB3P30N27, oddCrossFlagB3P30N28, oddCrossFlagB3P30N29,
    oddCrossFlagB3P30N30, oddCrossFlagB3P30N31]

/-- At all `32` nodes of panel `30` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P30 : ∀ i < 32, oddCrossAbsOk 3 30 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P30N0.2, oddCrossB3P30N1.2, oddCrossB3P30N2.2,
    oddCrossB3P30N3.2, oddCrossB3P30N4.2, oddCrossB3P30N5.2,
    oddCrossB3P30N6.2, oddCrossB3P30N7.2, oddCrossB3P30N8.2,
    oddCrossB3P30N9.2, oddCrossB3P30N10.2, oddCrossB3P30N11.2,
    oddCrossB3P30N12.2, oddCrossB3P30N13.2, oddCrossB3P30N14.2,
    oddCrossB3P30N15.2, oddCrossB3P30N16.2, oddCrossB3P30N17.2,
    oddCrossB3P30N18.2, oddCrossB3P30N19.2, oddCrossB3P30N20.2,
    oddCrossB3P30N21.2, oddCrossB3P30N22.2, oddCrossB3P30N23.2,
    oddCrossB3P30N24.2, oddCrossB3P30N25.2, oddCrossB3P30N26.2,
    oddCrossB3P30N27.2, oddCrossB3P30N28.2, oddCrossB3P30N29.2,
    oddCrossB3P30N30.2, oddCrossB3P30N31.2]

/-- The pair rows of the `32` nodes of panel `30` of the block `3` with the node weights, plus
the bias. -/
def oddCrossPanelLitB3P30 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 30 0 : ℤ) * pairsWide 930 oddCrossLitB3P30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 930 oddCrossLitB3P30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 930 oddCrossLitB3P30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 930 oddCrossLitB3P30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide 930 oddCrossLitB3P30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 930 oddCrossLitB3P30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 930 oddCrossLitB3P30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 930 oddCrossLitB3P30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide 930 oddCrossLitB3P30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 930 oddCrossLitB3P30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 930 oddCrossLitB3P30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 930 oddCrossLitB3P30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide 930 oddCrossLitB3P30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 930 oddCrossLitB3P30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 930 oddCrossLitB3P30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 930 oddCrossLitB3P30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide 930 oddCrossLitB3P30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 930 oddCrossLitB3P30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 930 oddCrossLitB3P30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 930 oddCrossLitB3P30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide 930 oddCrossLitB3P30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 930 oddCrossLitB3P30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 930 oddCrossLitB3P30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 930 oddCrossLitB3P30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide 930 oddCrossLitB3P30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 930 oddCrossLitB3P30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 930 oddCrossLitB3P30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 930 oddCrossLitB3P30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide 930 oddCrossLitB3P30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 930 oddCrossLitB3P30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 930 oddCrossLitB3P30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 930 oddCrossLitB3P30N31 +
      zBias 256 930))

/-- The literal of panel `30` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P30 :
    (oddCrossPanelLitB3P30 : ℤ) = oddCrossPanelSum 3 30 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P30 : ℤ) =
      (gramNodeWeight 30 0 : ℤ) * pairsWide 930 oddCrossLitB3P30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 930 oddCrossLitB3P30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 930 oddCrossLitB3P30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 930 oddCrossLitB3P30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide 930 oddCrossLitB3P30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 930 oddCrossLitB3P30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 930 oddCrossLitB3P30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 930 oddCrossLitB3P30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide 930 oddCrossLitB3P30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 930 oddCrossLitB3P30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 930 oddCrossLitB3P30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 930 oddCrossLitB3P30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide 930 oddCrossLitB3P30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 930 oddCrossLitB3P30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 930 oddCrossLitB3P30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 930 oddCrossLitB3P30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide 930 oddCrossLitB3P30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 930 oddCrossLitB3P30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 930 oddCrossLitB3P30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 930 oddCrossLitB3P30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide 930 oddCrossLitB3P30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 930 oddCrossLitB3P30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 930 oddCrossLitB3P30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 930 oddCrossLitB3P30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide 930 oddCrossLitB3P30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 930 oddCrossLitB3P30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 930 oddCrossLitB3P30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 930 oddCrossLitB3P30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide 930 oddCrossLitB3P30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 930 oddCrossLitB3P30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 930 oddCrossLitB3P30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 930 oddCrossLitB3P30N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P30 : ℤ) =
          (gramNodeWeight 30 0 : ℤ) * pairsWide 930 oddCrossLitB3P30N0 +
          (gramNodeWeight 30 1 : ℤ) * pairsWide 930 oddCrossLitB3P30N1 +
          (gramNodeWeight 30 2 : ℤ) * pairsWide 930 oddCrossLitB3P30N2 +
          (gramNodeWeight 30 3 : ℤ) * pairsWide 930 oddCrossLitB3P30N3 +
          (gramNodeWeight 30 4 : ℤ) * pairsWide 930 oddCrossLitB3P30N4 +
          (gramNodeWeight 30 5 : ℤ) * pairsWide 930 oddCrossLitB3P30N5 +
          (gramNodeWeight 30 6 : ℤ) * pairsWide 930 oddCrossLitB3P30N6 +
          (gramNodeWeight 30 7 : ℤ) * pairsWide 930 oddCrossLitB3P30N7 +
          (gramNodeWeight 30 8 : ℤ) * pairsWide 930 oddCrossLitB3P30N8 +
          (gramNodeWeight 30 9 : ℤ) * pairsWide 930 oddCrossLitB3P30N9 +
          (gramNodeWeight 30 10 : ℤ) * pairsWide 930 oddCrossLitB3P30N10 +
          (gramNodeWeight 30 11 : ℤ) * pairsWide 930 oddCrossLitB3P30N11 +
          (gramNodeWeight 30 12 : ℤ) * pairsWide 930 oddCrossLitB3P30N12 +
          (gramNodeWeight 30 13 : ℤ) * pairsWide 930 oddCrossLitB3P30N13 +
          (gramNodeWeight 30 14 : ℤ) * pairsWide 930 oddCrossLitB3P30N14 +
          (gramNodeWeight 30 15 : ℤ) * pairsWide 930 oddCrossLitB3P30N15 +
          (gramNodeWeight 30 16 : ℤ) * pairsWide 930 oddCrossLitB3P30N16 +
          (gramNodeWeight 30 17 : ℤ) * pairsWide 930 oddCrossLitB3P30N17 +
          (gramNodeWeight 30 18 : ℤ) * pairsWide 930 oddCrossLitB3P30N18 +
          (gramNodeWeight 30 19 : ℤ) * pairsWide 930 oddCrossLitB3P30N19 +
          (gramNodeWeight 30 20 : ℤ) * pairsWide 930 oddCrossLitB3P30N20 +
          (gramNodeWeight 30 21 : ℤ) * pairsWide 930 oddCrossLitB3P30N21 +
          (gramNodeWeight 30 22 : ℤ) * pairsWide 930 oddCrossLitB3P30N22 +
          (gramNodeWeight 30 23 : ℤ) * pairsWide 930 oddCrossLitB3P30N23 +
          (gramNodeWeight 30 24 : ℤ) * pairsWide 930 oddCrossLitB3P30N24 +
          (gramNodeWeight 30 25 : ℤ) * pairsWide 930 oddCrossLitB3P30N25 +
          (gramNodeWeight 30 26 : ℤ) * pairsWide 930 oddCrossLitB3P30N26 +
          (gramNodeWeight 30 27 : ℤ) * pairsWide 930 oddCrossLitB3P30N27 +
          (gramNodeWeight 30 28 : ℤ) * pairsWide 930 oddCrossLitB3P30N28 +
          (gramNodeWeight 30 29 : ℤ) * pairsWide 930 oddCrossLitB3P30N29 +
          (gramNodeWeight 30 30 : ℤ) * pairsWide 930 oddCrossLitB3P30N30 +
          (gramNodeWeight 30 31 : ℤ) * pairsWide 930 oddCrossLitB3P30N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P30N0.1, oddCrossB3P30N1.1, oddCrossB3P30N2.1,
    oddCrossB3P30N3.1, oddCrossB3P30N4.1, oddCrossB3P30N5.1,
    oddCrossB3P30N6.1, oddCrossB3P30N7.1, oddCrossB3P30N8.1,
    oddCrossB3P30N9.1, oddCrossB3P30N10.1, oddCrossB3P30N11.1,
    oddCrossB3P30N12.1, oddCrossB3P30N13.1, oddCrossB3P30N14.1,
    oddCrossB3P30N15.1, oddCrossB3P30N16.1, oddCrossB3P30N17.1,
    oddCrossB3P30N18.1, oddCrossB3P30N19.1, oddCrossB3P30N20.1,
    oddCrossB3P30N21.1, oddCrossB3P30N22.1, oddCrossB3P30N23.1,
    oddCrossB3P30N24.1, oddCrossB3P30N25.1, oddCrossB3P30N26.1,
    oddCrossB3P30N27.1, oddCrossB3P30N28.1, oddCrossB3P30N29.1,
    oddCrossB3P30N30.1, oddCrossB3P30N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
