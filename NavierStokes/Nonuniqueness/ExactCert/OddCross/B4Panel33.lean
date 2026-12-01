/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P33A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P33B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P33A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P33B

/-!
# The kernel of the cross pairs of the block `4` on panel `33`

## Motivation

What do the `32` nodes of panel `33` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P33`, `oddCrossAbsB4P33` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P33`, `oddCrossPanelB4P33` (one example): the literal is
  `oddCrossPanelSum 4 33` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P33A.lean` and `B4P33B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `33` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P33 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P33N0, oddCrossFlagB4P33N1, oddCrossFlagB4P33N2,
    oddCrossFlagB4P33N3, oddCrossFlagB4P33N4, oddCrossFlagB4P33N5,
    oddCrossFlagB4P33N6, oddCrossFlagB4P33N7, oddCrossFlagB4P33N8,
    oddCrossFlagB4P33N9, oddCrossFlagB4P33N10, oddCrossFlagB4P33N11,
    oddCrossFlagB4P33N12, oddCrossFlagB4P33N13, oddCrossFlagB4P33N14,
    oddCrossFlagB4P33N15, oddCrossFlagB4P33N16, oddCrossFlagB4P33N17,
    oddCrossFlagB4P33N18, oddCrossFlagB4P33N19, oddCrossFlagB4P33N20,
    oddCrossFlagB4P33N21, oddCrossFlagB4P33N22, oddCrossFlagB4P33N23,
    oddCrossFlagB4P33N24, oddCrossFlagB4P33N25, oddCrossFlagB4P33N26,
    oddCrossFlagB4P33N27, oddCrossFlagB4P33N28, oddCrossFlagB4P33N29,
    oddCrossFlagB4P33N30, oddCrossFlagB4P33N31]

/-- At all `32` nodes of panel `33` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P33 : ∀ i < 32, oddCrossAbsOk 4 33 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P33N0.2, oddCrossB4P33N1.2, oddCrossB4P33N2.2,
    oddCrossB4P33N3.2, oddCrossB4P33N4.2, oddCrossB4P33N5.2,
    oddCrossB4P33N6.2, oddCrossB4P33N7.2, oddCrossB4P33N8.2,
    oddCrossB4P33N9.2, oddCrossB4P33N10.2, oddCrossB4P33N11.2,
    oddCrossB4P33N12.2, oddCrossB4P33N13.2, oddCrossB4P33N14.2,
    oddCrossB4P33N15.2, oddCrossB4P33N16.2, oddCrossB4P33N17.2,
    oddCrossB4P33N18.2, oddCrossB4P33N19.2, oddCrossB4P33N20.2,
    oddCrossB4P33N21.2, oddCrossB4P33N22.2, oddCrossB4P33N23.2,
    oddCrossB4P33N24.2, oddCrossB4P33N25.2, oddCrossB4P33N26.2,
    oddCrossB4P33N27.2, oddCrossB4P33N28.2, oddCrossB4P33N29.2,
    oddCrossB4P33N30.2, oddCrossB4P33N31.2]

/-- The pair rows of the `32` nodes of panel `33` of the block `4` with the node weights, plus
the bias. -/
def oddCrossPanelLitB4P33 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 33 0 : ℤ) * pairsWide 930 oddCrossLitB4P33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 930 oddCrossLitB4P33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 930 oddCrossLitB4P33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 930 oddCrossLitB4P33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide 930 oddCrossLitB4P33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 930 oddCrossLitB4P33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 930 oddCrossLitB4P33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 930 oddCrossLitB4P33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide 930 oddCrossLitB4P33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 930 oddCrossLitB4P33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 930 oddCrossLitB4P33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 930 oddCrossLitB4P33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide 930 oddCrossLitB4P33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 930 oddCrossLitB4P33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 930 oddCrossLitB4P33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 930 oddCrossLitB4P33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide 930 oddCrossLitB4P33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 930 oddCrossLitB4P33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 930 oddCrossLitB4P33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 930 oddCrossLitB4P33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide 930 oddCrossLitB4P33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 930 oddCrossLitB4P33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 930 oddCrossLitB4P33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 930 oddCrossLitB4P33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide 930 oddCrossLitB4P33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 930 oddCrossLitB4P33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 930 oddCrossLitB4P33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 930 oddCrossLitB4P33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide 930 oddCrossLitB4P33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 930 oddCrossLitB4P33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 930 oddCrossLitB4P33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 930 oddCrossLitB4P33N31 +
      zBias 256 930))

/-- The literal of panel `33` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P33 :
    (oddCrossPanelLitB4P33 : ℤ) = oddCrossPanelSum 4 33 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P33 : ℤ) =
      (gramNodeWeight 33 0 : ℤ) * pairsWide 930 oddCrossLitB4P33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 930 oddCrossLitB4P33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 930 oddCrossLitB4P33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 930 oddCrossLitB4P33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide 930 oddCrossLitB4P33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 930 oddCrossLitB4P33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 930 oddCrossLitB4P33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 930 oddCrossLitB4P33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide 930 oddCrossLitB4P33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 930 oddCrossLitB4P33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 930 oddCrossLitB4P33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 930 oddCrossLitB4P33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide 930 oddCrossLitB4P33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 930 oddCrossLitB4P33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 930 oddCrossLitB4P33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 930 oddCrossLitB4P33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide 930 oddCrossLitB4P33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 930 oddCrossLitB4P33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 930 oddCrossLitB4P33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 930 oddCrossLitB4P33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide 930 oddCrossLitB4P33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 930 oddCrossLitB4P33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 930 oddCrossLitB4P33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 930 oddCrossLitB4P33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide 930 oddCrossLitB4P33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 930 oddCrossLitB4P33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 930 oddCrossLitB4P33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 930 oddCrossLitB4P33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide 930 oddCrossLitB4P33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 930 oddCrossLitB4P33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 930 oddCrossLitB4P33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 930 oddCrossLitB4P33N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P33 : ℤ) =
          (gramNodeWeight 33 0 : ℤ) * pairsWide 930 oddCrossLitB4P33N0 +
          (gramNodeWeight 33 1 : ℤ) * pairsWide 930 oddCrossLitB4P33N1 +
          (gramNodeWeight 33 2 : ℤ) * pairsWide 930 oddCrossLitB4P33N2 +
          (gramNodeWeight 33 3 : ℤ) * pairsWide 930 oddCrossLitB4P33N3 +
          (gramNodeWeight 33 4 : ℤ) * pairsWide 930 oddCrossLitB4P33N4 +
          (gramNodeWeight 33 5 : ℤ) * pairsWide 930 oddCrossLitB4P33N5 +
          (gramNodeWeight 33 6 : ℤ) * pairsWide 930 oddCrossLitB4P33N6 +
          (gramNodeWeight 33 7 : ℤ) * pairsWide 930 oddCrossLitB4P33N7 +
          (gramNodeWeight 33 8 : ℤ) * pairsWide 930 oddCrossLitB4P33N8 +
          (gramNodeWeight 33 9 : ℤ) * pairsWide 930 oddCrossLitB4P33N9 +
          (gramNodeWeight 33 10 : ℤ) * pairsWide 930 oddCrossLitB4P33N10 +
          (gramNodeWeight 33 11 : ℤ) * pairsWide 930 oddCrossLitB4P33N11 +
          (gramNodeWeight 33 12 : ℤ) * pairsWide 930 oddCrossLitB4P33N12 +
          (gramNodeWeight 33 13 : ℤ) * pairsWide 930 oddCrossLitB4P33N13 +
          (gramNodeWeight 33 14 : ℤ) * pairsWide 930 oddCrossLitB4P33N14 +
          (gramNodeWeight 33 15 : ℤ) * pairsWide 930 oddCrossLitB4P33N15 +
          (gramNodeWeight 33 16 : ℤ) * pairsWide 930 oddCrossLitB4P33N16 +
          (gramNodeWeight 33 17 : ℤ) * pairsWide 930 oddCrossLitB4P33N17 +
          (gramNodeWeight 33 18 : ℤ) * pairsWide 930 oddCrossLitB4P33N18 +
          (gramNodeWeight 33 19 : ℤ) * pairsWide 930 oddCrossLitB4P33N19 +
          (gramNodeWeight 33 20 : ℤ) * pairsWide 930 oddCrossLitB4P33N20 +
          (gramNodeWeight 33 21 : ℤ) * pairsWide 930 oddCrossLitB4P33N21 +
          (gramNodeWeight 33 22 : ℤ) * pairsWide 930 oddCrossLitB4P33N22 +
          (gramNodeWeight 33 23 : ℤ) * pairsWide 930 oddCrossLitB4P33N23 +
          (gramNodeWeight 33 24 : ℤ) * pairsWide 930 oddCrossLitB4P33N24 +
          (gramNodeWeight 33 25 : ℤ) * pairsWide 930 oddCrossLitB4P33N25 +
          (gramNodeWeight 33 26 : ℤ) * pairsWide 930 oddCrossLitB4P33N26 +
          (gramNodeWeight 33 27 : ℤ) * pairsWide 930 oddCrossLitB4P33N27 +
          (gramNodeWeight 33 28 : ℤ) * pairsWide 930 oddCrossLitB4P33N28 +
          (gramNodeWeight 33 29 : ℤ) * pairsWide 930 oddCrossLitB4P33N29 +
          (gramNodeWeight 33 30 : ℤ) * pairsWide 930 oddCrossLitB4P33N30 +
          (gramNodeWeight 33 31 : ℤ) * pairsWide 930 oddCrossLitB4P33N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P33N0.1, oddCrossB4P33N1.1, oddCrossB4P33N2.1,
    oddCrossB4P33N3.1, oddCrossB4P33N4.1, oddCrossB4P33N5.1,
    oddCrossB4P33N6.1, oddCrossB4P33N7.1, oddCrossB4P33N8.1,
    oddCrossB4P33N9.1, oddCrossB4P33N10.1, oddCrossB4P33N11.1,
    oddCrossB4P33N12.1, oddCrossB4P33N13.1, oddCrossB4P33N14.1,
    oddCrossB4P33N15.1, oddCrossB4P33N16.1, oddCrossB4P33N17.1,
    oddCrossB4P33N18.1, oddCrossB4P33N19.1, oddCrossB4P33N20.1,
    oddCrossB4P33N21.1, oddCrossB4P33N22.1, oddCrossB4P33N23.1,
    oddCrossB4P33N24.1, oddCrossB4P33N25.1, oddCrossB4P33N26.1,
    oddCrossB4P33N27.1, oddCrossB4P33N28.1, oddCrossB4P33N29.1,
    oddCrossB4P33N30.1, oddCrossB4P33N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
