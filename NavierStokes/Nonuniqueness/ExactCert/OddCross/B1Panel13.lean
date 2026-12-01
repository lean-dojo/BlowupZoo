/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P13A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P13B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P13A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P13B

/-!
# The kernel of the cross pairs of the block `1` on panel `13`

## Motivation

What do the `32` nodes of panel `13` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `5` to `9`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB1P13`, `oddCrossAbsB1P13` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB1P13`, `oddCrossPanelB1P13` (one example): the literal is
  `oddCrossPanelSum 1 13` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B1P13A.lean` and `B1P13B.lean`. `B1Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `13` the output of `oddCrossOut 1` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB1P13 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 1 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB1P13N0, oddCrossFlagB1P13N1, oddCrossFlagB1P13N2,
    oddCrossFlagB1P13N3, oddCrossFlagB1P13N4, oddCrossFlagB1P13N5,
    oddCrossFlagB1P13N6, oddCrossFlagB1P13N7, oddCrossFlagB1P13N8,
    oddCrossFlagB1P13N9, oddCrossFlagB1P13N10, oddCrossFlagB1P13N11,
    oddCrossFlagB1P13N12, oddCrossFlagB1P13N13, oddCrossFlagB1P13N14,
    oddCrossFlagB1P13N15, oddCrossFlagB1P13N16, oddCrossFlagB1P13N17,
    oddCrossFlagB1P13N18, oddCrossFlagB1P13N19, oddCrossFlagB1P13N20,
    oddCrossFlagB1P13N21, oddCrossFlagB1P13N22, oddCrossFlagB1P13N23,
    oddCrossFlagB1P13N24, oddCrossFlagB1P13N25, oddCrossFlagB1P13N26,
    oddCrossFlagB1P13N27, oddCrossFlagB1P13N28, oddCrossFlagB1P13N29,
    oddCrossFlagB1P13N30, oddCrossFlagB1P13N31]

/-- At all `32` nodes of panel `13` the sums of the coefficients of the table rows of the five
stored fields of the block `1` pass their test. -/
theorem oddCrossAbsB1P13 : ∀ i < 32, oddCrossAbsOk 1 13 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB1P13N0.2, oddCrossB1P13N1.2, oddCrossB1P13N2.2,
    oddCrossB1P13N3.2, oddCrossB1P13N4.2, oddCrossB1P13N5.2,
    oddCrossB1P13N6.2, oddCrossB1P13N7.2, oddCrossB1P13N8.2,
    oddCrossB1P13N9.2, oddCrossB1P13N10.2, oddCrossB1P13N11.2,
    oddCrossB1P13N12.2, oddCrossB1P13N13.2, oddCrossB1P13N14.2,
    oddCrossB1P13N15.2, oddCrossB1P13N16.2, oddCrossB1P13N17.2,
    oddCrossB1P13N18.2, oddCrossB1P13N19.2, oddCrossB1P13N20.2,
    oddCrossB1P13N21.2, oddCrossB1P13N22.2, oddCrossB1P13N23.2,
    oddCrossB1P13N24.2, oddCrossB1P13N25.2, oddCrossB1P13N26.2,
    oddCrossB1P13N27.2, oddCrossB1P13N28.2, oddCrossB1P13N29.2,
    oddCrossB1P13N30.2, oddCrossB1P13N31.2]

/-- The pair rows of the `32` nodes of panel `13` of the block `1` with the node weights, plus
the bias. -/
def oddCrossPanelLitB1P13 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 13 0 : ℤ) * pairsWide 930 oddCrossLitB1P13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide 930 oddCrossLitB1P13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide 930 oddCrossLitB1P13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide 930 oddCrossLitB1P13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide 930 oddCrossLitB1P13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide 930 oddCrossLitB1P13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide 930 oddCrossLitB1P13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide 930 oddCrossLitB1P13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide 930 oddCrossLitB1P13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide 930 oddCrossLitB1P13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide 930 oddCrossLitB1P13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide 930 oddCrossLitB1P13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide 930 oddCrossLitB1P13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide 930 oddCrossLitB1P13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide 930 oddCrossLitB1P13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide 930 oddCrossLitB1P13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide 930 oddCrossLitB1P13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 930 oddCrossLitB1P13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 930 oddCrossLitB1P13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 930 oddCrossLitB1P13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide 930 oddCrossLitB1P13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 930 oddCrossLitB1P13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 930 oddCrossLitB1P13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 930 oddCrossLitB1P13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide 930 oddCrossLitB1P13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 930 oddCrossLitB1P13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 930 oddCrossLitB1P13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 930 oddCrossLitB1P13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide 930 oddCrossLitB1P13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 930 oddCrossLitB1P13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 930 oddCrossLitB1P13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 930 oddCrossLitB1P13N31 +
      zBias 256 930))

/-- The literal of panel `13` of the block `1` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB1P13 :
    (oddCrossPanelLitB1P13 : ℤ) = oddCrossPanelSum 1 13 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB1P13 : ℤ) =
      (gramNodeWeight 13 0 : ℤ) * pairsWide 930 oddCrossLitB1P13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide 930 oddCrossLitB1P13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide 930 oddCrossLitB1P13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide 930 oddCrossLitB1P13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide 930 oddCrossLitB1P13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide 930 oddCrossLitB1P13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide 930 oddCrossLitB1P13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide 930 oddCrossLitB1P13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide 930 oddCrossLitB1P13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide 930 oddCrossLitB1P13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide 930 oddCrossLitB1P13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide 930 oddCrossLitB1P13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide 930 oddCrossLitB1P13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide 930 oddCrossLitB1P13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide 930 oddCrossLitB1P13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide 930 oddCrossLitB1P13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide 930 oddCrossLitB1P13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 930 oddCrossLitB1P13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 930 oddCrossLitB1P13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 930 oddCrossLitB1P13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide 930 oddCrossLitB1P13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 930 oddCrossLitB1P13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 930 oddCrossLitB1P13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 930 oddCrossLitB1P13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide 930 oddCrossLitB1P13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 930 oddCrossLitB1P13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 930 oddCrossLitB1P13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 930 oddCrossLitB1P13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide 930 oddCrossLitB1P13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 930 oddCrossLitB1P13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 930 oddCrossLitB1P13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 930 oddCrossLitB1P13N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB1P13 : ℤ) =
          (gramNodeWeight 13 0 : ℤ) * pairsWide 930 oddCrossLitB1P13N0 +
          (gramNodeWeight 13 1 : ℤ) * pairsWide 930 oddCrossLitB1P13N1 +
          (gramNodeWeight 13 2 : ℤ) * pairsWide 930 oddCrossLitB1P13N2 +
          (gramNodeWeight 13 3 : ℤ) * pairsWide 930 oddCrossLitB1P13N3 +
          (gramNodeWeight 13 4 : ℤ) * pairsWide 930 oddCrossLitB1P13N4 +
          (gramNodeWeight 13 5 : ℤ) * pairsWide 930 oddCrossLitB1P13N5 +
          (gramNodeWeight 13 6 : ℤ) * pairsWide 930 oddCrossLitB1P13N6 +
          (gramNodeWeight 13 7 : ℤ) * pairsWide 930 oddCrossLitB1P13N7 +
          (gramNodeWeight 13 8 : ℤ) * pairsWide 930 oddCrossLitB1P13N8 +
          (gramNodeWeight 13 9 : ℤ) * pairsWide 930 oddCrossLitB1P13N9 +
          (gramNodeWeight 13 10 : ℤ) * pairsWide 930 oddCrossLitB1P13N10 +
          (gramNodeWeight 13 11 : ℤ) * pairsWide 930 oddCrossLitB1P13N11 +
          (gramNodeWeight 13 12 : ℤ) * pairsWide 930 oddCrossLitB1P13N12 +
          (gramNodeWeight 13 13 : ℤ) * pairsWide 930 oddCrossLitB1P13N13 +
          (gramNodeWeight 13 14 : ℤ) * pairsWide 930 oddCrossLitB1P13N14 +
          (gramNodeWeight 13 15 : ℤ) * pairsWide 930 oddCrossLitB1P13N15 +
          (gramNodeWeight 13 16 : ℤ) * pairsWide 930 oddCrossLitB1P13N16 +
          (gramNodeWeight 13 17 : ℤ) * pairsWide 930 oddCrossLitB1P13N17 +
          (gramNodeWeight 13 18 : ℤ) * pairsWide 930 oddCrossLitB1P13N18 +
          (gramNodeWeight 13 19 : ℤ) * pairsWide 930 oddCrossLitB1P13N19 +
          (gramNodeWeight 13 20 : ℤ) * pairsWide 930 oddCrossLitB1P13N20 +
          (gramNodeWeight 13 21 : ℤ) * pairsWide 930 oddCrossLitB1P13N21 +
          (gramNodeWeight 13 22 : ℤ) * pairsWide 930 oddCrossLitB1P13N22 +
          (gramNodeWeight 13 23 : ℤ) * pairsWide 930 oddCrossLitB1P13N23 +
          (gramNodeWeight 13 24 : ℤ) * pairsWide 930 oddCrossLitB1P13N24 +
          (gramNodeWeight 13 25 : ℤ) * pairsWide 930 oddCrossLitB1P13N25 +
          (gramNodeWeight 13 26 : ℤ) * pairsWide 930 oddCrossLitB1P13N26 +
          (gramNodeWeight 13 27 : ℤ) * pairsWide 930 oddCrossLitB1P13N27 +
          (gramNodeWeight 13 28 : ℤ) * pairsWide 930 oddCrossLitB1P13N28 +
          (gramNodeWeight 13 29 : ℤ) * pairsWide 930 oddCrossLitB1P13N29 +
          (gramNodeWeight 13 30 : ℤ) * pairsWide 930 oddCrossLitB1P13N30 +
          (gramNodeWeight 13 31 : ℤ) * pairsWide 930 oddCrossLitB1P13N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB1P13N0.1, oddCrossB1P13N1.1, oddCrossB1P13N2.1,
    oddCrossB1P13N3.1, oddCrossB1P13N4.1, oddCrossB1P13N5.1,
    oddCrossB1P13N6.1, oddCrossB1P13N7.1, oddCrossB1P13N8.1,
    oddCrossB1P13N9.1, oddCrossB1P13N10.1, oddCrossB1P13N11.1,
    oddCrossB1P13N12.1, oddCrossB1P13N13.1, oddCrossB1P13N14.1,
    oddCrossB1P13N15.1, oddCrossB1P13N16.1, oddCrossB1P13N17.1,
    oddCrossB1P13N18.1, oddCrossB1P13N19.1, oddCrossB1P13N20.1,
    oddCrossB1P13N21.1, oddCrossB1P13N22.1, oddCrossB1P13N23.1,
    oddCrossB1P13N24.1, oddCrossB1P13N25.1, oddCrossB1P13N26.1,
    oddCrossB1P13N27.1, oddCrossB1P13N28.1, oddCrossB1P13N29.1,
    oddCrossB1P13N30.1, oddCrossB1P13N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
