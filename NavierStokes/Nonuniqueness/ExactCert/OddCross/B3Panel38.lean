/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P38A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P38B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P38A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P38B

/-!
# The kernel of the cross pairs of the block `3` on panel `38`

## Motivation

What do the `32` nodes of panel `38` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P38`, `oddCrossAbsB3P38` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P38`, `oddCrossPanelB3P38` (one example): the literal is
  `oddCrossPanelSum 3 38` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P38A.lean` and `B3P38B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `38` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P38 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P38N0, oddCrossFlagB3P38N1, oddCrossFlagB3P38N2,
    oddCrossFlagB3P38N3, oddCrossFlagB3P38N4, oddCrossFlagB3P38N5,
    oddCrossFlagB3P38N6, oddCrossFlagB3P38N7, oddCrossFlagB3P38N8,
    oddCrossFlagB3P38N9, oddCrossFlagB3P38N10, oddCrossFlagB3P38N11,
    oddCrossFlagB3P38N12, oddCrossFlagB3P38N13, oddCrossFlagB3P38N14,
    oddCrossFlagB3P38N15, oddCrossFlagB3P38N16, oddCrossFlagB3P38N17,
    oddCrossFlagB3P38N18, oddCrossFlagB3P38N19, oddCrossFlagB3P38N20,
    oddCrossFlagB3P38N21, oddCrossFlagB3P38N22, oddCrossFlagB3P38N23,
    oddCrossFlagB3P38N24, oddCrossFlagB3P38N25, oddCrossFlagB3P38N26,
    oddCrossFlagB3P38N27, oddCrossFlagB3P38N28, oddCrossFlagB3P38N29,
    oddCrossFlagB3P38N30, oddCrossFlagB3P38N31]

/-- At all `32` nodes of panel `38` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P38 : ∀ i < 32, oddCrossAbsOk 3 38 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P38N0.2, oddCrossB3P38N1.2, oddCrossB3P38N2.2,
    oddCrossB3P38N3.2, oddCrossB3P38N4.2, oddCrossB3P38N5.2,
    oddCrossB3P38N6.2, oddCrossB3P38N7.2, oddCrossB3P38N8.2,
    oddCrossB3P38N9.2, oddCrossB3P38N10.2, oddCrossB3P38N11.2,
    oddCrossB3P38N12.2, oddCrossB3P38N13.2, oddCrossB3P38N14.2,
    oddCrossB3P38N15.2, oddCrossB3P38N16.2, oddCrossB3P38N17.2,
    oddCrossB3P38N18.2, oddCrossB3P38N19.2, oddCrossB3P38N20.2,
    oddCrossB3P38N21.2, oddCrossB3P38N22.2, oddCrossB3P38N23.2,
    oddCrossB3P38N24.2, oddCrossB3P38N25.2, oddCrossB3P38N26.2,
    oddCrossB3P38N27.2, oddCrossB3P38N28.2, oddCrossB3P38N29.2,
    oddCrossB3P38N30.2, oddCrossB3P38N31.2]

/-- The pair rows of the `32` nodes of panel `38` of the block `3` with the node weights, plus
the bias. -/
def oddCrossPanelLitB3P38 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 38 0 : ℤ) * pairsWide 930 oddCrossLitB3P38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 930 oddCrossLitB3P38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 930 oddCrossLitB3P38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 930 oddCrossLitB3P38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 930 oddCrossLitB3P38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 930 oddCrossLitB3P38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 930 oddCrossLitB3P38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 930 oddCrossLitB3P38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 930 oddCrossLitB3P38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 930 oddCrossLitB3P38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 930 oddCrossLitB3P38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 930 oddCrossLitB3P38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 930 oddCrossLitB3P38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 930 oddCrossLitB3P38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 930 oddCrossLitB3P38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 930 oddCrossLitB3P38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 930 oddCrossLitB3P38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 930 oddCrossLitB3P38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 930 oddCrossLitB3P38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 930 oddCrossLitB3P38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 930 oddCrossLitB3P38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 930 oddCrossLitB3P38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 930 oddCrossLitB3P38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 930 oddCrossLitB3P38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 930 oddCrossLitB3P38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 930 oddCrossLitB3P38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 930 oddCrossLitB3P38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 930 oddCrossLitB3P38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 930 oddCrossLitB3P38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 930 oddCrossLitB3P38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 930 oddCrossLitB3P38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 930 oddCrossLitB3P38N31 +
      zBias 256 930))

/-- The literal of panel `38` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P38 :
    (oddCrossPanelLitB3P38 : ℤ) = oddCrossPanelSum 3 38 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P38 : ℤ) =
      (gramNodeWeight 38 0 : ℤ) * pairsWide 930 oddCrossLitB3P38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 930 oddCrossLitB3P38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 930 oddCrossLitB3P38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 930 oddCrossLitB3P38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 930 oddCrossLitB3P38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 930 oddCrossLitB3P38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 930 oddCrossLitB3P38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 930 oddCrossLitB3P38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 930 oddCrossLitB3P38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 930 oddCrossLitB3P38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 930 oddCrossLitB3P38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 930 oddCrossLitB3P38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 930 oddCrossLitB3P38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 930 oddCrossLitB3P38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 930 oddCrossLitB3P38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 930 oddCrossLitB3P38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 930 oddCrossLitB3P38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 930 oddCrossLitB3P38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 930 oddCrossLitB3P38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 930 oddCrossLitB3P38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 930 oddCrossLitB3P38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 930 oddCrossLitB3P38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 930 oddCrossLitB3P38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 930 oddCrossLitB3P38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 930 oddCrossLitB3P38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 930 oddCrossLitB3P38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 930 oddCrossLitB3P38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 930 oddCrossLitB3P38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 930 oddCrossLitB3P38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 930 oddCrossLitB3P38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 930 oddCrossLitB3P38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 930 oddCrossLitB3P38N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P38 : ℤ) =
          (gramNodeWeight 38 0 : ℤ) * pairsWide 930 oddCrossLitB3P38N0 +
          (gramNodeWeight 38 1 : ℤ) * pairsWide 930 oddCrossLitB3P38N1 +
          (gramNodeWeight 38 2 : ℤ) * pairsWide 930 oddCrossLitB3P38N2 +
          (gramNodeWeight 38 3 : ℤ) * pairsWide 930 oddCrossLitB3P38N3 +
          (gramNodeWeight 38 4 : ℤ) * pairsWide 930 oddCrossLitB3P38N4 +
          (gramNodeWeight 38 5 : ℤ) * pairsWide 930 oddCrossLitB3P38N5 +
          (gramNodeWeight 38 6 : ℤ) * pairsWide 930 oddCrossLitB3P38N6 +
          (gramNodeWeight 38 7 : ℤ) * pairsWide 930 oddCrossLitB3P38N7 +
          (gramNodeWeight 38 8 : ℤ) * pairsWide 930 oddCrossLitB3P38N8 +
          (gramNodeWeight 38 9 : ℤ) * pairsWide 930 oddCrossLitB3P38N9 +
          (gramNodeWeight 38 10 : ℤ) * pairsWide 930 oddCrossLitB3P38N10 +
          (gramNodeWeight 38 11 : ℤ) * pairsWide 930 oddCrossLitB3P38N11 +
          (gramNodeWeight 38 12 : ℤ) * pairsWide 930 oddCrossLitB3P38N12 +
          (gramNodeWeight 38 13 : ℤ) * pairsWide 930 oddCrossLitB3P38N13 +
          (gramNodeWeight 38 14 : ℤ) * pairsWide 930 oddCrossLitB3P38N14 +
          (gramNodeWeight 38 15 : ℤ) * pairsWide 930 oddCrossLitB3P38N15 +
          (gramNodeWeight 38 16 : ℤ) * pairsWide 930 oddCrossLitB3P38N16 +
          (gramNodeWeight 38 17 : ℤ) * pairsWide 930 oddCrossLitB3P38N17 +
          (gramNodeWeight 38 18 : ℤ) * pairsWide 930 oddCrossLitB3P38N18 +
          (gramNodeWeight 38 19 : ℤ) * pairsWide 930 oddCrossLitB3P38N19 +
          (gramNodeWeight 38 20 : ℤ) * pairsWide 930 oddCrossLitB3P38N20 +
          (gramNodeWeight 38 21 : ℤ) * pairsWide 930 oddCrossLitB3P38N21 +
          (gramNodeWeight 38 22 : ℤ) * pairsWide 930 oddCrossLitB3P38N22 +
          (gramNodeWeight 38 23 : ℤ) * pairsWide 930 oddCrossLitB3P38N23 +
          (gramNodeWeight 38 24 : ℤ) * pairsWide 930 oddCrossLitB3P38N24 +
          (gramNodeWeight 38 25 : ℤ) * pairsWide 930 oddCrossLitB3P38N25 +
          (gramNodeWeight 38 26 : ℤ) * pairsWide 930 oddCrossLitB3P38N26 +
          (gramNodeWeight 38 27 : ℤ) * pairsWide 930 oddCrossLitB3P38N27 +
          (gramNodeWeight 38 28 : ℤ) * pairsWide 930 oddCrossLitB3P38N28 +
          (gramNodeWeight 38 29 : ℤ) * pairsWide 930 oddCrossLitB3P38N29 +
          (gramNodeWeight 38 30 : ℤ) * pairsWide 930 oddCrossLitB3P38N30 +
          (gramNodeWeight 38 31 : ℤ) * pairsWide 930 oddCrossLitB3P38N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P38N0.1, oddCrossB3P38N1.1, oddCrossB3P38N2.1,
    oddCrossB3P38N3.1, oddCrossB3P38N4.1, oddCrossB3P38N5.1,
    oddCrossB3P38N6.1, oddCrossB3P38N7.1, oddCrossB3P38N8.1,
    oddCrossB3P38N9.1, oddCrossB3P38N10.1, oddCrossB3P38N11.1,
    oddCrossB3P38N12.1, oddCrossB3P38N13.1, oddCrossB3P38N14.1,
    oddCrossB3P38N15.1, oddCrossB3P38N16.1, oddCrossB3P38N17.1,
    oddCrossB3P38N18.1, oddCrossB3P38N19.1, oddCrossB3P38N20.1,
    oddCrossB3P38N21.1, oddCrossB3P38N22.1, oddCrossB3P38N23.1,
    oddCrossB3P38N24.1, oddCrossB3P38N25.1, oddCrossB3P38N26.1,
    oddCrossB3P38N27.1, oddCrossB3P38N28.1, oddCrossB3P38N29.1,
    oddCrossB3P38N30.1, oddCrossB3P38N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
