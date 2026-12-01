/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P5A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P5B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P5A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P5B

/-!
# The kernel of the cross pairs of the block `3` on panel `5`

## Motivation

What do the `32` nodes of panel `5` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P5`, `oddCrossAbsB3P5` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P5`, `oddCrossPanelB3P5` (one example): the literal is `oddCrossPanelSum 3 5`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P5A.lean` and `B3P5B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `5` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P5 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P5N0, oddCrossFlagB3P5N1, oddCrossFlagB3P5N2,
    oddCrossFlagB3P5N3, oddCrossFlagB3P5N4, oddCrossFlagB3P5N5,
    oddCrossFlagB3P5N6, oddCrossFlagB3P5N7, oddCrossFlagB3P5N8,
    oddCrossFlagB3P5N9, oddCrossFlagB3P5N10, oddCrossFlagB3P5N11,
    oddCrossFlagB3P5N12, oddCrossFlagB3P5N13, oddCrossFlagB3P5N14,
    oddCrossFlagB3P5N15, oddCrossFlagB3P5N16, oddCrossFlagB3P5N17,
    oddCrossFlagB3P5N18, oddCrossFlagB3P5N19, oddCrossFlagB3P5N20,
    oddCrossFlagB3P5N21, oddCrossFlagB3P5N22, oddCrossFlagB3P5N23,
    oddCrossFlagB3P5N24, oddCrossFlagB3P5N25, oddCrossFlagB3P5N26,
    oddCrossFlagB3P5N27, oddCrossFlagB3P5N28, oddCrossFlagB3P5N29,
    oddCrossFlagB3P5N30, oddCrossFlagB3P5N31]

/-- At all `32` nodes of panel `5` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P5 : ∀ i < 32, oddCrossAbsOk 3 5 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P5N0.2, oddCrossB3P5N1.2, oddCrossB3P5N2.2,
    oddCrossB3P5N3.2, oddCrossB3P5N4.2, oddCrossB3P5N5.2,
    oddCrossB3P5N6.2, oddCrossB3P5N7.2, oddCrossB3P5N8.2,
    oddCrossB3P5N9.2, oddCrossB3P5N10.2, oddCrossB3P5N11.2,
    oddCrossB3P5N12.2, oddCrossB3P5N13.2, oddCrossB3P5N14.2,
    oddCrossB3P5N15.2, oddCrossB3P5N16.2, oddCrossB3P5N17.2,
    oddCrossB3P5N18.2, oddCrossB3P5N19.2, oddCrossB3P5N20.2,
    oddCrossB3P5N21.2, oddCrossB3P5N22.2, oddCrossB3P5N23.2,
    oddCrossB3P5N24.2, oddCrossB3P5N25.2, oddCrossB3P5N26.2,
    oddCrossB3P5N27.2, oddCrossB3P5N28.2, oddCrossB3P5N29.2,
    oddCrossB3P5N30.2, oddCrossB3P5N31.2]

/-- The pair rows of the `32` nodes of panel `5` of the block `3` with the node weights, plus the
bias. -/
def oddCrossPanelLitB3P5 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 5 0 : ℤ) * pairsWide 930 oddCrossLitB3P5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 930 oddCrossLitB3P5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 930 oddCrossLitB3P5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 930 oddCrossLitB3P5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide 930 oddCrossLitB3P5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 930 oddCrossLitB3P5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 930 oddCrossLitB3P5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 930 oddCrossLitB3P5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide 930 oddCrossLitB3P5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 930 oddCrossLitB3P5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 930 oddCrossLitB3P5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 930 oddCrossLitB3P5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide 930 oddCrossLitB3P5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 930 oddCrossLitB3P5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 930 oddCrossLitB3P5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 930 oddCrossLitB3P5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide 930 oddCrossLitB3P5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 930 oddCrossLitB3P5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 930 oddCrossLitB3P5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 930 oddCrossLitB3P5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide 930 oddCrossLitB3P5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 930 oddCrossLitB3P5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 930 oddCrossLitB3P5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 930 oddCrossLitB3P5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide 930 oddCrossLitB3P5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide 930 oddCrossLitB3P5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide 930 oddCrossLitB3P5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide 930 oddCrossLitB3P5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide 930 oddCrossLitB3P5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide 930 oddCrossLitB3P5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide 930 oddCrossLitB3P5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide 930 oddCrossLitB3P5N31 +
      zBias 256 930))

/-- The literal of panel `5` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P5 :
    (oddCrossPanelLitB3P5 : ℤ) = oddCrossPanelSum 3 5 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P5 : ℤ) =
      (gramNodeWeight 5 0 : ℤ) * pairsWide 930 oddCrossLitB3P5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 930 oddCrossLitB3P5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 930 oddCrossLitB3P5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 930 oddCrossLitB3P5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide 930 oddCrossLitB3P5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 930 oddCrossLitB3P5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 930 oddCrossLitB3P5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 930 oddCrossLitB3P5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide 930 oddCrossLitB3P5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 930 oddCrossLitB3P5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 930 oddCrossLitB3P5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 930 oddCrossLitB3P5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide 930 oddCrossLitB3P5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 930 oddCrossLitB3P5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 930 oddCrossLitB3P5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 930 oddCrossLitB3P5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide 930 oddCrossLitB3P5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 930 oddCrossLitB3P5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 930 oddCrossLitB3P5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 930 oddCrossLitB3P5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide 930 oddCrossLitB3P5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 930 oddCrossLitB3P5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 930 oddCrossLitB3P5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 930 oddCrossLitB3P5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide 930 oddCrossLitB3P5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide 930 oddCrossLitB3P5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide 930 oddCrossLitB3P5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide 930 oddCrossLitB3P5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide 930 oddCrossLitB3P5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide 930 oddCrossLitB3P5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide 930 oddCrossLitB3P5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide 930 oddCrossLitB3P5N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P5 : ℤ) =
          (gramNodeWeight 5 0 : ℤ) * pairsWide 930 oddCrossLitB3P5N0 +
          (gramNodeWeight 5 1 : ℤ) * pairsWide 930 oddCrossLitB3P5N1 +
          (gramNodeWeight 5 2 : ℤ) * pairsWide 930 oddCrossLitB3P5N2 +
          (gramNodeWeight 5 3 : ℤ) * pairsWide 930 oddCrossLitB3P5N3 +
          (gramNodeWeight 5 4 : ℤ) * pairsWide 930 oddCrossLitB3P5N4 +
          (gramNodeWeight 5 5 : ℤ) * pairsWide 930 oddCrossLitB3P5N5 +
          (gramNodeWeight 5 6 : ℤ) * pairsWide 930 oddCrossLitB3P5N6 +
          (gramNodeWeight 5 7 : ℤ) * pairsWide 930 oddCrossLitB3P5N7 +
          (gramNodeWeight 5 8 : ℤ) * pairsWide 930 oddCrossLitB3P5N8 +
          (gramNodeWeight 5 9 : ℤ) * pairsWide 930 oddCrossLitB3P5N9 +
          (gramNodeWeight 5 10 : ℤ) * pairsWide 930 oddCrossLitB3P5N10 +
          (gramNodeWeight 5 11 : ℤ) * pairsWide 930 oddCrossLitB3P5N11 +
          (gramNodeWeight 5 12 : ℤ) * pairsWide 930 oddCrossLitB3P5N12 +
          (gramNodeWeight 5 13 : ℤ) * pairsWide 930 oddCrossLitB3P5N13 +
          (gramNodeWeight 5 14 : ℤ) * pairsWide 930 oddCrossLitB3P5N14 +
          (gramNodeWeight 5 15 : ℤ) * pairsWide 930 oddCrossLitB3P5N15 +
          (gramNodeWeight 5 16 : ℤ) * pairsWide 930 oddCrossLitB3P5N16 +
          (gramNodeWeight 5 17 : ℤ) * pairsWide 930 oddCrossLitB3P5N17 +
          (gramNodeWeight 5 18 : ℤ) * pairsWide 930 oddCrossLitB3P5N18 +
          (gramNodeWeight 5 19 : ℤ) * pairsWide 930 oddCrossLitB3P5N19 +
          (gramNodeWeight 5 20 : ℤ) * pairsWide 930 oddCrossLitB3P5N20 +
          (gramNodeWeight 5 21 : ℤ) * pairsWide 930 oddCrossLitB3P5N21 +
          (gramNodeWeight 5 22 : ℤ) * pairsWide 930 oddCrossLitB3P5N22 +
          (gramNodeWeight 5 23 : ℤ) * pairsWide 930 oddCrossLitB3P5N23 +
          (gramNodeWeight 5 24 : ℤ) * pairsWide 930 oddCrossLitB3P5N24 +
          (gramNodeWeight 5 25 : ℤ) * pairsWide 930 oddCrossLitB3P5N25 +
          (gramNodeWeight 5 26 : ℤ) * pairsWide 930 oddCrossLitB3P5N26 +
          (gramNodeWeight 5 27 : ℤ) * pairsWide 930 oddCrossLitB3P5N27 +
          (gramNodeWeight 5 28 : ℤ) * pairsWide 930 oddCrossLitB3P5N28 +
          (gramNodeWeight 5 29 : ℤ) * pairsWide 930 oddCrossLitB3P5N29 +
          (gramNodeWeight 5 30 : ℤ) * pairsWide 930 oddCrossLitB3P5N30 +
          (gramNodeWeight 5 31 : ℤ) * pairsWide 930 oddCrossLitB3P5N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P5N0.1, oddCrossB3P5N1.1, oddCrossB3P5N2.1,
    oddCrossB3P5N3.1, oddCrossB3P5N4.1, oddCrossB3P5N5.1,
    oddCrossB3P5N6.1, oddCrossB3P5N7.1, oddCrossB3P5N8.1,
    oddCrossB3P5N9.1, oddCrossB3P5N10.1, oddCrossB3P5N11.1,
    oddCrossB3P5N12.1, oddCrossB3P5N13.1, oddCrossB3P5N14.1,
    oddCrossB3P5N15.1, oddCrossB3P5N16.1, oddCrossB3P5N17.1,
    oddCrossB3P5N18.1, oddCrossB3P5N19.1, oddCrossB3P5N20.1,
    oddCrossB3P5N21.1, oddCrossB3P5N22.1, oddCrossB3P5N23.1,
    oddCrossB3P5N24.1, oddCrossB3P5N25.1, oddCrossB3P5N26.1,
    oddCrossB3P5N27.1, oddCrossB3P5N28.1, oddCrossB3P5N29.1,
    oddCrossB3P5N30.1, oddCrossB3P5N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
