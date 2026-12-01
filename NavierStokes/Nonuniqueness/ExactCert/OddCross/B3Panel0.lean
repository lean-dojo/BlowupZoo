/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P0A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P0B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P0A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P0B

/-!
# The kernel of the cross pairs of the block `3` on panel `0`

## Motivation

What do the `32` nodes of panel `0` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P0`, `oddCrossAbsB3P0` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P0`, `oddCrossPanelB3P0` (one example): the literal is `oddCrossPanelSum 3 0`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P0A.lean` and `B3P0B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `0` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P0 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 0 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P0N0, oddCrossFlagB3P0N1, oddCrossFlagB3P0N2,
    oddCrossFlagB3P0N3, oddCrossFlagB3P0N4, oddCrossFlagB3P0N5,
    oddCrossFlagB3P0N6, oddCrossFlagB3P0N7, oddCrossFlagB3P0N8,
    oddCrossFlagB3P0N9, oddCrossFlagB3P0N10, oddCrossFlagB3P0N11,
    oddCrossFlagB3P0N12, oddCrossFlagB3P0N13, oddCrossFlagB3P0N14,
    oddCrossFlagB3P0N15, oddCrossFlagB3P0N16, oddCrossFlagB3P0N17,
    oddCrossFlagB3P0N18, oddCrossFlagB3P0N19, oddCrossFlagB3P0N20,
    oddCrossFlagB3P0N21, oddCrossFlagB3P0N22, oddCrossFlagB3P0N23,
    oddCrossFlagB3P0N24, oddCrossFlagB3P0N25, oddCrossFlagB3P0N26,
    oddCrossFlagB3P0N27, oddCrossFlagB3P0N28, oddCrossFlagB3P0N29,
    oddCrossFlagB3P0N30, oddCrossFlagB3P0N31]

/-- At all `32` nodes of panel `0` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P0 : ∀ i < 32, oddCrossAbsOk 3 0 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P0N0.2, oddCrossB3P0N1.2, oddCrossB3P0N2.2,
    oddCrossB3P0N3.2, oddCrossB3P0N4.2, oddCrossB3P0N5.2,
    oddCrossB3P0N6.2, oddCrossB3P0N7.2, oddCrossB3P0N8.2,
    oddCrossB3P0N9.2, oddCrossB3P0N10.2, oddCrossB3P0N11.2,
    oddCrossB3P0N12.2, oddCrossB3P0N13.2, oddCrossB3P0N14.2,
    oddCrossB3P0N15.2, oddCrossB3P0N16.2, oddCrossB3P0N17.2,
    oddCrossB3P0N18.2, oddCrossB3P0N19.2, oddCrossB3P0N20.2,
    oddCrossB3P0N21.2, oddCrossB3P0N22.2, oddCrossB3P0N23.2,
    oddCrossB3P0N24.2, oddCrossB3P0N25.2, oddCrossB3P0N26.2,
    oddCrossB3P0N27.2, oddCrossB3P0N28.2, oddCrossB3P0N29.2,
    oddCrossB3P0N30.2, oddCrossB3P0N31.2]

/-- The pair rows of the `32` nodes of panel `0` of the block `3` with the node weights, plus the
bias. -/
def oddCrossPanelLitB3P0 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 0 0 : ℤ) * pairsWide 930 oddCrossLitB3P0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 930 oddCrossLitB3P0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 930 oddCrossLitB3P0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 930 oddCrossLitB3P0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 930 oddCrossLitB3P0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 930 oddCrossLitB3P0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 930 oddCrossLitB3P0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 930 oddCrossLitB3P0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 930 oddCrossLitB3P0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 930 oddCrossLitB3P0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 930 oddCrossLitB3P0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 930 oddCrossLitB3P0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 930 oddCrossLitB3P0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 930 oddCrossLitB3P0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 930 oddCrossLitB3P0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 930 oddCrossLitB3P0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 930 oddCrossLitB3P0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 930 oddCrossLitB3P0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 930 oddCrossLitB3P0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 930 oddCrossLitB3P0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 930 oddCrossLitB3P0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 930 oddCrossLitB3P0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 930 oddCrossLitB3P0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 930 oddCrossLitB3P0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 930 oddCrossLitB3P0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 930 oddCrossLitB3P0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 930 oddCrossLitB3P0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 930 oddCrossLitB3P0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 930 oddCrossLitB3P0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 930 oddCrossLitB3P0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 930 oddCrossLitB3P0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 930 oddCrossLitB3P0N31 +
      zBias 256 930))

/-- The literal of panel `0` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P0 :
    (oddCrossPanelLitB3P0 : ℤ) = oddCrossPanelSum 3 0 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P0 : ℤ) =
      (gramNodeWeight 0 0 : ℤ) * pairsWide 930 oddCrossLitB3P0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 930 oddCrossLitB3P0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 930 oddCrossLitB3P0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 930 oddCrossLitB3P0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 930 oddCrossLitB3P0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 930 oddCrossLitB3P0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 930 oddCrossLitB3P0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 930 oddCrossLitB3P0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 930 oddCrossLitB3P0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 930 oddCrossLitB3P0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 930 oddCrossLitB3P0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 930 oddCrossLitB3P0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 930 oddCrossLitB3P0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 930 oddCrossLitB3P0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 930 oddCrossLitB3P0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 930 oddCrossLitB3P0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 930 oddCrossLitB3P0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 930 oddCrossLitB3P0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 930 oddCrossLitB3P0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 930 oddCrossLitB3P0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 930 oddCrossLitB3P0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 930 oddCrossLitB3P0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 930 oddCrossLitB3P0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 930 oddCrossLitB3P0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 930 oddCrossLitB3P0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 930 oddCrossLitB3P0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 930 oddCrossLitB3P0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 930 oddCrossLitB3P0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 930 oddCrossLitB3P0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 930 oddCrossLitB3P0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 930 oddCrossLitB3P0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 930 oddCrossLitB3P0N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P0 : ℤ) =
          (gramNodeWeight 0 0 : ℤ) * pairsWide 930 oddCrossLitB3P0N0 +
          (gramNodeWeight 0 1 : ℤ) * pairsWide 930 oddCrossLitB3P0N1 +
          (gramNodeWeight 0 2 : ℤ) * pairsWide 930 oddCrossLitB3P0N2 +
          (gramNodeWeight 0 3 : ℤ) * pairsWide 930 oddCrossLitB3P0N3 +
          (gramNodeWeight 0 4 : ℤ) * pairsWide 930 oddCrossLitB3P0N4 +
          (gramNodeWeight 0 5 : ℤ) * pairsWide 930 oddCrossLitB3P0N5 +
          (gramNodeWeight 0 6 : ℤ) * pairsWide 930 oddCrossLitB3P0N6 +
          (gramNodeWeight 0 7 : ℤ) * pairsWide 930 oddCrossLitB3P0N7 +
          (gramNodeWeight 0 8 : ℤ) * pairsWide 930 oddCrossLitB3P0N8 +
          (gramNodeWeight 0 9 : ℤ) * pairsWide 930 oddCrossLitB3P0N9 +
          (gramNodeWeight 0 10 : ℤ) * pairsWide 930 oddCrossLitB3P0N10 +
          (gramNodeWeight 0 11 : ℤ) * pairsWide 930 oddCrossLitB3P0N11 +
          (gramNodeWeight 0 12 : ℤ) * pairsWide 930 oddCrossLitB3P0N12 +
          (gramNodeWeight 0 13 : ℤ) * pairsWide 930 oddCrossLitB3P0N13 +
          (gramNodeWeight 0 14 : ℤ) * pairsWide 930 oddCrossLitB3P0N14 +
          (gramNodeWeight 0 15 : ℤ) * pairsWide 930 oddCrossLitB3P0N15 +
          (gramNodeWeight 0 16 : ℤ) * pairsWide 930 oddCrossLitB3P0N16 +
          (gramNodeWeight 0 17 : ℤ) * pairsWide 930 oddCrossLitB3P0N17 +
          (gramNodeWeight 0 18 : ℤ) * pairsWide 930 oddCrossLitB3P0N18 +
          (gramNodeWeight 0 19 : ℤ) * pairsWide 930 oddCrossLitB3P0N19 +
          (gramNodeWeight 0 20 : ℤ) * pairsWide 930 oddCrossLitB3P0N20 +
          (gramNodeWeight 0 21 : ℤ) * pairsWide 930 oddCrossLitB3P0N21 +
          (gramNodeWeight 0 22 : ℤ) * pairsWide 930 oddCrossLitB3P0N22 +
          (gramNodeWeight 0 23 : ℤ) * pairsWide 930 oddCrossLitB3P0N23 +
          (gramNodeWeight 0 24 : ℤ) * pairsWide 930 oddCrossLitB3P0N24 +
          (gramNodeWeight 0 25 : ℤ) * pairsWide 930 oddCrossLitB3P0N25 +
          (gramNodeWeight 0 26 : ℤ) * pairsWide 930 oddCrossLitB3P0N26 +
          (gramNodeWeight 0 27 : ℤ) * pairsWide 930 oddCrossLitB3P0N27 +
          (gramNodeWeight 0 28 : ℤ) * pairsWide 930 oddCrossLitB3P0N28 +
          (gramNodeWeight 0 29 : ℤ) * pairsWide 930 oddCrossLitB3P0N29 +
          (gramNodeWeight 0 30 : ℤ) * pairsWide 930 oddCrossLitB3P0N30 +
          (gramNodeWeight 0 31 : ℤ) * pairsWide 930 oddCrossLitB3P0N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P0N0.1, oddCrossB3P0N1.1, oddCrossB3P0N2.1,
    oddCrossB3P0N3.1, oddCrossB3P0N4.1, oddCrossB3P0N5.1,
    oddCrossB3P0N6.1, oddCrossB3P0N7.1, oddCrossB3P0N8.1,
    oddCrossB3P0N9.1, oddCrossB3P0N10.1, oddCrossB3P0N11.1,
    oddCrossB3P0N12.1, oddCrossB3P0N13.1, oddCrossB3P0N14.1,
    oddCrossB3P0N15.1, oddCrossB3P0N16.1, oddCrossB3P0N17.1,
    oddCrossB3P0N18.1, oddCrossB3P0N19.1, oddCrossB3P0N20.1,
    oddCrossB3P0N21.1, oddCrossB3P0N22.1, oddCrossB3P0N23.1,
    oddCrossB3P0N24.1, oddCrossB3P0N25.1, oddCrossB3P0N26.1,
    oddCrossB3P0N27.1, oddCrossB3P0N28.1, oddCrossB3P0N29.1,
    oddCrossB3P0N30.1, oddCrossB3P0N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
