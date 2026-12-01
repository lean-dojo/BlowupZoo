/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P4A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P4B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P4A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P4B

/-!
# The kernel of the cross pairs of the block `3` on panel `4`

## Motivation

What do the `32` nodes of panel `4` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P4`, `oddCrossAbsB3P4` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P4`, `oddCrossPanelB3P4` (one example): the literal is `oddCrossPanelSum 3 4`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P4A.lean` and `B3P4B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `4` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P4 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 4 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P4N0, oddCrossFlagB3P4N1, oddCrossFlagB3P4N2,
    oddCrossFlagB3P4N3, oddCrossFlagB3P4N4, oddCrossFlagB3P4N5,
    oddCrossFlagB3P4N6, oddCrossFlagB3P4N7, oddCrossFlagB3P4N8,
    oddCrossFlagB3P4N9, oddCrossFlagB3P4N10, oddCrossFlagB3P4N11,
    oddCrossFlagB3P4N12, oddCrossFlagB3P4N13, oddCrossFlagB3P4N14,
    oddCrossFlagB3P4N15, oddCrossFlagB3P4N16, oddCrossFlagB3P4N17,
    oddCrossFlagB3P4N18, oddCrossFlagB3P4N19, oddCrossFlagB3P4N20,
    oddCrossFlagB3P4N21, oddCrossFlagB3P4N22, oddCrossFlagB3P4N23,
    oddCrossFlagB3P4N24, oddCrossFlagB3P4N25, oddCrossFlagB3P4N26,
    oddCrossFlagB3P4N27, oddCrossFlagB3P4N28, oddCrossFlagB3P4N29,
    oddCrossFlagB3P4N30, oddCrossFlagB3P4N31]

/-- At all `32` nodes of panel `4` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P4 : ∀ i < 32, oddCrossAbsOk 3 4 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P4N0.2, oddCrossB3P4N1.2, oddCrossB3P4N2.2,
    oddCrossB3P4N3.2, oddCrossB3P4N4.2, oddCrossB3P4N5.2,
    oddCrossB3P4N6.2, oddCrossB3P4N7.2, oddCrossB3P4N8.2,
    oddCrossB3P4N9.2, oddCrossB3P4N10.2, oddCrossB3P4N11.2,
    oddCrossB3P4N12.2, oddCrossB3P4N13.2, oddCrossB3P4N14.2,
    oddCrossB3P4N15.2, oddCrossB3P4N16.2, oddCrossB3P4N17.2,
    oddCrossB3P4N18.2, oddCrossB3P4N19.2, oddCrossB3P4N20.2,
    oddCrossB3P4N21.2, oddCrossB3P4N22.2, oddCrossB3P4N23.2,
    oddCrossB3P4N24.2, oddCrossB3P4N25.2, oddCrossB3P4N26.2,
    oddCrossB3P4N27.2, oddCrossB3P4N28.2, oddCrossB3P4N29.2,
    oddCrossB3P4N30.2, oddCrossB3P4N31.2]

/-- The pair rows of the `32` nodes of panel `4` of the block `3` with the node weights, plus the
bias. -/
def oddCrossPanelLitB3P4 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 4 0 : ℤ) * pairsWide 930 oddCrossLitB3P4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide 930 oddCrossLitB3P4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide 930 oddCrossLitB3P4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide 930 oddCrossLitB3P4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide 930 oddCrossLitB3P4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide 930 oddCrossLitB3P4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide 930 oddCrossLitB3P4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide 930 oddCrossLitB3P4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide 930 oddCrossLitB3P4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 930 oddCrossLitB3P4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 930 oddCrossLitB3P4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 930 oddCrossLitB3P4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide 930 oddCrossLitB3P4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 930 oddCrossLitB3P4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 930 oddCrossLitB3P4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 930 oddCrossLitB3P4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide 930 oddCrossLitB3P4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 930 oddCrossLitB3P4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 930 oddCrossLitB3P4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 930 oddCrossLitB3P4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide 930 oddCrossLitB3P4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 930 oddCrossLitB3P4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 930 oddCrossLitB3P4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 930 oddCrossLitB3P4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide 930 oddCrossLitB3P4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 930 oddCrossLitB3P4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 930 oddCrossLitB3P4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 930 oddCrossLitB3P4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide 930 oddCrossLitB3P4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 930 oddCrossLitB3P4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 930 oddCrossLitB3P4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 930 oddCrossLitB3P4N31 +
      zBias 256 930))

/-- The literal of panel `4` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P4 :
    (oddCrossPanelLitB3P4 : ℤ) = oddCrossPanelSum 3 4 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P4 : ℤ) =
      (gramNodeWeight 4 0 : ℤ) * pairsWide 930 oddCrossLitB3P4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide 930 oddCrossLitB3P4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide 930 oddCrossLitB3P4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide 930 oddCrossLitB3P4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide 930 oddCrossLitB3P4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide 930 oddCrossLitB3P4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide 930 oddCrossLitB3P4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide 930 oddCrossLitB3P4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide 930 oddCrossLitB3P4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 930 oddCrossLitB3P4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 930 oddCrossLitB3P4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 930 oddCrossLitB3P4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide 930 oddCrossLitB3P4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 930 oddCrossLitB3P4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 930 oddCrossLitB3P4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 930 oddCrossLitB3P4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide 930 oddCrossLitB3P4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 930 oddCrossLitB3P4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 930 oddCrossLitB3P4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 930 oddCrossLitB3P4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide 930 oddCrossLitB3P4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 930 oddCrossLitB3P4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 930 oddCrossLitB3P4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 930 oddCrossLitB3P4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide 930 oddCrossLitB3P4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 930 oddCrossLitB3P4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 930 oddCrossLitB3P4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 930 oddCrossLitB3P4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide 930 oddCrossLitB3P4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 930 oddCrossLitB3P4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 930 oddCrossLitB3P4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 930 oddCrossLitB3P4N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P4 : ℤ) =
          (gramNodeWeight 4 0 : ℤ) * pairsWide 930 oddCrossLitB3P4N0 +
          (gramNodeWeight 4 1 : ℤ) * pairsWide 930 oddCrossLitB3P4N1 +
          (gramNodeWeight 4 2 : ℤ) * pairsWide 930 oddCrossLitB3P4N2 +
          (gramNodeWeight 4 3 : ℤ) * pairsWide 930 oddCrossLitB3P4N3 +
          (gramNodeWeight 4 4 : ℤ) * pairsWide 930 oddCrossLitB3P4N4 +
          (gramNodeWeight 4 5 : ℤ) * pairsWide 930 oddCrossLitB3P4N5 +
          (gramNodeWeight 4 6 : ℤ) * pairsWide 930 oddCrossLitB3P4N6 +
          (gramNodeWeight 4 7 : ℤ) * pairsWide 930 oddCrossLitB3P4N7 +
          (gramNodeWeight 4 8 : ℤ) * pairsWide 930 oddCrossLitB3P4N8 +
          (gramNodeWeight 4 9 : ℤ) * pairsWide 930 oddCrossLitB3P4N9 +
          (gramNodeWeight 4 10 : ℤ) * pairsWide 930 oddCrossLitB3P4N10 +
          (gramNodeWeight 4 11 : ℤ) * pairsWide 930 oddCrossLitB3P4N11 +
          (gramNodeWeight 4 12 : ℤ) * pairsWide 930 oddCrossLitB3P4N12 +
          (gramNodeWeight 4 13 : ℤ) * pairsWide 930 oddCrossLitB3P4N13 +
          (gramNodeWeight 4 14 : ℤ) * pairsWide 930 oddCrossLitB3P4N14 +
          (gramNodeWeight 4 15 : ℤ) * pairsWide 930 oddCrossLitB3P4N15 +
          (gramNodeWeight 4 16 : ℤ) * pairsWide 930 oddCrossLitB3P4N16 +
          (gramNodeWeight 4 17 : ℤ) * pairsWide 930 oddCrossLitB3P4N17 +
          (gramNodeWeight 4 18 : ℤ) * pairsWide 930 oddCrossLitB3P4N18 +
          (gramNodeWeight 4 19 : ℤ) * pairsWide 930 oddCrossLitB3P4N19 +
          (gramNodeWeight 4 20 : ℤ) * pairsWide 930 oddCrossLitB3P4N20 +
          (gramNodeWeight 4 21 : ℤ) * pairsWide 930 oddCrossLitB3P4N21 +
          (gramNodeWeight 4 22 : ℤ) * pairsWide 930 oddCrossLitB3P4N22 +
          (gramNodeWeight 4 23 : ℤ) * pairsWide 930 oddCrossLitB3P4N23 +
          (gramNodeWeight 4 24 : ℤ) * pairsWide 930 oddCrossLitB3P4N24 +
          (gramNodeWeight 4 25 : ℤ) * pairsWide 930 oddCrossLitB3P4N25 +
          (gramNodeWeight 4 26 : ℤ) * pairsWide 930 oddCrossLitB3P4N26 +
          (gramNodeWeight 4 27 : ℤ) * pairsWide 930 oddCrossLitB3P4N27 +
          (gramNodeWeight 4 28 : ℤ) * pairsWide 930 oddCrossLitB3P4N28 +
          (gramNodeWeight 4 29 : ℤ) * pairsWide 930 oddCrossLitB3P4N29 +
          (gramNodeWeight 4 30 : ℤ) * pairsWide 930 oddCrossLitB3P4N30 +
          (gramNodeWeight 4 31 : ℤ) * pairsWide 930 oddCrossLitB3P4N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P4N0.1, oddCrossB3P4N1.1, oddCrossB3P4N2.1,
    oddCrossB3P4N3.1, oddCrossB3P4N4.1, oddCrossB3P4N5.1,
    oddCrossB3P4N6.1, oddCrossB3P4N7.1, oddCrossB3P4N8.1,
    oddCrossB3P4N9.1, oddCrossB3P4N10.1, oddCrossB3P4N11.1,
    oddCrossB3P4N12.1, oddCrossB3P4N13.1, oddCrossB3P4N14.1,
    oddCrossB3P4N15.1, oddCrossB3P4N16.1, oddCrossB3P4N17.1,
    oddCrossB3P4N18.1, oddCrossB3P4N19.1, oddCrossB3P4N20.1,
    oddCrossB3P4N21.1, oddCrossB3P4N22.1, oddCrossB3P4N23.1,
    oddCrossB3P4N24.1, oddCrossB3P4N25.1, oddCrossB3P4N26.1,
    oddCrossB3P4N27.1, oddCrossB3P4N28.1, oddCrossB3P4N29.1,
    oddCrossB3P4N30.1, oddCrossB3P4N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
