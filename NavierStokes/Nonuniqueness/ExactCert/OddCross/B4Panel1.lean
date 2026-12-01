/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P1A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P1B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P1A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P1B

/-!
# The kernel of the cross pairs of the block `4` on panel `1`

## Motivation

What do the `32` nodes of panel `1` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P1`, `oddCrossAbsB4P1` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P1`, `oddCrossPanelB4P1` (one example): the literal is `oddCrossPanelSum 4 1`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P1A.lean` and `B4P1B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `1` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P1 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P1N0, oddCrossFlagB4P1N1, oddCrossFlagB4P1N2,
    oddCrossFlagB4P1N3, oddCrossFlagB4P1N4, oddCrossFlagB4P1N5,
    oddCrossFlagB4P1N6, oddCrossFlagB4P1N7, oddCrossFlagB4P1N8,
    oddCrossFlagB4P1N9, oddCrossFlagB4P1N10, oddCrossFlagB4P1N11,
    oddCrossFlagB4P1N12, oddCrossFlagB4P1N13, oddCrossFlagB4P1N14,
    oddCrossFlagB4P1N15, oddCrossFlagB4P1N16, oddCrossFlagB4P1N17,
    oddCrossFlagB4P1N18, oddCrossFlagB4P1N19, oddCrossFlagB4P1N20,
    oddCrossFlagB4P1N21, oddCrossFlagB4P1N22, oddCrossFlagB4P1N23,
    oddCrossFlagB4P1N24, oddCrossFlagB4P1N25, oddCrossFlagB4P1N26,
    oddCrossFlagB4P1N27, oddCrossFlagB4P1N28, oddCrossFlagB4P1N29,
    oddCrossFlagB4P1N30, oddCrossFlagB4P1N31]

/-- At all `32` nodes of panel `1` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P1 : ∀ i < 32, oddCrossAbsOk 4 1 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P1N0.2, oddCrossB4P1N1.2, oddCrossB4P1N2.2,
    oddCrossB4P1N3.2, oddCrossB4P1N4.2, oddCrossB4P1N5.2,
    oddCrossB4P1N6.2, oddCrossB4P1N7.2, oddCrossB4P1N8.2,
    oddCrossB4P1N9.2, oddCrossB4P1N10.2, oddCrossB4P1N11.2,
    oddCrossB4P1N12.2, oddCrossB4P1N13.2, oddCrossB4P1N14.2,
    oddCrossB4P1N15.2, oddCrossB4P1N16.2, oddCrossB4P1N17.2,
    oddCrossB4P1N18.2, oddCrossB4P1N19.2, oddCrossB4P1N20.2,
    oddCrossB4P1N21.2, oddCrossB4P1N22.2, oddCrossB4P1N23.2,
    oddCrossB4P1N24.2, oddCrossB4P1N25.2, oddCrossB4P1N26.2,
    oddCrossB4P1N27.2, oddCrossB4P1N28.2, oddCrossB4P1N29.2,
    oddCrossB4P1N30.2, oddCrossB4P1N31.2]

/-- The pair rows of the `32` nodes of panel `1` of the block `4` with the node weights, plus the
bias. -/
def oddCrossPanelLitB4P1 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 1 0 : ℤ) * pairsWide 930 oddCrossLitB4P1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 930 oddCrossLitB4P1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 930 oddCrossLitB4P1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 930 oddCrossLitB4P1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide 930 oddCrossLitB4P1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 930 oddCrossLitB4P1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 930 oddCrossLitB4P1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 930 oddCrossLitB4P1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide 930 oddCrossLitB4P1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 930 oddCrossLitB4P1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 930 oddCrossLitB4P1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 930 oddCrossLitB4P1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide 930 oddCrossLitB4P1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 930 oddCrossLitB4P1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 930 oddCrossLitB4P1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 930 oddCrossLitB4P1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide 930 oddCrossLitB4P1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 930 oddCrossLitB4P1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 930 oddCrossLitB4P1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 930 oddCrossLitB4P1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide 930 oddCrossLitB4P1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 930 oddCrossLitB4P1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 930 oddCrossLitB4P1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 930 oddCrossLitB4P1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide 930 oddCrossLitB4P1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide 930 oddCrossLitB4P1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide 930 oddCrossLitB4P1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide 930 oddCrossLitB4P1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide 930 oddCrossLitB4P1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide 930 oddCrossLitB4P1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide 930 oddCrossLitB4P1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide 930 oddCrossLitB4P1N31 +
      zBias 256 930))

/-- The literal of panel `1` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P1 :
    (oddCrossPanelLitB4P1 : ℤ) = oddCrossPanelSum 4 1 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P1 : ℤ) =
      (gramNodeWeight 1 0 : ℤ) * pairsWide 930 oddCrossLitB4P1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 930 oddCrossLitB4P1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 930 oddCrossLitB4P1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 930 oddCrossLitB4P1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide 930 oddCrossLitB4P1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 930 oddCrossLitB4P1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 930 oddCrossLitB4P1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 930 oddCrossLitB4P1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide 930 oddCrossLitB4P1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 930 oddCrossLitB4P1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 930 oddCrossLitB4P1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 930 oddCrossLitB4P1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide 930 oddCrossLitB4P1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 930 oddCrossLitB4P1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 930 oddCrossLitB4P1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 930 oddCrossLitB4P1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide 930 oddCrossLitB4P1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 930 oddCrossLitB4P1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 930 oddCrossLitB4P1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 930 oddCrossLitB4P1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide 930 oddCrossLitB4P1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 930 oddCrossLitB4P1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 930 oddCrossLitB4P1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 930 oddCrossLitB4P1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide 930 oddCrossLitB4P1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide 930 oddCrossLitB4P1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide 930 oddCrossLitB4P1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide 930 oddCrossLitB4P1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide 930 oddCrossLitB4P1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide 930 oddCrossLitB4P1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide 930 oddCrossLitB4P1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide 930 oddCrossLitB4P1N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P1 : ℤ) =
          (gramNodeWeight 1 0 : ℤ) * pairsWide 930 oddCrossLitB4P1N0 +
          (gramNodeWeight 1 1 : ℤ) * pairsWide 930 oddCrossLitB4P1N1 +
          (gramNodeWeight 1 2 : ℤ) * pairsWide 930 oddCrossLitB4P1N2 +
          (gramNodeWeight 1 3 : ℤ) * pairsWide 930 oddCrossLitB4P1N3 +
          (gramNodeWeight 1 4 : ℤ) * pairsWide 930 oddCrossLitB4P1N4 +
          (gramNodeWeight 1 5 : ℤ) * pairsWide 930 oddCrossLitB4P1N5 +
          (gramNodeWeight 1 6 : ℤ) * pairsWide 930 oddCrossLitB4P1N6 +
          (gramNodeWeight 1 7 : ℤ) * pairsWide 930 oddCrossLitB4P1N7 +
          (gramNodeWeight 1 8 : ℤ) * pairsWide 930 oddCrossLitB4P1N8 +
          (gramNodeWeight 1 9 : ℤ) * pairsWide 930 oddCrossLitB4P1N9 +
          (gramNodeWeight 1 10 : ℤ) * pairsWide 930 oddCrossLitB4P1N10 +
          (gramNodeWeight 1 11 : ℤ) * pairsWide 930 oddCrossLitB4P1N11 +
          (gramNodeWeight 1 12 : ℤ) * pairsWide 930 oddCrossLitB4P1N12 +
          (gramNodeWeight 1 13 : ℤ) * pairsWide 930 oddCrossLitB4P1N13 +
          (gramNodeWeight 1 14 : ℤ) * pairsWide 930 oddCrossLitB4P1N14 +
          (gramNodeWeight 1 15 : ℤ) * pairsWide 930 oddCrossLitB4P1N15 +
          (gramNodeWeight 1 16 : ℤ) * pairsWide 930 oddCrossLitB4P1N16 +
          (gramNodeWeight 1 17 : ℤ) * pairsWide 930 oddCrossLitB4P1N17 +
          (gramNodeWeight 1 18 : ℤ) * pairsWide 930 oddCrossLitB4P1N18 +
          (gramNodeWeight 1 19 : ℤ) * pairsWide 930 oddCrossLitB4P1N19 +
          (gramNodeWeight 1 20 : ℤ) * pairsWide 930 oddCrossLitB4P1N20 +
          (gramNodeWeight 1 21 : ℤ) * pairsWide 930 oddCrossLitB4P1N21 +
          (gramNodeWeight 1 22 : ℤ) * pairsWide 930 oddCrossLitB4P1N22 +
          (gramNodeWeight 1 23 : ℤ) * pairsWide 930 oddCrossLitB4P1N23 +
          (gramNodeWeight 1 24 : ℤ) * pairsWide 930 oddCrossLitB4P1N24 +
          (gramNodeWeight 1 25 : ℤ) * pairsWide 930 oddCrossLitB4P1N25 +
          (gramNodeWeight 1 26 : ℤ) * pairsWide 930 oddCrossLitB4P1N26 +
          (gramNodeWeight 1 27 : ℤ) * pairsWide 930 oddCrossLitB4P1N27 +
          (gramNodeWeight 1 28 : ℤ) * pairsWide 930 oddCrossLitB4P1N28 +
          (gramNodeWeight 1 29 : ℤ) * pairsWide 930 oddCrossLitB4P1N29 +
          (gramNodeWeight 1 30 : ℤ) * pairsWide 930 oddCrossLitB4P1N30 +
          (gramNodeWeight 1 31 : ℤ) * pairsWide 930 oddCrossLitB4P1N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P1N0.1, oddCrossB4P1N1.1, oddCrossB4P1N2.1,
    oddCrossB4P1N3.1, oddCrossB4P1N4.1, oddCrossB4P1N5.1,
    oddCrossB4P1N6.1, oddCrossB4P1N7.1, oddCrossB4P1N8.1,
    oddCrossB4P1N9.1, oddCrossB4P1N10.1, oddCrossB4P1N11.1,
    oddCrossB4P1N12.1, oddCrossB4P1N13.1, oddCrossB4P1N14.1,
    oddCrossB4P1N15.1, oddCrossB4P1N16.1, oddCrossB4P1N17.1,
    oddCrossB4P1N18.1, oddCrossB4P1N19.1, oddCrossB4P1N20.1,
    oddCrossB4P1N21.1, oddCrossB4P1N22.1, oddCrossB4P1N23.1,
    oddCrossB4P1N24.1, oddCrossB4P1N25.1, oddCrossB4P1N26.1,
    oddCrossB4P1N27.1, oddCrossB4P1N28.1, oddCrossB4P1N29.1,
    oddCrossB4P1N30.1, oddCrossB4P1N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
