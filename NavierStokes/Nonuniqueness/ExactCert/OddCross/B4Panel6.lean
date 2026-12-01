/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P6A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P6B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P6A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P6B

/-!
# The kernel of the cross pairs of the block `4` on panel `6`

## Motivation

What do the `32` nodes of panel `6` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P6`, `oddCrossAbsB4P6` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P6`, `oddCrossPanelB4P6` (one example): the literal is `oddCrossPanelSum 4 6`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P6A.lean` and `B4P6B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `6` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P6 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P6N0, oddCrossFlagB4P6N1, oddCrossFlagB4P6N2,
    oddCrossFlagB4P6N3, oddCrossFlagB4P6N4, oddCrossFlagB4P6N5,
    oddCrossFlagB4P6N6, oddCrossFlagB4P6N7, oddCrossFlagB4P6N8,
    oddCrossFlagB4P6N9, oddCrossFlagB4P6N10, oddCrossFlagB4P6N11,
    oddCrossFlagB4P6N12, oddCrossFlagB4P6N13, oddCrossFlagB4P6N14,
    oddCrossFlagB4P6N15, oddCrossFlagB4P6N16, oddCrossFlagB4P6N17,
    oddCrossFlagB4P6N18, oddCrossFlagB4P6N19, oddCrossFlagB4P6N20,
    oddCrossFlagB4P6N21, oddCrossFlagB4P6N22, oddCrossFlagB4P6N23,
    oddCrossFlagB4P6N24, oddCrossFlagB4P6N25, oddCrossFlagB4P6N26,
    oddCrossFlagB4P6N27, oddCrossFlagB4P6N28, oddCrossFlagB4P6N29,
    oddCrossFlagB4P6N30, oddCrossFlagB4P6N31]

/-- At all `32` nodes of panel `6` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P6 : ∀ i < 32, oddCrossAbsOk 4 6 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P6N0.2, oddCrossB4P6N1.2, oddCrossB4P6N2.2,
    oddCrossB4P6N3.2, oddCrossB4P6N4.2, oddCrossB4P6N5.2,
    oddCrossB4P6N6.2, oddCrossB4P6N7.2, oddCrossB4P6N8.2,
    oddCrossB4P6N9.2, oddCrossB4P6N10.2, oddCrossB4P6N11.2,
    oddCrossB4P6N12.2, oddCrossB4P6N13.2, oddCrossB4P6N14.2,
    oddCrossB4P6N15.2, oddCrossB4P6N16.2, oddCrossB4P6N17.2,
    oddCrossB4P6N18.2, oddCrossB4P6N19.2, oddCrossB4P6N20.2,
    oddCrossB4P6N21.2, oddCrossB4P6N22.2, oddCrossB4P6N23.2,
    oddCrossB4P6N24.2, oddCrossB4P6N25.2, oddCrossB4P6N26.2,
    oddCrossB4P6N27.2, oddCrossB4P6N28.2, oddCrossB4P6N29.2,
    oddCrossB4P6N30.2, oddCrossB4P6N31.2]

/-- The pair rows of the `32` nodes of panel `6` of the block `4` with the node weights, plus the
bias. -/
def oddCrossPanelLitB4P6 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 6 0 : ℤ) * pairsWide 930 oddCrossLitB4P6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 930 oddCrossLitB4P6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 930 oddCrossLitB4P6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 930 oddCrossLitB4P6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide 930 oddCrossLitB4P6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 930 oddCrossLitB4P6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 930 oddCrossLitB4P6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 930 oddCrossLitB4P6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide 930 oddCrossLitB4P6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 930 oddCrossLitB4P6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 930 oddCrossLitB4P6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 930 oddCrossLitB4P6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide 930 oddCrossLitB4P6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 930 oddCrossLitB4P6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 930 oddCrossLitB4P6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 930 oddCrossLitB4P6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide 930 oddCrossLitB4P6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 930 oddCrossLitB4P6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 930 oddCrossLitB4P6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 930 oddCrossLitB4P6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide 930 oddCrossLitB4P6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 930 oddCrossLitB4P6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 930 oddCrossLitB4P6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 930 oddCrossLitB4P6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide 930 oddCrossLitB4P6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide 930 oddCrossLitB4P6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide 930 oddCrossLitB4P6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide 930 oddCrossLitB4P6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide 930 oddCrossLitB4P6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide 930 oddCrossLitB4P6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide 930 oddCrossLitB4P6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide 930 oddCrossLitB4P6N31 +
      zBias 256 930))

/-- The literal of panel `6` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P6 :
    (oddCrossPanelLitB4P6 : ℤ) = oddCrossPanelSum 4 6 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P6 : ℤ) =
      (gramNodeWeight 6 0 : ℤ) * pairsWide 930 oddCrossLitB4P6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 930 oddCrossLitB4P6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 930 oddCrossLitB4P6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 930 oddCrossLitB4P6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide 930 oddCrossLitB4P6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 930 oddCrossLitB4P6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 930 oddCrossLitB4P6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 930 oddCrossLitB4P6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide 930 oddCrossLitB4P6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 930 oddCrossLitB4P6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 930 oddCrossLitB4P6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 930 oddCrossLitB4P6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide 930 oddCrossLitB4P6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 930 oddCrossLitB4P6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 930 oddCrossLitB4P6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 930 oddCrossLitB4P6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide 930 oddCrossLitB4P6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 930 oddCrossLitB4P6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 930 oddCrossLitB4P6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 930 oddCrossLitB4P6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide 930 oddCrossLitB4P6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 930 oddCrossLitB4P6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 930 oddCrossLitB4P6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 930 oddCrossLitB4P6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide 930 oddCrossLitB4P6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide 930 oddCrossLitB4P6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide 930 oddCrossLitB4P6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide 930 oddCrossLitB4P6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide 930 oddCrossLitB4P6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide 930 oddCrossLitB4P6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide 930 oddCrossLitB4P6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide 930 oddCrossLitB4P6N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P6 : ℤ) =
          (gramNodeWeight 6 0 : ℤ) * pairsWide 930 oddCrossLitB4P6N0 +
          (gramNodeWeight 6 1 : ℤ) * pairsWide 930 oddCrossLitB4P6N1 +
          (gramNodeWeight 6 2 : ℤ) * pairsWide 930 oddCrossLitB4P6N2 +
          (gramNodeWeight 6 3 : ℤ) * pairsWide 930 oddCrossLitB4P6N3 +
          (gramNodeWeight 6 4 : ℤ) * pairsWide 930 oddCrossLitB4P6N4 +
          (gramNodeWeight 6 5 : ℤ) * pairsWide 930 oddCrossLitB4P6N5 +
          (gramNodeWeight 6 6 : ℤ) * pairsWide 930 oddCrossLitB4P6N6 +
          (gramNodeWeight 6 7 : ℤ) * pairsWide 930 oddCrossLitB4P6N7 +
          (gramNodeWeight 6 8 : ℤ) * pairsWide 930 oddCrossLitB4P6N8 +
          (gramNodeWeight 6 9 : ℤ) * pairsWide 930 oddCrossLitB4P6N9 +
          (gramNodeWeight 6 10 : ℤ) * pairsWide 930 oddCrossLitB4P6N10 +
          (gramNodeWeight 6 11 : ℤ) * pairsWide 930 oddCrossLitB4P6N11 +
          (gramNodeWeight 6 12 : ℤ) * pairsWide 930 oddCrossLitB4P6N12 +
          (gramNodeWeight 6 13 : ℤ) * pairsWide 930 oddCrossLitB4P6N13 +
          (gramNodeWeight 6 14 : ℤ) * pairsWide 930 oddCrossLitB4P6N14 +
          (gramNodeWeight 6 15 : ℤ) * pairsWide 930 oddCrossLitB4P6N15 +
          (gramNodeWeight 6 16 : ℤ) * pairsWide 930 oddCrossLitB4P6N16 +
          (gramNodeWeight 6 17 : ℤ) * pairsWide 930 oddCrossLitB4P6N17 +
          (gramNodeWeight 6 18 : ℤ) * pairsWide 930 oddCrossLitB4P6N18 +
          (gramNodeWeight 6 19 : ℤ) * pairsWide 930 oddCrossLitB4P6N19 +
          (gramNodeWeight 6 20 : ℤ) * pairsWide 930 oddCrossLitB4P6N20 +
          (gramNodeWeight 6 21 : ℤ) * pairsWide 930 oddCrossLitB4P6N21 +
          (gramNodeWeight 6 22 : ℤ) * pairsWide 930 oddCrossLitB4P6N22 +
          (gramNodeWeight 6 23 : ℤ) * pairsWide 930 oddCrossLitB4P6N23 +
          (gramNodeWeight 6 24 : ℤ) * pairsWide 930 oddCrossLitB4P6N24 +
          (gramNodeWeight 6 25 : ℤ) * pairsWide 930 oddCrossLitB4P6N25 +
          (gramNodeWeight 6 26 : ℤ) * pairsWide 930 oddCrossLitB4P6N26 +
          (gramNodeWeight 6 27 : ℤ) * pairsWide 930 oddCrossLitB4P6N27 +
          (gramNodeWeight 6 28 : ℤ) * pairsWide 930 oddCrossLitB4P6N28 +
          (gramNodeWeight 6 29 : ℤ) * pairsWide 930 oddCrossLitB4P6N29 +
          (gramNodeWeight 6 30 : ℤ) * pairsWide 930 oddCrossLitB4P6N30 +
          (gramNodeWeight 6 31 : ℤ) * pairsWide 930 oddCrossLitB4P6N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P6N0.1, oddCrossB4P6N1.1, oddCrossB4P6N2.1,
    oddCrossB4P6N3.1, oddCrossB4P6N4.1, oddCrossB4P6N5.1,
    oddCrossB4P6N6.1, oddCrossB4P6N7.1, oddCrossB4P6N8.1,
    oddCrossB4P6N9.1, oddCrossB4P6N10.1, oddCrossB4P6N11.1,
    oddCrossB4P6N12.1, oddCrossB4P6N13.1, oddCrossB4P6N14.1,
    oddCrossB4P6N15.1, oddCrossB4P6N16.1, oddCrossB4P6N17.1,
    oddCrossB4P6N18.1, oddCrossB4P6N19.1, oddCrossB4P6N20.1,
    oddCrossB4P6N21.1, oddCrossB4P6N22.1, oddCrossB4P6N23.1,
    oddCrossB4P6N24.1, oddCrossB4P6N25.1, oddCrossB4P6N26.1,
    oddCrossB4P6N27.1, oddCrossB4P6N28.1, oddCrossB4P6N29.1,
    oddCrossB4P6N30.1, oddCrossB4P6N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
